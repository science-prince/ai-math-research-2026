import Lean.Elab.Tactic.Grind

namespace CubicExponentLift

def lift (period factor : Nat) (old : List Nat) (keep : Nat → Bool) : List Nat :=
  (old.flatMap fun e => (List.range factor).map fun j => e+period*j).filter keep

theorem lift_keeps (period factor m : Nat) (old : List Nat)
    (keep : Nat → Bool) (hf : 0<factor) (ho : m%period ∈ old)
    (hk : keep (m%(period*factor)) = true) :
    m%(period*factor) ∈ lift period factor old keep := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨m%period, ho, ?_⟩, hk⟩
  apply List.mem_map.mpr
  refine ⟨m/period%factor,List.mem_range.mpr (Nat.mod_lt _ hf),?_⟩
  exact (Nat.mod_mul (x:=m) (a:=period) (b:=factor)).symm

def powMod (a l n : Nat) : Nat :=
  if h : n=0 then 1%l
  else
    let u := powMod a l (n/2)
    (u*u*(if n%2=0 then 1 else a%l))%l
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem powMod_eq (a l n : Nat) : powMod a l n=a^n%l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · subst n; simp [powMod]
    rw [powMod, dif_neg h, ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide))]
    have e : n=(n/2)+(n/2)+n%2 := by omega
    have w : a^n=a^(n/2)*a^(n/2)*a^(n%2) := by
      calc
        a^n=a^((n/2)+(n/2)+n%2) := congrArg (fun k : Nat => a^k) e
        _ = _ := by rw [Nat.pow_add, Nat.pow_add]
    rw [w]
    have z : n%2=0 ∨ n%2=1 := by omega
    rcases z with z|z <;> simp [z]
    generalize a ^ (n / 2) = u
    calc
      _ = ((u%l*(u%l))%l*a)%l := (Nat.mod_mul_mod _ _ _).symm
      _ = ((u*u)%l*a)%l := by simp
      _ = _ := Nat.mod_mul_mod _ _ _

theorem reduce_power (q l period m : Nat) (hl : 1<l)
    (h : q^period%l=1) : q^m%l=q^(m%period)%l := by
  have a : q^m=q^(m%period)*(q^period)^(m/period) := by
    calc
     q^m=q^(m%period+period*(m/period)) :=
        congrArg (fun k : Nat => q^k) (Nat.mod_add_div m period).symm
     _=_ := by rw [Nat.pow_add,Nat.pow_mul]
  have b : (q^period)^(m/period)%l=1 := by
    rw [Nat.pow_mod (q^period) (m/period) l,h,Nat.one_pow,Nat.mod_eq_of_lt hl]
  rw [a,Nat.mul_mod,b,Nat.mul_one,Nat.mod_mod]

def passAt (q e l : Nat) : Bool :=
  let rhs := powMod q l e
  (List.range l).any fun a => decide ((powMod a l 3 + q%l)%l=(rhs+a)%l)

theorem passAt_true_of_equation (p q m l : Nat) (hl : 0<l)
    (h : p^3+q=q^m+p) : passAt q m l=true := by
  unfold passAt
  apply List.any_eq_true.mpr
  refine ⟨p%l,List.mem_range.mpr (Nat.mod_lt _ hl),?_⟩
  apply decide_eq_true_eq.mpr
  rw [powMod_eq,powMod_eq,←Nat.pow_mod p 3 l]
  exact (Nat.add_mod (p^3) q l).symm.trans
    ((congrArg (fun n : Nat => n%l) h).trans (Nat.add_mod (q^m) p l))

theorem passAt_reduce (q l period m : Nat) (hl : 1<l)
    (h : q^period%l=1) : passAt q m l=passAt q (m%period) l := by
  unfold passAt
  have e : powMod q l m=powMod q l (m%period) := by
    rw [powMod_eq,powMod_eq,reduce_power q l period m hl h]
  rw [e]

structure Stage where
  factor : Nat
  tests : List Nat

def passStage (q e : Nat) (tests : List Nat) : Bool :=
  tests.all fun l => if q%l=0 then true else passAt q e l

def Ready (q period : Nat) (s : Stage) : Prop :=
  0<s.factor ∧ ∀ l∈s.tests, 1<l ∧ (q%l=0 ∨ q^(period*s.factor)%l=1)

theorem passStage_actual (p q period m : Nat) (s : Stage)
    (h : p^3+q=q^m+p) (r : Ready q period s) :
    passStage q (m%(period*s.factor)) s.tests=true := by
  unfold passStage
  apply List.all_eq_true.mpr
  intro l lm
  obtain ⟨hl,z⟩ := r.2 l lm
  by_cases hq : q%l=0
  · simp [hq]
  · have z1 : q^(period*s.factor)%l=1 := z.resolve_left hq
    simp only [hq, if_false]
    rw [←passAt_reduce q l (period*s.factor) m hl z1]
    exact passAt_true_of_equation p q m l (by omega) h

def run (q period : Nat) (old : List Nat) : List Stage → List Nat
  | [] => old
  | s::ss =>
    run q (period*s.factor) (lift period s.factor old (fun e =>passStage q e s.tests)) ss

def finalPeriod (period : Nat) : List Stage → Nat
  | [] => period
  | s::ss => finalPeriod (period*s.factor) ss

def AllReady (q period : Nat) : List Stage → Prop
  | [] => True
  | s::ss => Ready q period s ∧ AllReady q (period*s.factor) ss

theorem run_keeps (p q m period : Nat) (old : List Nat) (ss : List Stage)
    (h : p^3+q=q^m+p) (hp : m%period ∈ old) (hs : AllReady q period ss) :
    m%finalPeriod period ss ∈ run q period old ss := by
  induction ss generalizing period old with
  | nil => exact hp
  | cons s ss ih =>
    rcases hs with ⟨r,hr⟩
    exact ih (period*s.factor) _
      (lift_keeps period s.factor m old _ r.1 hp (passStage_actual p q period m s h r)) hr

theorem no_solution_of_empty_run (p q m : Nat) (ss : List Stage)
    (hm : m%6=2 ∨ m%6=4) (hs : AllReady q 6 ss) (no : run q 6 [2,4] ss=[]) :
    p^3+q ≠ q^m+p := by
  intro h
  have hp : m%6 ∈ [2,4] := by simpa using hm
  have keep := run_keeps p q m 6 [2,4] ss h hp hs
  simp [no] at keep

def earlyStages : List Stage :=
  [⟨1,[7]⟩,⟨2,[5,13]⟩,⟨2,[]⟩,⟨5,[11,31,41,61]⟩,
   ⟨7,[29,43,71,211,281,421]⟩,⟨3,[19,37,73,127,181,631,2521]⟩]

theorem early_73 : run 73 6 [2,4] earlyStages=[] := by decide +kernel
theorem early_97 : run 97 6 [2,4] earlyStages=[] := by decide +kernel
theorem early_193 : run 193 6 [2,4] earlyStages=[] := by decide +kernel

#print axioms lift_keeps
#print axioms powMod_eq
#print axioms reduce_power
#print axioms passAt_true_of_equation
#print axioms passAt_reduce
#print axioms passStage_actual
#print axioms run_keeps
#print axioms no_solution_of_empty_run
#print axioms early_73
#print axioms early_97
#print axioms early_193


def checkStage (q period : Nat) (s : Stage) : Bool :=
  decide (0<s.factor) && s.tests.all (fun l =>
    decide (1<l) && (if q%l=0 then true else decide (powMod q l (period*s.factor)=1)))

def checkAll (q period : Nat) : List Stage → Bool
  | [] => true
  | s::ss => checkStage q period s && checkAll q (period*s.factor) ss

theorem checkStage_sound (q period : Nat) (s : Stage)
    (h : checkStage q period s=true) : Ready q period s := by
  unfold checkStage at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hf,ht⟩
  refine ⟨of_decide_eq_true hf,?_⟩
  intro l lm
  obtain ⟨hl,hd⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ht) l lm)
  refine ⟨of_decide_eq_true hl,?_⟩
  by_cases hn : q%l=0
  · exact Or.inl hn
  · apply Or.inr
    simp only [hn,if_false] at hd
    have t := of_decide_eq_true hd
    rw [powMod_eq] at t
    exact t

theorem checkAll_sound (q period : Nat) (ss : List Stage) (h : checkAll q period ss=true) :
    AllReady q period ss := by
  induction ss generalizing period with
  | nil => exact True.intro
  | cons s ss ih =>
    rw [checkAll] at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨checkStage_sound q period s h1, ih (period*s.factor) h2⟩

theorem impossible_73 (p m : Nat) (hm : m%6=2 ∨ m%6=4) : p^3+73 ≠ 73^m+p :=
  no_solution_of_empty_run p 73 m earlyStages hm
    (checkAll_sound 73 6 earlyStages (by decide +kernel)) early_73

theorem impossible_97 (p m : Nat) (hm : m%6=2 ∨ m%6=4) : p^3+97 ≠ 97^m+p :=
  no_solution_of_empty_run p 97 m earlyStages hm
    (checkAll_sound 97 6 earlyStages (by decide +kernel)) early_97

theorem impossible_193 (p m : Nat) (hm : m%6=2 ∨ m%6=4) : p^3+193 ≠ 193^m+p :=
  no_solution_of_empty_run p 193 m earlyStages hm
    (checkAll_sound 193 6 earlyStages (by decide +kernel)) early_193

def earlySeven : List Stage := earlyStages ++ [⟨2,[17,113,241,337,1009]⟩]

theorem early_241 : run 241 6 [2,4] earlySeven=[] := by decide +kernel

theorem impossible_241 (p m : Nat) (hm : m%6=2 ∨ m%6=4) : p^3+241 ≠ 241^m+p :=
  no_solution_of_empty_run p 241 m earlySeven hm
    (checkAll_sound 241 6 earlySeven (by decide +kernel)) early_241

def referenceStages : List Stage := [
  ⟨1,[7]⟩,
  ⟨2,[5,13]⟩,
  ⟨2,[]⟩,
  ⟨5,[11,31,41,61]⟩,
  ⟨7,[29,43,71,211,281,421]⟩,
  ⟨3,[19,37,73,127,181,631,2521]⟩,
  ⟨2,[17,113,241,337,1009]⟩,
  ⟨11,[23,67,89,199,331,397,463,617,661,881,991,1321,2311,3697,4621]⟩,
  ⟨13,[53,79,131,157,313,521,547,859,911,937,1093,1171,1873,2003,2341,2731,2861,3121,3433]⟩,
  ⟨2,[97,353,673,1249,2017,2081,3169,3361]⟩,
  ⟨3,[109,271,379,433,541,757,2161,2377,2971,3511,4159]⟩,
  ⟨5,[101,151,401,601,701,1051,1201,1301,1801,1951,2801,3301,3851,4201,4951]⟩,
  ⟨17,[103,137,239,307,409,443,613,919,953,1021,1123,1327,1361,1429,1531,1871,2143,2381,2551,2857,3061,3571,3673,4421,4591]⟩,
  ⟨19,[191,229,419,457,571,647,761,1483,1597,1901,2053,2129,2281,2851,2927,3041,3877,4447,4523,4561,4789]⟩
]

def configOK (period : Nat) : List Stage → Bool
  | [] => true
  | s::ss => decide (0<s.factor) &&
      s.tests.all (fun l => decide (1<l) && decide ((period*s.factor)%(l-1)=0)) &&
      configOK (period*s.factor) ss

theorem reference_table_config : configOK 6 referenceStages=true := by decide +kernel
theorem reference_final_period : finalPeriod 6 referenceStages=6983776800 := by decide +kernel
theorem reference_test_count :
    (referenceStages.flatMap fun s => s.tests).length=139 := by decide +kernel

#print axioms checkStage_sound
#print axioms checkAll_sound
#print axioms impossible_73
#print axioms impossible_97
#print axioms impossible_193
#print axioms impossible_241
#print axioms reference_table_config
#print axioms reference_final_period
#print axioms reference_test_count


theorem period_from_fermat (q l period : Nat) (hl : 1<l)
    (d : l-1 ∣ period) (h : q^(l-1)%l=1) :
    q^period%l=1 := by
  obtain ⟨n,hn⟩ := d
  rw [hn,Nat.pow_mul,Nat.pow_mod,h,Nat.one_pow,Nat.mod_eq_of_lt hl]

theorem ready_from_fermat (q period : Nat) (s : Stage) (hf : 0<s.factor)
    (hcfg : ∀ l∈s.tests, 1<l ∧ l-1 ∣ period*s.factor)
    (hfermat : ∀ l∈s.tests, q%l≠0 → q^(l-1)%l=1) :
    Ready q period s := by
  refine ⟨hf,?_⟩
  intro l hm
  obtain ⟨h1,h2⟩ := hcfg l hm
  refine ⟨h1,?_⟩
  by_cases hz : q%l=0
  · exact Or.inl hz
  · exact Or.inr (period_from_fermat q l (period*s.factor) h1 h2 (hfermat l hm hz))

def fermatCheck (l : Nat) : Bool :=
  (List.range l).all fun a => if a=0 then true else decide (powMod a l (l-1)=1)

theorem fermatCheck_sound (q l : Nat) (hl : 0<l)
    (h : fermatCheck l=true) (hn : q%l≠0) :
    q^(l-1)%l=1 := by
  unfold fermatCheck at h
  have r := (List.all_eq_true.mp h) (q%l) (List.mem_range.mpr (Nat.mod_lt _ hl))
  simp only [hn,if_false] at r
  have e := of_decide_eq_true r
  rw [powMod_eq] at e
  rw [Nat.pow_mod]
  exact e

theorem sample_fermat_small :
    [5,7,11,13,17,19,29,31,37,41,43,61,71,73].all fermatCheck=true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem sample_fermat_4951 : fermatCheck 4951=true := by decide +kernel

#print axioms period_from_fermat
#print axioms ready_from_fermat
#print axioms fermatCheck_sound
#print axioms sample_fermat_small
#print axioms sample_fermat_4951

end CubicExponentLift
