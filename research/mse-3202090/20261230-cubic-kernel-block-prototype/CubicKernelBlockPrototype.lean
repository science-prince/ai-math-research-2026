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


#print axioms period_from_fermat
#print axioms ready_from_fermat
#print axioms fermatCheck_sound
#print axioms sample_fermat_small


def subtractMod (a b l : Nat) : Nat := (a%l+l-b%l)%l

theorem subtractMod_add (a b l : Nat) (hl : 0<l) :
    (subtractMod a b l+b)%l=a%l := by
  unfold subtractMod
  rw [Nat.mod_add_mod, ←Nat.add_mod_mod]
  have h : b%l ≤ a%l+l := by
    have := Nat.mod_lt b hl
    omega
  rw [Nat.sub_add_cancel h, Nat.add_mod_right,Nat.mod_mod]

theorem subtractMod_add_aux (a b c l : Nat) (hl : 0<l) :
    (subtractMod a b l+(b+c))%l=(a+c)%l := by
  rw [←Nat.add_assoc, ←Nat.mod_add_mod, subtractMod_add a b l hl, Nat.mod_add_mod]

theorem add_cancel_lt (a b c l : Nat) (ha : a<l) (hb : b<l)
    (h : (a+c)%l=(b+c)%l) : a=b := by
  have ht : (a+c%l)%l=(b+c%l)%l := by simpa only [Nat.add_mod_mod] using h
  have ht2 := congrArg (fun n : Nat => (n+(l-c%l))%l) ht
  have he : c%l+(l-c%l)=l := by
    have hc : c%l≤l := Nat.le_of_lt (Nat.mod_lt c (Nat.zero_lt_of_lt ha))
    omega
  simp only [Nat.mod_add_mod,Nat.add_assoc,he,Nat.add_mod_right] at ht2
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using ht2

theorem subtractMod_cross (a b c d l : Nat) (hl : 0<l) :
    subtractMod a b l=subtractMod c d l ↔ (a+d)%l=(c+b)%l := by
  constructor
  · intro e
    rw [←subtractMod_add_aux a b d l hl, ←subtractMod_add_aux c d b l hl,e,Nat.add_comm b d]
  · intro e
    apply add_cancel_lt _ _ (b+d) l (Nat.mod_lt _ hl) (Nat.mod_lt _ hl)
    calc
      _ = (a+d)%l := subtractMod_add_aux a b d l hl
      _ = (c+b)%l := e
      _ = (subtractMod c d l+(d+b))%l := (subtractMod_add_aux c d b l hl).symm
      _ = _ := congrArg (fun x : Nat => (subtractMod c d l+x)%l) (Nat.add_comm d b)

def bitsOf (f : Nat → Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun a w => (2^(f a)) ||| w) 0

theorem bitsOf_spec (f : Nat → Nat) (xs : List Nat) (k : Nat) :
    (bitsOf f xs).testBit k = true ↔ ∃ a, a∈xs ∧ f a=k := by
  induction xs with
  | nil => simp [bitsOf]
  | cons a xs ih =>
    change ((2^(f a)) ||| bitsOf f xs).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow, decide_eq_true_iff, ih]
    constructor
    · rintro (h|⟨n,hn,e⟩)
      · exact ⟨a,List.mem_cons_self,h⟩
      · exact ⟨n,List.mem_cons_of_mem a hn,e⟩
    · rintro ⟨n,hn,e⟩
      rcases List.mem_cons.mp hn with h|h
      · exact Or.inl (h ▸ e)
      · exact Or.inr ⟨n,h,e⟩

def cubicMask (l : Nat) : Nat :=
  bitsOf (fun a => subtractMod (a^3) a l) (List.range l)

def bitPassAt (q e l : Nat) : Bool :=
  (cubicMask l).testBit (subtractMod (powMod q l e) q l)

theorem bitPassAt_true_iff (q e l : Nat) (hl : 0<l) :
    bitPassAt q e l=true ↔ passAt q e l=true := by
  unfold bitPassAt cubicMask passAt
  rw [bitsOf_spec,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,?_⟩
    apply decide_eq_true
    rw [powMod_eq]
    have h1 := (subtractMod_cross (a^3) a (powMod q l e) q l hl).mp h
    simpa using h1
  · rintro ⟨a,ha,h⟩
    have h1 := of_decide_eq_true h
    rw [powMod_eq] at h1
    refine ⟨a,ha, (subtractMod_cross (a^3) a (powMod q l e) q l hl).mpr ?_⟩
    simpa using h1

theorem bitPassAt_true_of_equation (p q m l : Nat) (hl : 0<l)
    (h : p^3+q=q^m+p) : bitPassAt q m l=true :=
  (bitPassAt_true_iff q m l hl).mpr (passAt_true_of_equation p q m l hl h)

def trial (n : Nat) : Bool :=
  decide (2≤n) && (List.range 71).all (fun d =>
      decide (d<2) || decide (n<d*d) || decide (n%d ≠ 0))

theorem trial_sound (n : Nat) (hn : n≤5000) (h : trial n=true) :
    2≤n ∧ ∀ a b : Nat, a*b=n → a=1 ∨ b=1 := by
  unfold trial at h
  obtain ⟨h2, htrial⟩ := Bool.and_eq_true_iff.mp h
  have n2 := of_decide_eq_true h2
  refine ⟨n2,?_⟩
  have aux : ∀ a b : Nat, 2≤a → a≤b → a*b=n → False := by
    intro a b ha hab he
    have ha2 : a*a≤n := he ▸ Nat.mul_le_mul_left a hab
    have al : a<71 := by
      by_cases hg : a<71
      · exact hg
      · have ge : 71≤a := by omega
        have h71 : 71*71≤a*a := Nat.mul_le_mul ge ge
        omega
    have w := (List.all_eq_true.mp htrial) a (List.mem_range.mpr al)
    have md : n%a=0 := by rw [←he, Nat.mul_mod_right]
    simp [Nat.not_lt.mpr ha, Nat.not_lt.mpr ha2, md] at w
  intro a b he
  by_cases hA : a=1
  · exact Or.inl hA
  by_cases hB : b=1
  · exact Or.inr hB
  have ha0 : a≠0 := by intro z; rw [z,Nat.zero_mul] at he; omega
  have hb0 : b≠0 := by intro z; rw [z,Nat.mul_zero] at he; omega
  have ha : 2≤a := by omega
  have hb : 2≤b := by omega
  rcases Nat.le_total a b with h|h
  · exact False.elim (aux a b ha h he)
  · exact False.elim (aux b a hb h (by simpa [Nat.mul_comm] using he))

theorem reference_trial_tests :
    (referenceStages.flatMap fun s => s.tests).all trial=true := by decide +kernel

#print axioms subtractMod_cross
#print axioms bitsOf_spec
#print axioms bitPassAt_true_iff
#print axioms bitPassAt_true_of_equation
#print axioms trial_sound
#print axioms reference_trial_tests

/-- Fill 2^k consecutive copies of a w-bit period by shift-and-OR doubling. -/
def repeatPow2 (w x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let y := repeatPow2 w x k
    y ||| (y <<< (w*2^k))

theorem repeatPow2_bits (w x k j : Nat)
    (hbound : ∀ i, w≤i → x.testBit i=false) :
    (repeatPow2 w x k).testBit j =
      (decide (j<w*2^k) && x.testBit (j%w)) := by
  induction k generalizing j with
  | zero =>
    by_cases h : j<w
    · simp [repeatPow2, h, Nat.mod_eq_of_lt h]
    · simpa [repeatPow2, h] using hbound j (Nat.le_of_not_lt h)
  | succ k ih =>
    let p := w*2^k
    have size : w*2^(k+1)=p+p := by simp [p, Nat.pow_succ, Nat.mul_succ, Nat.mul_add]
    simp only [repeatPow2,Nat.testBit_or,Nat.testBit_shiftLeft,ih,size]
    change ((decide (j<p) && x.testBit (j%w)) ||
      (decide (p≤j) && (decide (j-p<p) && x.testBit ((j-p)%w)))) = _
    by_cases h : j<p
    · have h' : j<p+p := by omega
      simp [h, Nat.not_le.mpr h, h']
    · have hp : p≤j := Nat.le_of_not_lt h
      have md : (j-p)%w=j%w := by
        calc
          (j-p)%w = ((j-p)+w*2^k)%w := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = j%w := by congr 1; change j-p+p=j; omega
      have he : j-p<p ↔ j<p+p := by omega
      simp [h,hp,md,he]

/-- Create a small w-bit mask from a Boolean predicate with canonical period w. -/
def periodicPattern (w : Nat) (f : Nat → Bool) : Nat :=
  bitsOf id ((List.range w).filter f)

theorem periodicPattern_bits (w j : Nat) (f : Nat → Bool) :
    (periodicPattern w f).testBit j = (decide (j<w) && f j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [periodicPattern, bitsOf_spec, List.mem_filter, List.mem_range, id_eq,
    Bool.and_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨a,⟨ha,hf⟩,rfl⟩
    exact ⟨ha,hf⟩
  · rintro ⟨h,hf⟩
    exact ⟨j,⟨h,hf⟩,rfl⟩

theorem periodicWheel_correct (w k j : Nat) (hw : 0<w) (f : Nat → Bool) :
    (repeatPow2 w (periodicPattern w f) k).testBit j =
      (decide (j<w*2^k) && f (j%w)) := by
  rw [repeatPow2_bits]
  · rw [periodicPattern_bits]
    simp [Nat.mod_lt _ hw]
  · intro i h
    simp [periodicPattern_bits, Nat.not_lt.mpr h]

/-- A repeating block mask for q = q0 + 24j in a local exponent test. -/
def localWheelMask (q0 e ell k : Nat) : Nat :=
  repeatPow2 ell (periodicPattern ell (fun j => bitPassAt (q0+24*j) e ell)) k

theorem localWheelMask_correct (q0 e ell k j : Nat) (hell : 0<ell) :
    (localWheelMask q0 e ell k).testBit j =
      (decide (j<ell*2^k) && bitPassAt (q0+24*j) e ell) := by
  rw [localWheelMask, periodicWheel_correct _ _ _ hell]
  have qm : (q0+24*(j%ell))%ell=(q0+24*j)%ell := by
    rw [Nat.add_mod _ (24*(j%ell)), Nat.add_mod _ (24*j),
      Nat.mul_mod _ (j%ell),Nat.mul_mod _ j,Nat.mod_mod]
  have ep : powMod (q0+24*(j%ell)) ell e=powMod (q0+24*j) ell e := by
    rw [powMod_eq,powMod_eq, Nat.pow_mod (q0+24*(j%ell)),Nat.pow_mod (q0+24*j),qm]
  simp [bitPassAt, subtractMod, ep,qm]

#print axioms repeatPow2_bits
#print axioms periodicPattern_bits
#print axioms periodicWheel_correct
#print axioms localWheelMask_correct

def NoFactors (l : Nat) : Prop := ∀ a b : Nat, a*b=l → a=1 ∨ b=1

theorem noFactors_dvd_mul {l a b : Nat} (h : NoFactors l) (d : l∣a*b) :
    l∣a ∨ l∣b := by
  obtain ⟨x,y,dx,dy,e⟩ := Nat.dvd_mul.mp d
  rcases h x y e with h|h
  · rw [h,Nat.one_mul] at e
    exact Or.inr (e ▸ dy)
  · rw [h,Nat.mul_one] at e
    exact Or.inl (e ▸ dx)

theorem noFactors_cancel_mod {l q a b : Nat} (hl : 0<l) (hp : NoFactors l)
    (hq : q%l≠0) (ha : a<l) (hb : b<l)
    (he : (q*a)%l=(q*b)%l) : a=b := by
  have aux : ∀ x y : Nat, x≤y → y<l → (q*x)%l=(q*y)%l → x=y := by
    intro x y hxy hy h
    have eh : q*y=q*(y-x)+q*x := by
      rw [←Nat.mul_add,Nat.sub_add_cancel hxy]
    have h2 : ((q*(y-x))%l+q*x)%l=(0+q*x)%l := by
      rw [Nat.mod_add_mod,←eh,Nat.zero_add, h]
    have hz := add_cancel_lt _ _ (q*x) l (Nat.mod_lt _ hl) hl h2
    rcases noFactors_dvd_mul hp (Nat.dvd_of_mod_eq_zero hz) with hd|hd
    · exact False.elim (hq (Nat.mod_eq_zero_of_dvd hd))
    · have hd' := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.mod_eq_of_lt (by omega)] at hd'
      omega
  rcases Nat.le_total a b with h|h
  · exact aux a b h hb he
  · exact (aux b a h ha he.symm).symm

theorem noFactors_product_nonzero_mod {l : Nat} (hl : 1<l) (hp : NoFactors l)
    (xs : List Nat) (hs : ∀ a∈xs, a%l≠0) : xs.prod%l≠0 := by
  induction xs with
  | nil => simp [Nat.mod_eq_of_lt hl]
  | cons a xs ih =>
    intro h
    change (a*xs.prod)%l=0 at h
    rcases noFactors_dvd_mul hp (Nat.dvd_of_mod_eq_zero h) with h|h
    · exact hs a List.mem_cons_self (Nat.mod_eq_zero_of_dvd h)
    · exact ih (fun b hb => hs b (List.mem_cons_of_mem a hb)) (Nat.mod_eq_zero_of_dvd h)

theorem map_residue_prod (q l : Nat) (xs : List Nat) :
    (xs.map (fun a => (q*a)%l)).prod%l = (q^xs.length*xs.prod)%l := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    calc
      _ = (q*a * ((xs.map (fun a => (q*a)%l)).prod%l))%l := by simp
      _ = (q*a * ((q^xs.length*xs.prod)%l))%l := by rw [ih]
      _ = _ := by rw [Nat.mul_mod_mod]; congr 1; ac_rfl

theorem mod_mul_perm_nonzero {q l : Nat} (hl : 1<l) (hp : NoFactors l) (hq : q%l≠0) :
    let xs := List.range' 1 (l-1)
    (xs.map fun a => (q*a)%l).Perm xs := by
  let xs := List.range' 1 (l-1)
  let f := fun a => (q*a)%l
  have h0 : 0<l := by omega
  have memxs (a : Nat) : a∈xs ↔ 0<a ∧ a<l := by
    unfold xs
    rw [List.mem_range'_1]
    omega
  have nd : xs.Nodup := List.nodup_range'
  have nm : (xs.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd)
    intro a b ha hb h
    exact fun ee => h (noFactors_cancel_mod h0 hp hq ((memxs a).mp ha).2 ((memxs b).mp hb).2 ee)
  have sub : xs.map f ⊆ xs := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have ⟨hb0,hbl⟩ := (memxs b).mp hb
    apply (memxs (f b)).mpr
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ h0⟩
    intro he
    rcases noFactors_dvd_mul hp (Nat.dvd_of_mod_eq_zero he) with d|d
    · exact hq (Nat.mod_eq_zero_of_dvd d)
    · have z := Nat.mod_eq_zero_of_dvd d
      rw [Nat.mod_eq_of_lt hbl] at z
      omega
  apply (List.perm_ext_iff_of_nodup nm nd).mpr
  intro a
  refine ⟨fun ha => sub ha,?_⟩
  intro ha
  by_cases hh : a∈xs.map f
  · exact hh
  · have hn : (a::xs.map f).Nodup := List.nodup_cons.mpr ⟨hh,nm⟩
    have hsub : (a::xs.map f) ⊆ xs := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ha
      · exact sub hz
    have hbad := hn.length_le_of_subset hsub
    simp at hbad
    omega

theorem fermat_of_noFactors (q l : Nat) (hl : 1<l) (hp : NoFactors l) (hq : q%l≠0) :
    q^(l-1)%l=1 := by
  let xs := List.range' 1 (l-1)
  let f := fun a => (q*a)%l
  have perm : (xs.map f).Perm xs := mod_mul_perm_nonzero hl hp hq
  have prod := perm.prod_nat
  have modProd := map_residue_prod q l xs
  have plen : xs.length=l-1 := by simp [xs]
  have hsum : (q^(l-1)*xs.prod)%l=xs.prod%l := by
    rw [←plen,←modProd]
    exact congrArg (fun x : Nat => x%l) prod
  have allnz : ∀ a∈xs, a%l≠0 := by
    intro a ha
    obtain ⟨h1,h2⟩ := List.mem_range'_1.mp ha
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have pn := noFactors_product_nonzero_mod hl hp xs allnz
  apply noFactors_cancel_mod (by omega) hp pn (Nat.mod_lt _ (by omega)) hl
  rw [Nat.mul_mod_mod,Nat.mul_one,Nat.mul_comm]
  exact hsum

theorem reference_trial_bound :
    (referenceStages.flatMap fun s => s.tests).all (fun l => decide (l≤5000))=true := by
  decide +kernel

theorem reference_fermat_all (q l : Nat)
    (hm : l∈referenceStages.flatMap fun s => s.tests) (hn : q%l≠0) :
    q^(l-1)%l=1 := by
  have b := of_decide_eq_true ((List.all_eq_true.mp reference_trial_bound) l hm)
  have t := (List.all_eq_true.mp reference_trial_tests) l hm
  have ⟨hl,hp⟩ := trial_sound l b t
  exact fermat_of_noFactors q l hl hp hn

theorem allReady_of_Fermat (q period : Nat) (ss : List Stage) (hc : configOK period ss=true)
    (hf : ∀ l∈ss.flatMap (fun s => s.tests), q%l≠0 → q^(l-1)%l=1) :
    AllReady q period ss := by
  induction ss generalizing period with
  | nil => exact True.intro
  | cons s ss ih =>
    rw [configOK,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at hc
    obtain ⟨⟨hs,hgroup⟩,htail⟩ := hc
    constructor
    · apply ready_from_fermat q period s (of_decide_eq_true hs)
      · intro l hm
        have a := (List.all_eq_true.mp hgroup) l hm
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp a
        exact ⟨of_decide_eq_true ha, Nat.dvd_of_mod_eq_zero (of_decide_eq_true hb)⟩
      · intro l hm hn
        exact hf l (by simp [List.flatMap_cons, hm]) hn
    · apply ih (period*s.factor) htail
      intro l hm hn
      exact hf l (by simp [List.flatMap_cons, hm]) hn

theorem reference_all_ready (q : Nat) : AllReady q 6 referenceStages :=
  allReady_of_Fermat q 6 referenceStages reference_table_config (reference_fermat_all q)


#print axioms noFactors_dvd_mul
#print axioms noFactors_cancel_mod
#print axioms noFactors_product_nonzero_mod
#print axioms map_residue_prod
#print axioms mod_mul_perm_nonzero
#print axioms fermat_of_noFactors
#print axioms reference_trial_bound
#print axioms reference_fermat_all
#print axioms allReady_of_Fermat
#print axioms reference_all_ready
/-- Kernel-friendly literal-bit query; no executable-only oracle. -/
def fastBit (a i : Nat) : Bool := decide (a/2^i%2=1)

/-- The certificate only needs an over-cover of the complete cubic image. -/
def maskOK (v : Nat×Nat) : Bool :=
  (List.range v.1).all fun a => fastBit v.2 (subtractMod (a^3) a v.1)

theorem checked_mask_pass (q e : Nat) (v : Nat×Nat) (hl : 0<v.1)
    (hk : maskOK v=true) (ha : passAt q e v.1=true) :
    fastBit v.2 (subtractMod (powMod q v.1 e) q v.1)=true := by
  have b := (bitPassAt_true_iff q e v.1 hl).mpr ha
  rw [bitPassAt,cubicMask,bitsOf_spec] at b
  obtain ⟨x,hx,ex⟩ := b
  rw [←ex]
  exact (List.all_eq_true.mp hk) x hx

structure MaskStage where
  factor : Nat
  tests : List (Nat×Nat)

def MaskStage.forget (s : MaskStage) : Stage := ⟨s.factor,s.tests.map Prod.fst⟩

def maskLocal (q e : Nat) (v : Nat×Nat) : Bool :=
  if q%v.1=0 then true else fastBit v.2 (subtractMod (powMod q v.1 e) q v.1)

def maskStagePass (q e : Nat) (s : MaskStage) : Bool :=
  s.tests.all (maskLocal q e)

theorem maskStagePass_true (q e : Nat) (s : MaskStage)
    (hl : ∀ l∈s.forget.tests,1<l) (hm : s.tests.all maskOK=true)
    (hp : passStage q e s.forget.tests=true) : maskStagePass q e s=true := by
  apply List.all_eq_true.mpr
  intro v hv
  have mem : v.1∈s.forget.tests := List.mem_map.mpr ⟨v,hv,rfl⟩
  by_cases nz : q%v.1=0
  · simp [maskLocal,nz]
  · have old := (List.all_eq_true.mp hp) v.1 mem
    simp only [nz,if_false] at old
    simp only [maskLocal,nz,if_false]
    have pos := hl v.1 mem
    exact checked_mask_pass q e v (by omega) ((List.all_eq_true.mp hm) v hv) old

def maskDFS (q period e : Nat) : List MaskStage → Bool
  | [] => true
  | s::ss =>
    (List.range s.factor).any fun j =>
      maskStagePass q (e+period*j) s &&
        maskDFS q (period*s.factor) (e+period*j) ss

theorem maskDFS_keeps (p q m period : Nat) (ss : List MaskStage)
    (h : p^3+q=q^m+p) (hr : AllReady q period (ss.map MaskStage.forget))
    (hc : ss.all (fun s => s.tests.all maskOK)=true) :
    maskDFS q period (m%period) ss=true := by
  induction ss generalizing period with
  | nil => rfl
  | cons s ss ih =>
    have ⟨a,b⟩ := hr
    have ⟨c,d⟩ := Bool.and_eq_true_iff.mp hc
    have hf : 0<s.factor := a.1
    have E := Nat.mod_mul (x:=m) (a:=period) (b:=s.factor)
    apply List.any_eq_true.mpr
    refine ⟨m/period%s.factor,List.mem_range.mpr (Nat.mod_lt _ hf),?_⟩
    rw [←E]
    exact Bool.and_eq_true_iff.mpr ⟨maskStagePass_true q _ s
      (fun l hl => (a.2 l hl).1) c (passStage_actual p q period m s.forget h a),
      ih (period*s.factor) b d⟩

/-- Removing only checked nontrivial divisors may over-include composites,
    but cannot remove any prime-like base. -/
def primeCover (q maxD : Nat) : Bool :=
  (List.range' 2 maxD).all fun d => decide (q≤d ∨ q%d≠0)

theorem noFactors_primeCover (q maxD : Nat) (h : NoFactors q) : primeCover q maxD=true := by
  apply List.all_eq_true.mpr
  intro d hd
  have hd2 := (List.mem_range'_1.mp hd).1
  apply decide_eq_true
  by_cases hqd : q≤d
  · exact Or.inl hqd
  · refine Or.inr ?_
    intro hz
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hz
    rcases h d k hk.symm with z|z
    · omega
    · rw [z,Nat.mul_one] at hk
      omega

def blockOK (q0 width maxD : Nat) (ss : List MaskStage) : Bool :=
  (List.range width).all fun i =>
    let q := q0+24*i
    !(primeCover q maxD) || (!(maskDFS q 6 2 ss) && !(maskDFS q 6 4 ss))

theorem no_solution_checked_block (p m q0 width maxD i : Nat) (ss : List MaskStage)
    (hi : i<width) (hp : NoFactors (q0+24*i))
    (hm : m%6=2 ∨ m%6=4)
    (hr : AllReady (q0+24*i) 6 (ss.map MaskStage.forget))
    (hc : ss.all (fun s => s.tests.all maskOK)=true)
    (hs : blockOK q0 width maxD ss=true) :
    p^3+(q0+24*i) ≠ (q0+24*i)^m+p := by
  intro h
  have keep := maskDFS_keeps p (q0+24*i) m 6 ss h hr hc
  have b := (List.all_eq_true.mp hs) i (List.mem_range.mpr hi)
  simp only [noFactors_primeCover _ _ hp,Bool.not_true,Bool.false_or] at b
  rcases hm with u|u <;> simp [u] at keep <;> simp [keep] at b

def ms0 : MaskStage := ⟨1,[(7,0x5b)]⟩
def ms1 : MaskStage := ⟨2,[(5,0x13),(13,0xded)]⟩
def ms2 : MaskStage := ⟨2,[]⟩
def ms3 : MaskStage := ⟨5,[(11,0x667),(31,0x2f9e79f5),(41,0xde65fe99ed)]⟩
def ms4 : MaskStage := ⟨7,[(71,0x1fbd5bbcc33ddabdf9),(211,0x4bd7febf6e19db4bede977fba0f05dfee97b7d2db9876fd7febd3),(281,0x1eb6a4faf7fc7effbced75d7709ee1646eefddd89a1de43baebadcf7fdf8ffbd7c95b5f)]⟩
def ms5 : MaskStage := ⟨3,[(19,0x7666f),(37,0x15fb9277eb),(127,0x2f9aecff47ffa26bd645ffe2ff3759f5),(181,0x1ffa74fd19eacbf3fcb6d761badb4ff3f4d5e62fcb97ff)]⟩
def ms6 : MaskStage := ⟨2,[(113,0x1ee3a93fdf1d3f87f2e3eff2571df)]⟩
def ms7 : MaskStage := ⟨11,[(23,0x7742ef),(67,0x6ffb48f999f12dff7),(89,0x1dadf3b9fd3032fe773ed6f),(331,0x3ff757fff976bb6c34c7fb812f7997ffb67cef0bd0bd0f73e6dffe99ef481dfe32c36dd6e9fffeaeffd)]⟩

def pilotStages : List MaskStage := [ms0,ms1,ms2,ms3,ms4,ms5,ms6,ms7]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem maskRow0 : ms0.tests.all maskOK=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem maskRow1 : ms1.tests.all maskOK=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem maskRow2 : ms2.tests.all maskOK=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem maskRow3 : ms3.tests.all maskOK=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem maskRow4 : ms4.tests.all maskOK=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem maskRow5 : ms5.tests.all maskOK=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem maskRow6 : ms6.tests.all maskOK=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem maskRow7 : ms7.tests.all maskOK=true := by decide +kernel

theorem pilotMasksOK : pilotStages.all (fun s => s.tests.all maskOK)=true := by
  simp [pilotStages,maskRow0,maskRow1,maskRow2,maskRow3,maskRow4,maskRow5,maskRow6,maskRow7]

theorem pilotConfig : configOK 6 (pilotStages.map MaskStage.forget)=true := by decide +kernel

theorem pilotMembers :
    ((pilotStages.map MaskStage.forget).flatMap fun s => s.tests).all
      (fun l => (referenceStages.flatMap fun s => s.tests).contains l)=true := by decide +kernel

theorem pilotReady (q : Nat) : AllReady q 6 (pilotStages.map MaskStage.forget) := by
  apply allReady_of_Fermat q 6 _ pilotConfig
  intro l hm h0
  exact reference_fermat_all q l (List.contains_iff_mem.mp ((List.all_eq_true.mp pilotMembers) l hm)) h0

set_option maxRecDepth 13000 in
set_option maxHeartbeats 7500000 in
theorem firstBlock : blockOK 25 42 35 pilotStages=true := by decide +kernel

theorem firstBlock_no_solution (p m i : Nat) (hi : i<42)
    (hp : NoFactors (25+24*i)) (hm : m%6=2 ∨ m%6=4) :
    p^3+(25+24*i)≠(25+24*i)^m+p :=
  no_solution_checked_block p m 25 42 35 i pilotStages hi hp hm
    (pilotReady _) pilotMasksOK firstBlock

#print axioms checked_mask_pass
#print axioms maskStagePass_true
#print axioms maskDFS_keeps
#print axioms noFactors_primeCover
#print axioms no_solution_checked_block
#print axioms pilotMasksOK
#print axioms pilotReady
#print axioms firstBlock
#print axioms firstBlock_no_solution

theorem squares_odd_mod8 (q : Nat) (ho : q%2=1) : q^2%8=1 := by
  have a : (q%8)%2=1 := (Nat.mod_mod_of_dvd q (by decide : 2∣8)).trans ho
  have b : q%8<8 := Nat.mod_lt _ (by decide)
  have c : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by omega
  rw [Nat.pow_mod]
  rcases c with e|e|e|e <;> rw [e] <;> decide

theorem cubes_odd_mod8 (p : Nat) (ho : p%2=1) : p^3%8=p%8 := by
  have a : (p%8)%2=1 := (Nat.mod_mod_of_dvd p (by decide : 2∣8)).trans ho
  have b : p%8<8 := Nat.mod_lt _ (by decide)
  have c : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rw [Nat.pow_mod]
  rcases c with e|e|e|e <;> rw [e] <;> decide

theorem cubes_mod3 (p : Nat) : p^3%3=p%3 := by
  have b : p%3<3 := Nat.mod_lt _ (by decide)
  have c : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
  rw [Nat.pow_mod]
  rcases c with e|e|e <;> rw [e] <;> decide

theorem squares_nonzero_mod3 (q : Nat) (hq : q%3≠0) : q^2%3=1 := by
  have b : q%3<3 := Nat.mod_lt _ (by decide)
  have c : q%3=1 ∨ q%3=2 := by omega
  rw [Nat.pow_mod]
  rcases c with e|e <;> rw [e] <;> decide

theorem cubic_congruence (p q m l : Nat) (h : p^3+q=q^m+p) :
    (p^3%l+q%l)%l=(q^m%l+p%l)%l :=
  (Nat.add_mod (p^3) q l).symm.trans
    ((congrArg (fun a : Nat => a%l) h).trans (Nat.add_mod (q^m) p l))

theorem even_cubic_q_grid (p q m : Nat) (hp : p%2=1) (hq : q%2=1)
    (hn : NoFactors q) (hm : m%2=0) (h : p^3+q=q^m+p) : q%24=1 := by
  have b8 := reduce_power q 8 2 m (by decide) (squares_odd_mod8 q hq)
  rw [hm,Nat.pow_zero] at b8
  have e8 := cubic_congruence p q m 8 h
  rw [cubes_odd_mod8 p hp,b8,Nat.add_comm (p%8) (q%8)] at e8
  have q8 : q%8=1 := add_cancel_lt _ _ (p%8) 8 (Nat.mod_lt _ (by decide)) (by decide) e8
  have q3ne : q%3≠0 := by
    intro z
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero z
    rcases hn 3 a ha.symm with impossible|a1
    · omega
    · rw [a1,Nat.mul_one] at ha
      omega
  have b3 := reduce_power q 3 2 m (by decide) (squares_nonzero_mod3 q q3ne)
  rw [hm,Nat.pow_zero] at b3
  have e3 := cubic_congruence p q m 3 h
  rw [cubes_mod3 p,b3,Nat.add_comm (p%3) (q%3)] at e3
  have q3 : q%3=1 := add_cancel_lt _ _ (p%3) 3 (Nat.mod_lt _ (by decide)) (by decide) e3
  have q248 := (Nat.mod_mod_of_dvd q (by decide : 8∣24)).trans q8
  have q243 := (Nat.mod_mod_of_dvd q (by decide : 3∣24)).trans q3
  have b : q%24<24 := Nat.mod_lt _ (by decide)
  omega

theorem even_cubic_m_grid (m : Nat) (he : m%2=0) (hn : m%3≠0) :
    m%6=2 ∨ m%6=4 := by
  have h2 := (Nat.mod_mod_of_dvd m (by decide : 2∣6)).trans he
  have h3 : (m%6)%3≠0 := by simpa only [Nat.mod_mod_of_dvd m (by decide : 3∣6)] using hn
  have bm : m%6<6 := Nat.mod_lt _ (by decide)
  omega

theorem q_grid_index (q : Nat) (hq : 2≤q) (hm : q%24=1) :
    ∃ i : Nat, q=25+24*i := by
  have e := Nat.mod_add_div q 24
  rw [hm] at e
  exact ⟨q/24-1,by omega⟩

theorem firstBlock_even_cubic (p q m : Nat) (hp : p%2=1) (hq : q%2=1)
    (hn : NoFactors q) (hqmin : 2≤q) (hqmax : q<1033)
    (he : m%2=0) (ht : m%3≠0) : p^3+q≠q^m+p := by
  intro heq
  obtain ⟨i,rfl⟩ := q_grid_index q hqmin (even_cubic_q_grid p q m hp hq hn he heq)
  exact firstBlock_no_solution p m i (by omega) hn (even_cubic_m_grid m he ht) heq

#print axioms squares_odd_mod8
#print axioms cubes_odd_mod8
#print axioms cubes_mod3
#print axioms squares_nonzero_mod3
#print axioms cubic_congruence
#print axioms even_cubic_q_grid
#print axioms even_cubic_m_grid
#print axioms q_grid_index
#print axioms firstBlock_even_cubic

end CubicExponentLift
