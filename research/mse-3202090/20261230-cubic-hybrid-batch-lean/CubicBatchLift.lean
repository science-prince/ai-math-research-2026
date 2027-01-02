
namespace CubicBatchLift

open CubicExponentLift

def repeatCount (width l : Nat) : Nat := (width/l).log2+1

theorem full_wheel_covers (width l : Nat) (hl : 0<l) :
    width<l*2^repeatCount width l := by
  rw [Nat.mul_comm l]
  exact (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_log2_self (n:=width/l))

def localTest (q e l : Nat) : Bool := (q%l==0) || bitPassAt q e l

def batchLocalMask (q0 width e l : Nat) : Nat :=
  repeatPow2 l (periodicPattern l (fun j=>localTest (q0+24*j) e l)) (repeatCount width l)

theorem batch_local_mask_bit (q0 width e l j : Nat) (hl : 0<l) (hj : j<width) :
    (batchLocalMask q0 width e l).testBit j=localTest (q0+24*j) e l := by
  rw [batchLocalMask,periodicWheel_correct _ _ _ hl]
  have he : j<l*2^repeatCount width l := Nat.lt_trans hj (full_wheel_covers width l hl)
  have qm : (q0+24*(j%l))%l=(q0+24*j)%l := by
    rw [Nat.add_mod _ (24*(j%l)),Nat.add_mod _ (24*j),
      Nat.mul_mod _ (j%l),Nat.mul_mod _ j,Nat.mod_mod]
  have ep : powMod (q0+24*(j%l)) l e=powMod (q0+24*j) l e := by
    rw [powMod_eq,powMod_eq,Nat.pow_mod (q0+24*(j%l)),Nat.pow_mod (q0+24*j),qm]
  simp only [he,decide_true,Bool.true_and,localTest,bitPassAt,subtractMod,ep,qm]

theorem test_true_of_scalar (q e l : Nat) (hl : 0<l)
    (t : (if q%l=0 then true else passAt q e l)=true) :
    localTest q e l=true := by
  by_cases h : q%l=0
  · simp [localTest,h]
  · have t' : passAt q e l=true := by simpa [h] using t
    have u := (bitPassAt_true_iff q e l hl).mpr t'
    simp [localTest,u]

def groupMask (q0 width e : Nat) : Nat→List Nat→Nat
  | m,[] => m
  | m,l::ls => if m=0 then 0 else groupMask q0 width e (m &&& batchLocalMask q0 width e l) ls

theorem group_mask_keeps (q0 width e j bits : Nat) (ls : List Nat) (hj : j<width)
    (hb : bits.testBit j=true) (hls : ∀ l∈ls,0<l)
    (hpass : passStage (q0+24*j) e ls=true) :
    (groupMask q0 width e bits ls).testBit j=true := by
  induction ls generalizing bits with
  | nil => exact hb
  | cons l ls ih =>
    have hb0 : bits≠0 := by
      intro z
      subst bits
      simp at hb
    rw [groupMask,if_neg hb0]
    have t := (List.all_eq_true.mp hpass) l List.mem_cons_self
    have tl : (batchLocalMask q0 width e l).testBit j=true :=
      (batch_local_mask_bit q0 width e l j (hls l List.mem_cons_self) hj).trans
        (test_true_of_scalar _ _ _ (hls l List.mem_cons_self) t)
    have hs : passStage (q0+24*j) e ls=true := by
      apply List.all_eq_true.mpr
      intro l lm
      exact (List.all_eq_true.mp hpass) l (List.mem_cons_of_mem _ lm)
    apply ih _ _ (fun l lm=>hls l (List.mem_cons_of_mem _ lm)) hs
    simp only [Nat.testBit_and,hb,tl,Bool.and_self]

def maskLift (q0 width period : Nat) (s : Stage) (xs : List (Nat×Nat)) :
    List (Nat×Nat) :=
  xs.flatMap (fun p =>
    ((List.range s.factor).map fun j =>
      let e := p.1+period*j
      (e,groupMask q0 width e p.2 s.tests)).filter (fun x=>decide (x.2≠0)))

theorem mask_lift_keeps (p q0 m width period j : Nat) (s : Stage) (xs : List (Nat×Nat))
    (h : p^3+(q0+24*j)=(q0+24*j)^m+p)
    (hR : Ready (q0+24*j) period s) (hj : j<width)
    (old : ∃ b,(m%period,b)∈xs ∧ b.testBit j=true) :
    ∃ b,(m%(period*s.factor),b)∈maskLift q0 width period s xs ∧ b.testBit j=true := by
  obtain ⟨b,hm,hb⟩ := old
  let r := m%(period*s.factor)
  let bn := groupMask q0 width r b s.tests
  have hb' : bn.testBit j=true := group_mask_keeps q0 width r j b s.tests hj hb
    (fun l lm=>Nat.zero_lt_of_lt (hR.2 l lm).1)
    (passStage_actual p (q0+24*j) period m s h hR)
  have ne : bn≠0 := by
    intro z
    rw [z] at hb'
    simp at hb'
  refine ⟨bn,List.mem_flatMap.mpr ⟨(m%period,b),hm,List.mem_filter.mpr ⟨?_,decide_eq_true ne⟩⟩,hb'⟩
  have eq : m%period+period*(m/period%s.factor)=r :=
    (Nat.mod_mul (x:=m) (a:=period) (b:=s.factor)).symm
  apply List.mem_map.mpr
  refine ⟨m/period%s.factor,List.mem_range.mpr (Nat.mod_lt _ hR.1),?_⟩
  change (m%period+period*(m/period%s.factor),groupMask q0 width (m%period+period*(m/period%s.factor)) b s.tests)=(r,bn)
  rw [eq]

def maskRun (q0 width : Nat) : Nat→List (Nat×Nat)→List Stage→List (Nat×Nat)
  | _,xs,[] => xs
  | period,xs,s::ss => maskRun q0 width (period*s.factor) (maskLift q0 width period s xs) ss

theorem mask_run_keeps (p q0 m width period j : Nat) (ss : List Stage) (xs : List (Nat×Nat))
    (h : p^3+(q0+24*j)=(q0+24*j)^m+p) (hj : j<width)
    (rd : AllReady (q0+24*j) period ss)
    (old : ∃ b,(m%period,b)∈xs ∧ b.testBit j=true) :
    ∃ b,(m%finalPeriod period ss,b)∈maskRun q0 width period xs ss ∧ b.testBit j=true := by
  induction ss generalizing period xs with
  | nil => exact old
  | cons s ss ih =>
    obtain ⟨rs,rr⟩ := rd
    exact ih _ _ rr (mask_lift_keeps p q0 m width period j s xs h rs hj old)

def initial (width : Nat) : List (Nat×Nat) :=
  [(2,2^width-1),(4,2^width-1)]

theorem initial_keeps (m width j : Nat) (hj : j<width) (hm : m%6=2 ∨ m%6=4) :
    ∃ b,(m%6,b)∈initial width ∧ b.testBit j=true := by
  refine ⟨2^width-1,?_,?_⟩
  · rcases hm with hm|hm <;> simp [initial,hm]
  · simp [Nat.testBit_two_pow_sub_one,hj]

theorem all_ready_take (q d n : Nat) (s : List Stage) :
    AllReady q d s → AllReady q d (s.take n) := by
  induction n generalizing s d with
  | zero => exact fun _=>True.intro
  | succ n ih =>
    cases s with
    | nil => exact fun _=>True.intro
    | cons s ss =>
      rintro ⟨h,r⟩
      exact ⟨h,ih _ _ r⟩

theorem no_solution_at_zero_batch (p q0 width depth m j : Nat)
    (hj : j<width) (hm : m%6=2 ∨ m%6=4)
    (no : ∀ b∈maskRun q0 width 6 (initial width) (referenceStages.take depth),
      b.2.testBit j=false) :
    p^3+(q0+24*j)≠(q0+24*j)^m+p := by
  intro h
  obtain ⟨b,hb,bit⟩ := mask_run_keeps p q0 m width 6 j _ _ h hj
    (all_ready_take _ _ _ _ (reference_all_ready _)) (initial_keeps m width j hj hm)
  have z := no _ hb
  change b.testBit j=false at z
  rw [z] at bit
  contradiction

#print axioms full_wheel_covers
#print axioms batch_local_mask_bit
#print axioms test_true_of_scalar
#print axioms group_mask_keeps
#print axioms mask_lift_keeps
#print axioms mask_run_keeps
#print axioms initial_keeps
#print axioms all_ready_take
#print axioms no_solution_at_zero_batch

end CubicBatchLift
