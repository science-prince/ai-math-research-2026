import Init
namespace Polar
/- A cyclic list of half-gap weights (in whole units; each incidence contributes
half the incident weight). 'start' is repeated as the final endpoint. -/
inductive Links (finish : Int) : Int → List Int → Int → Prop where
  | last {start gap : Int} (h : start + finish ≤ 2 * gap) :
      Links finish start [] gap
  | more {start next gap tail : Int} {weights : List Int}
      (h : start + next ≤ 2 * gap) (rest : Links finish next weights tail) :
      Links finish start (next :: weights) (gap + tail)

theorem walk {a b t : Int} {xs : List Int} (h : Links b a xs t) :
    a + b + 2*xs.sum ≤ 2*t := by
  induction h with
  | last e => simpa using e
  | more e _ ih => rw [List.sum_cons]; omega

theorem budget {a t : Int} {xs : List Int} (h : Links a a xs t) :
    (a :: xs).sum ≤ t := by
  have := walk h
  rw [List.sum_cons]
  omega

theorem replicateSum (n : Nat) (a : Int) :
    (List.replicate n a).sum = (n : Int) * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Int.natCast_succ,
                       Int.add_mul, Int.one_mul]; omega

theorem forbid16 :
    ¬ Links 126393 126393 (List.replicate 15 126393) 2000000 := by
  intro h
  have z := budget h
  rw [List.sum_cons, replicateSum] at z
  omega

theorem forbid7 :
    ¬ Links 300000 300000 (List.replicate 6 300000) 2000000 := by
  intro h
  have z := budget h
  rw [List.sum_cons, replicateSum] at z
  omega

theorem pairWeight {a b d g : Int} (ha : a ≤ d) (hb : b ≤ d)
    (hg : min a b ≤ g) : (2*a-d)+(2*b-d) ≤ 2*g := by omega

theorem residual {a : Int} {xs core : List Int}
    (h : Links a a xs 2000000)
    (hh : (a :: xs).sum = (List.replicate 15 126393).sum + core.sum) :
    core.sum ≤ 104105 := by
  have z := budget h
  rw [replicateSum] at hh
  omega

#print axioms residual
#print axioms pairWeight
#print axioms forbid16
#print axioms forbid7
end Polar
