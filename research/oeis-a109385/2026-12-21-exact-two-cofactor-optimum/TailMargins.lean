import Std
namespace TwoDistinguishedTails
private def margins (r d e t u l v : Nat) : Prop :=
  d*u*r + t*e < e*u*r^2 ∧
  t*e + d*u + d*u*r < 4*u*e + e*u*r ∧
  v*(d*u*r + t*e + d*u) < l*e*u*r^2 + 4*v*u*e ∧
  t*e + d*u*r < 4*e*u*r ∧
  t*e + d*u*r^2 < e*u*r^2
theorem largeMargins : margins 4 1 4 20 3 1 2 := by
  unfold margins
  decide
theorem smallMargins : margins 12 2 3 60 11 1 8 := by
  unfold margins
  decide
theorem smallTail : 60 * 16 < 11 * 12^3 := by decide
theorem largeLateTail : 20 * 3 < 3 * 4^5 := by decide
theorem largeTail (t : Nat) : 20 * (4 * (t+4) + 1) < 3 * 4^(t+4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t.succ + 4 = t + 4 + 1 by omega, Nat.pow_succ]
    omega
theorem largeRatio (m B b : Nat) (hb : b≤B) (hm : 3*B+1≤m) :
    4*((b+1)/2) ≤ m-b+1 := by omega
theorem smallRatio (m B b : Nat) (hb : b≤B) (hB : B≤15) (hm : 120≤m) :
    12*((b+1)/2) ≤ m-b+1 := by omega
theorem centralCap (m a : Nat) (ha : a ≤ (m+4)/3) (h : 120≤m) :
    3*(a-2)+1 ≤ m := by omega
#print axioms largeMargins
#print axioms smallMargins
#print axioms smallTail
#print axioms largeLateTail
#print axioms largeTail
#print axioms largeRatio
#print axioms smallRatio
#print axioms centralCap
end TwoDistinguishedTails
