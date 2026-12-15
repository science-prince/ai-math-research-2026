import RepRoot
import Nine
open F22 R19 VerifiedTen Project19
namespace Demonstration
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem small {p : Nat} (gt : 1<p)
    (test : (List.range p).all (fun j => decide (j≤1 ∨ p%j≠0)) = true) : Pr p := by
  refine irr gt ?_
  intro j gt1 hd
  by_cases eq : j=p
  · exact eq
  have le := Nat.le_of_dvd (by omega : 0<p) hd
  have rp := of_decide_eq_true (List.all_eq_true.mp test j (List.mem_range.mpr (by omega)))
  have h := Nat.mod_eq_zero_of_dvd hd; omega

theorem checked (k m q t : Nat) (hk : Pr k) (km : k=2*m+1)
    (hq : Pr q) (cop : Nat.Coprime (2*k) q) (ef : 5^m+1=2*t*q)
    (large : 5*t^2+(2*k)*(5*t)+(2*k)*(2*k) <
      (1+(5*t^2-1)%((2*k)*(2*k)))*((2*k)*q+1))
    (sz : M k-1<2^(3*k))
    (root : mp (M k) (3*k) 2 (M k-1)=1)
    (ne : mp (M k) (3*k) 2 ((M k-1)/q)≠1) : Pr (M k) := by
  rw [fast _ _ _ _ sz] at root
  rw [fast _ _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) sz)] at ne
  exact fermatCriterion _ _ _ _ 2 hk km hq cop ef large root ne
theorem checked11 : Pr (M 11) :=
  checked 11 5 521 3 (small (by decide +kernel) (by decide +kernel)) (by decide +kernel) p521 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms checked11
theorem checked13 : Pr (M 13) :=
  checked 13 6 601 13 (small (by decide +kernel) (by decide +kernel)) (by decide +kernel) p601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms checked13
theorem checked47 : Pr (M 47) :=
  checked 47 23 42272797713043 141 (small (by decide +kernel) (by decide +kernel)) (by decide +kernel) p42272797713043 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms checked47
theorem checked149 : Pr (M 149) :=
  checked 149 74 510241095096183757930733363918820917976121 5187700453 (small (by decide +kernel) (by decide +kernel)) (by decide +kernel) p510241095096183757930733363918820917976121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms checked149
end Demonstration
