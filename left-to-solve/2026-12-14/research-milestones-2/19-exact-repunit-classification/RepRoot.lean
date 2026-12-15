import GapRoot
open F22 R19
namespace Project19
set_option maxHeartbeats 1500000

/-- Prime-index repunit criterion, with only a nonconstant residue mod N required. -/
theorem repunitCriterion (k m q t a : Nat) (hk : Pr k) (km : k=2*m+1)
    (hq : Pr q) (cop : Nat.Coprime (2*k) q) (ef : 5^m+1=2*t*q)
    (large : 5*t^2+(2*k)*(5*t)+(2*k)*(2*k) <
      (1+(5*t^2-1)%((2*k)*(2*k)))*((2*k)*q+1))
    (root : a^q % M k=1) (ne : a%M k≠1) : Pr (M k) := by
  have hh := hk.1
  have sz := Nat.pow_le_pow_right (by decide : 0<5) (show 2≤k by omega)
  rw [rep k] at sz
  have mn : 1<M k := by omega
  have odd : k%2=1 := by omega
  have eq : M k+5*t*q=1+5*t^2*q^2 := by
    have f := rep k
    rw [km, Nat.pow_succ, Nat.mul_comm 2 m, Nat.pow_mul] at f
    have g := congrArg (fun z => z^2) ef
    grind
  exact rootCriterion _ _ _ _ _ _ mn (by omega) hq cop
    (fun _ hp hd => base hp hk odd hd) eq large root ne

theorem fermatCriterion (k m q t b : Nat) (hk : Pr k) (km : k=2*m+1)
    (hq : Pr q) (cop : Nat.Coprime (2*k) q) (ef : 5^m+1=2*t*q)
    (large : 5*t^2+(2*k)*(5*t)+(2*k)*(2*k) <
      (1+(5*t^2-1)%((2*k)*(2*k)))*((2*k)*q+1))
    (root : b^(M k-1) % M k=1) (ne : b^((M k-1)/q)%M k≠1) : Pr (M k) := by
  apply repunitCriterion _ _ _ _ _ hk km hq cop ef large _ ne
  have eq : M k+5*t*q=1+5*t^2*q^2 := by
    have f := rep k
    rw [km, Nat.pow_succ, Nat.mul_comm 2 m, Nat.pow_mul] at f
    have g := congrArg (fun z => z^2) ef
    grind
  have dv : q ∣ M k-1 := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_left q (5*t))).mp
    rw [show M k-1+5*t*q=5*t^2*q^2 by
      have h := hk.1
      have sz := Nat.pow_le_pow_right (by decide : 0<5) (show 2≤k by omega)
      rw [rep k] at sz
      omega,Nat.pow_two q]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  rw [← Nat.pow_mul, Nat.div_mul_cancel dv]
  exact root
#print axioms repunitCriterion
#print axioms fermatCriterion
end Project19
