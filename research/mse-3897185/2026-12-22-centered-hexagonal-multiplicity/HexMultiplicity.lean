import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq

namespace HexMultiplicity

def b (k : ℤ) : ℤ := 3*k+1
def d (k : ℤ) : ℤ := 3*k^2+3*k+1
def H (k : ℤ) : ℤ := 81*k^4-108*k^3+36*k^2-9*k+3 +
  3*k*(k-1)*(k-2)*b k^2*(b k-1)^3
def X (k : ℕ) : ℤ := b k^(3*k+2)+b k+1

theorem bernoulli_tail (y : ℤ) (k : ℕ) :
    ∃ r : ℤ, 6*(1+y)^k =
      6+6*(k:ℤ)*y+3*(k:ℤ)*((k:ℤ)-1)*y^2+
      (k:ℤ)*((k:ℤ)-1)*((k:ℤ)-2)*y^3 + y^4*r := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r*(1+y) + (k:ℤ)*((k:ℤ)-1)*((k:ℤ)-2), ?_⟩
    rw [Nat.cast_succ, pow_succ, ← mul_assoc, hr]
    ring

theorem expansion (k : ℕ) :
    ∃ r : ℤ, 6*X k=9*(d k)^2*
      (-(6*(k:ℤ)+1)+d k * H k+(d k)^2*(3*r)) := by
  let y : ℤ := 9*(k:ℤ)*d k
  have hc : b k ^ 3 = 1+y := by dsimp [b,d,y]; ring
  obtain ⟨r, hr⟩ := bernoulli_tail y k
  refine ⟨243*(k:ℤ)^4*(b k)^2*r, ?_⟩
  unfold X
  rw [pow_add, pow_mul, hc]
  have ha : 6*((1+y)^k * b k ^ 2 + b k + 1) =
       (6*(1+y)^k)*b k^2+6*(b k+1) := by ring
  rw [ha, hr]
  dsimp [b,d,H,y]
  ring


theorem d_odd (k : ℤ) : d k % 2 = 1 := by
  let t := k/2
  have h : k = 2*t ∨ k = 2*t+1 := by dsimp [t]; omega
  rcases h with h|h
  · have hd : d k = 2*(3*t*(2*t+1))+1 := by rw [h]; unfold d; ring
    omega
  · have hd : d k = 2*(3*(2*t+1)*(t+1))+1 := by rw [h]; unfold d; ring
    omega

theorem factorization (k : ℕ) :
    ∃ q r : ℤ, X k = 3*(d k)^2*q ∧ 2*q =
        -(6*(k:ℤ)+1)+d k*H k+(d k)^2*(3*r) := by
  obtain ⟨r, hr⟩ := expansion k
  let w := -(6*(k:ℤ)+1)+d k*H k+(d k)^2*(3*r)
  change 6*X k = 9*(d k)^2*w at hr
  have h2 : 2*X k = (3*(d k)^2)*w :=
    Int.eq_of_mul_eq_mul_left (by norm_num : (3:ℤ) ≠ 0) (by linear_combination hr)
  have hm : ((3*(d k)^2) : ℤ)%2 = 1 := by
    rw [pow_two, Int.mul_emod 3, Int.mul_emod (d k), d_odd]
    norm_num
  have hx := congrArg (fun a : ℤ => a%2) h2
  change (2*X k)%2 = ((3*(d k)^2)*w)%2 at hx
  rw [Int.mul_emod 2, Int.mul_emod (3*(d k)^2), hm] at hx
  have hw : w%2=0 := by omega
  obtain ⟨q,hq⟩ := Int.dvd_of_emod_eq_zero hw
  refine ⟨q,r,?_,hq.symm⟩
  apply Int.eq_of_mul_eq_mul_left (by norm_num : (2:ℤ) ≠ 0)
  rw [h2, hq]
  ring

def J (k : ℤ) : ℤ :=
    81*k^3-27*k^2+9*k + 3*k*(k-2)*b k^2*(b k-1)^3

theorem H_shape (k : ℤ) : H k = 3+(k-1)*J k := by unfold H J; ring

def HasResidual (k q r : ℤ) : Prop :=
    2*q = -(6*k+1)+d k*H k+(d k)^2*(3*r)

theorem residual_mod3 (k q r : ℤ) (h : HasResidual k q r) : q%3=1 := by
  let u := 27*k^4-36*k^3+12*k^2-3*k+1+
    k*(k-1)*(k-2)*b k^2*(b k-1)^3
  have hu : H k = 3*u := by dsimp [u,H]; ring
  have h0 : 2*q = -1+3*(-2*k + d k*u+(d k)^2*r) := by
    unfold HasResidual at h
    rw [hu] at h
    linear_combination h
  omega

theorem divisor_linear (k q r m : ℤ) (h : HasResidual k q r)
    (hq : m∣q) (hd : m∣d k) : m∣6*k+1 := by
  obtain ⟨a,ha⟩ := hq
  obtain ⟨c,hc⟩ := hd
  refine ⟨c*H k + m*c^2*(3*r)-2*a, ?_⟩
  unfold HasResidual at h
  rw [ha,hc] at h
  linear_combination h

theorem common_divisor (k q r m : ℤ) (h : HasResidual k q r)
    (hq : m∣q) (hd : m∣d k) : m∣7 := by
  obtain ⟨a,ha⟩ := divisor_linear k q r m h hq hd
  obtain ⟨c,hc⟩ := hd
  refine ⟨12*c-a*(6*k+5), ?_⟩
  calc
    7 = 12*d k-(6*k+1)*(6*k+5) := by unfold d; ring
    _ = _ := by rw [ha,hc]; ring

theorem seven_residual (k q r : ℤ) (h : HasResidual k q r)
    (hk : k % 7 = 1) : q%49=7 := by
  let z := k/7
  have hz : k=7*z+1 := by dsimp [z]; omega
  let D := 2*z+1
  let E := 3*z^2+z
  let j := z*J k
  have hd : d k = 7*D+49*E := by rw [hz]; dsimp [d,D,E]; ring
  have hH : H k = 3+7*j := by
    rw [H_shape]
    have hz' : k-1=7*z := by omega
    rw [hz']
    dsimp [j]
    ring
  have he : 2*q = 14+49*(D*j+3*E+7*E*j+(D+7*E)^2*(3*r)) := by
    unfold HasResidual at h
    rw [hd,hH] at h
    have hk' : -(6*k+1) = -42*z-7 := by rw [hz]; ring
    rw [hk'] at h
    dsimp [D] at h ⊢
    linear_combination h
  omega

theorem common_seven_iff (k q r : ℤ) (h : HasResidual k q r) :
    ((7:ℤ)∣q ∧ (7:ℤ)∣d k) ↔ k%7=1 := by
  constructor
  · intro ⟨hq, hd⟩
    obtain ⟨v,hv⟩ := divisor_linear k q r 7 h hq hd
    omega
  · intro hk
    have hq := seven_residual k q r h hk
    let z := k/7
    have hz : k=7*z+1 := by dsimp [z]; omega
    constructor
    · exact Int.dvd_of_emod_eq_zero (by omega : q%7=0)
    · refine ⟨21*z^2+9*z+1, ?_⟩
      rw [hz]; unfold d; ring


theorem exact_hexagonal_multiplicity (k n : ℕ) (hn : n=3*k+2) :
    ∃ q : ℤ, (↑((n-1)^n+n) : ℤ) = 3*(d k)^2*q ∧ q%3=1 ∧
      (∀ m : ℤ, m∣q → m∣d k → m∣7) ∧
      (((7:ℤ)∣q ∧ (7:ℤ)∣d k) ↔ (k:ℤ)%7=1) ∧
      ((k:ℤ)%7=1 → q%49=7) := by
  obtain ⟨q,r,hX,hr⟩ := factorization k
  have hr' : HasResidual k q r := hr
  have he : (↑((n-1)^n+n) : ℤ) = X k := by
    subst n
    rw [show 3*k+2-1=3*k+1 by omega]
    unfold X b
    push_cast
    ring
  refine ⟨q, he.trans hX, residual_mod3 k q r hr',
    fun m hm hd => common_divisor k q r m hr' hm hd,
    common_seven_iff k q r hr',
    seven_residual k q r hr'⟩

theorem edge_zero : d 0 = 1 ∧ X 0 = 3 := by norm_num [d, X, b]

#print axioms bernoulli_tail
#print axioms expansion
#print axioms factorization
#print axioms divisor_linear
#print axioms common_divisor
#print axioms residual_mod3
#print axioms seven_residual
#print axioms common_seven_iff
#print axioms exact_hexagonal_multiplicity
#print axioms edge_zero

end HexMultiplicity
