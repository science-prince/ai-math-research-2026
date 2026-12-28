import Lean
namespace OddCubic

theorem identity (p q h e t : Int) (he : e*e=1) (ht : t=p*h+e) (hp : 0<p)
    (hw : p^3-p = q*t^2-q) : p*(p-q*h^2)=1+2*(e*q*h) := by
  apply Int.eq_of_mul_eq_mul_left (a:=p) (by omega)
  grind

theorem sqIdentity (p q h e k : Int) (he : e*e=1) (hk : p*k=1+2*(e*q*h))
    (hu : k=p-q*h^2) : (p*k-1)*(p*k-1)=4*q*(p-k) := by
  rw [show p*k-1=2*(e*q*h) by omega]
  grind

theorem small (p q k : Int) (hq : 0<q) (hp : q<p)
    (h : (p*k-1)*(p*k-1)=4*q*(p-k)) : -1 ≤ k ∧ k ≤ 1 := by
  by_cases pos : 2 ≤ k
  · have H := Int.mul_le_mul_of_nonneg_left pos (show 0≤p by omega)
    rw [Int.mul_comm p 2] at H
    have U := Int.mul_le_mul_of_nonneg_left (show 2*(p-k) ≤ p*k-1 by omega) (show 0≤2*q by omega)
    have V := Int.mul_lt_mul_of_pos_right (show 2*q < p*k-1 by omega) (show 0<p*k-1 by omega)
    rw [show 2*q*(2*(p-k))=4*q*(p-k) by grind] at U
    omega
  · by_cases neg : k ≤ -2
    · have H := Int.mul_le_mul_of_nonneg_left neg (show 0≤p-2 by omega)
      rw [show (p-2)*k = p*k-2*k by grind, show (p-2)*(-2)=4-2*p by grind] at H
      have U := Int.mul_le_mul_of_nonneg_left (show 2*(p-k)-3 ≤ 1-p*k by omega) (show 0≤2*p+1 by omega)
      have V := Int.mul_le_mul_of_nonneg_right (show 2*p+1 ≤ 1-p*k by omega) (show 0≤1-p*k by omega)
      have W := Int.mul_le_mul_of_nonneg_right (show 4*q≤4*(p-1) by omega) (show 0≤p-k by omega)
      rw [show (1-p*k)*(1-p*k)=(p*k-1)*(p*k-1) by grind] at V
      rw [show (2*p+1)*(2*(p-k)-3)=4*(p-1)*(p-k)-6*k-3 by grind] at U
      omega
    · omega

theorem signs (p q h e t : Int) (he : e*e=1) (ht : t=p*h+e) (hp : q<p) (hq : 0<q)
    (hw : p^3-p = q*t^2-q) : p=4*q+1 ∨ p=4*q-1 := by
  have a := identity p q h e t he ht (by omega) hw
  have b := sqIdentity p q h e _ he a rfl
  have nz : p-q*h^2 ≠ 0 := by
    intro f
    rw [f, Int.mul_zero] at a
    omega
  have w := small p q _ hq hp b
  by_cases pos : p-q*h^2=1
  · rw [pos, Int.mul_one, Int.mul_comm (4*q)] at b
    have := Int.eq_of_mul_eq_mul_left (show p-1≠0 by omega) b
    omega
  · rw [show p-q*h^2 = -1 by omega] at b
    have u : (p+1)*(p+1)=(p+1)*(4*q) := by grind
    have := Int.eq_of_mul_eq_mul_left (show p+1≠0 by omega) u
    omega
theorem divisor (q w : Int) (hq : 3≤q) (eqn : q*w=9) : q=3 ∨ q=9 := by
  have h : 0<w := by
    by_cases bad : w≤0
    · have H := Int.mul_le_mul_of_nonneg_left bad (show 0≤q by omega)
      rw [Int.mul_zero] at H
      omega
    · omega
  have H := Int.mul_le_mul_of_nonneg_right hq (show 0≤w by omega)
  have cases : w=1 ∨ w=2 ∨ w=3 := by omega
  rcases cases with a|a|a <;> rw [a, Int.mul_comm] at eqn <;> omega

theorem classify (p q h e t u : Int) (he : e*e=1) (ht : t=p*h+e) (hp : q<p)
    (hq : 3≤q) (div : t=q^2*u)
    (hw : p^3-p = q*t^2-q) : p=13 ∧ q=3 ∧ t^2=729 := by
  have S := signs p q h e t he ht hp (by omega) hw
  have B : ∃ s : Int, p=4*q+s ∧ s*s=1 := by
    rcases S with f|f
    · exact ⟨1,f,rfl⟩
    · exact ⟨-1,by omega,by decide⟩
  obtain ⟨s,ps,ss⟩ := B
  have v : q*(q^3*u^2-64*q-48*s)=9 := by
    apply Int.eq_of_mul_eq_mul_left (a:=q) (by omega)
    rw [ps,div] at hw
    clear S ht he hp ps div
    grind
  have eq := divisor q _ hq v
  rcases eq with eq|eq
  case inr =>
    subst q
    have fs : s=1 ∨ s= -1 := by omega
    have g : 729*u^2 = 577+48*s := by grind
    omega
  case inl =>
    clear ps
    subst q
    rcases S with f|f
    · have a : p=13 := by omega
      subst p
      exact ⟨rfl,rfl,by grind⟩
    · have a : p=11 := by omega
      subst p
      rw [div] at hw
      have g : 81*u^2=441 := by grind
      omega

theorem oddExp (p q h e : Int) (d : Nat) (he : e*e=1) (ht : q^(2+d)=p*h+e)
    (hp : q<p) (hq : 3≤q) (hw : p^3-p = q^((2+d)*2+1)-q) :
    p=13 ∧ q=3 ∧ (2+d)*2+1=7 := by
  rw [Int.pow_add, Int.pow_mul, Int.pow_one, Int.mul_comm] at hw
  have A := classify p q h e _ (q^d) he ht hp hq (Int.pow_add q 2 d) hw
  refine ⟨A.1,A.2.1,?_⟩
  have T := A.2.2
  rw [← Int.pow_mul, A.2.1, show (729:Int)=3^6 by decide] at T
  by_cases lt : (2+d)*2 < 6
  · have := Int.pow_lt_pow_of_lt (show 1<(3:Int) by decide) lt
    omega
  by_cases gt : 6 < (2+d)*2
  · have := Int.pow_lt_pow_of_lt (show 1<(3:Int) by decide) gt
    omega
  omega
end OddCubic

namespace CubicOddExact

theorem only_seven (p q : Int) (m : Nat) (hq : 3≤q) (hqp : q<p)
    (hnot : ¬p∣q) (hprime : ∀ a b : Int, p∣a*b → p∣a ∨ p∣b)
    (hm : m%2=1) (hm5 : 5≤m) (eq : p^3-p = q^m-q) :
    p=13 ∧ q=3 ∧ m=7 := by
  let d := m/2-2
  have hd : m=(2+d)*2+1 := by unfold d; omega
  let t := q^(2+d)
  have te : p^3-p=q*t^2-q := by
    rw [hd,Int.pow_add,Int.pow_mul,Int.pow_one,Int.mul_comm] at eq
    exact eq
  have v : q*((t-1)*(t+1))=p*(p^2-1) := by grind
  have pv : p ∣ q*((t-1)*(t+1)) := ⟨p^2-1,v⟩
  have pp := (hprime q ((t-1)*(t+1)) pv).resolve_left hnot
  rcases hprime (t-1) (t+1) pp with ⟨h,hh⟩ | ⟨h,hh⟩
  · have e : t=p*h+1 := by omega
    rw [hd]
    exact OddCubic.oddExp p q h 1 d (by decide) e hqp hq (hd ▸ eq)
  · have e : t=p*h+(-1) := by omega
    rw [hd]
    exact OddCubic.oddExp p q h (-1) d (by decide) e hqp hq (hd ▸ eq)
#print axioms only_seven
end CubicOddExact
