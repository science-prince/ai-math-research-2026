import Std
set_option autoImplicit false

namespace StarSlots

def z (r : Int) (j : Nat) : Int :=
  if j % 2 = 0 then r + (j / 2 : Nat) else r - ((j + 1) / 2 : Nat)
def width (L r : Nat) : Nat := min (2*r) (2*(L-r)-1)

theorem first (r : Int) : z r 0 = r ∧ z r 1 = r-1 := by simp [z]

theorem widthLeft {L r : Nat} (h : 2*r < L) : width L r = 2*r := by
  unfold width
  exact Nat.min_eq_left (by omega)

theorem widthRight {L r : Nat} (h : L ≤ 2*r) (hr : r < L) :
    width L r = 2*(L-r)-1 := by
  unfold width
  exact Nat.min_eq_right (by omega)

theorem leftEndpoint {L r : Nat} (h : 2*r < L) :
    z (r:Int) (width L r) = 2*(r:Int) := by
  rw [widthLeft h]
  unfold z
  split <;> omega

theorem rightEndpoint {L r : Nat} (h : L ≤ 2*r) (hr : r < L) :
    z (r:Int) (width L r) = 2*(r:Int)-(L:Int) := by
  rw [widthRight h hr]
  unfold z
  split <;> omega

theorem leftBounds {L r j : Nat} (h : 2*r < L) (hj : j ≤ width L r) :
    0 ≤ z (r:Int) j ∧ z (r:Int) j ≤ 2*(r:Int) := by
  rw [widthLeft h] at hj
  unfold z
  split <;> omega

theorem rightBounds {L r j : Nat} (h : L ≤ 2*r) (hr : r < L) (hj : j ≤ width L r) :
    2*(r:Int)-(L:Int) ≤ z (r:Int) j ∧ z (r:Int) j ≤ (L:Int)-1 := by
  rw [widthRight h hr] at hj
  unfold z
  split <;> omega

theorem evenTargetBoth {L p : Nat} (hL : L%2=0) (hp : p%2=0) (hlt : p<L) :
    p/2 < L ∧ (L+p)/2 < L ∧ 2*(p/2) < L ∧ L ≤ 2*((L+p)/2) ∧
    z (↑(p/2) : Int) (width L (p/2)) = p ∧
    z (↑((L+p)/2) : Int) (width L ((L+p)/2)) = p := by
  have h₁ : 2*(p/2) < L := by omega
  have h₂ : L ≤ 2*((L+p)/2) := by omega
  have h₃ : (L+p)/2 < L := by omega
  have h4 := leftEndpoint h₁
  have h5 := rightEndpoint h₂ h₃
  refine ⟨by omega,h₃,h₁,h₂,by omega,by omega⟩

theorem rightTarget {L p : Nat} (hp : p%2=L%2) (hlt : p<L) :
    z (↑((L+p)/2) : Int) (width L ((L+p)/2)) = p := by
  have h := rightEndpoint (by omega : L ≤ 2*((L+p)/2)) (by omega : (L+p)/2 < L)
  omega

theorem evenCenterNotLast {L r : Nat} (hL : L%2=0) (hr : r<L) :
    z (r:Int) (width L r) ≠ 1 := by
  by_cases h : 2*r < L
  · rw [leftEndpoint h]; omega
  · rw [rightEndpoint (by omega) hr]; omega

theorem zeroCenterOnlyTrivial {L r : Nat} (hL : L%2=1) (hr : r<L)
    (h : z (r:Int) (width L r) = 0) : r = 0 := by
  by_cases h' : 2*r<L
  · rw [leftEndpoint h'] at h; omega
  · rw [rightEndpoint (by omega) hr] at h; omega

theorem donorShape {r c : Int} {i : Nat} (hi : 0<i) (hc : z r i = c) :
    (z r (i-1) = 2*r-c-1 ∧ z r (i+1) = 2*r-c) ∨
    (z r (i-1) = 2*r-c ∧ z r (i+1) = 2*r-c-1) := by
  unfold z at *
  split at hc <;> split <;> split <;> omega

theorem donorRootInjective {c r s : Int} (h : 2*r-c=2*s-c) : r=s := by omega

theorem pairPosition {u v L : Nat} (huv : u<v) (hvL : v<L) :
    let r := (u+v+1)/2
    let d := v-u
    r<L ∧ 0<d ∧ d≤width L r ∧
      ((z (r:Int) (d-1)=u ∧ z (r:Int) d=v) ∨
       (z (r:Int) (d-1)=v ∧ z (r:Int) d=u)) := by
  dsimp only
  unfold width z
  rw [Nat.le_min]
  split <;> split <;> omega

theorem evenShift {a p : Nat} (ha : a%2=0) (hp : p%2=0) :
    (a+p)%2=0 := by omega

theorem oddReflection {H a p : Nat} (hH : H%2=1) (ha : a%2=1) (hp : p<H) :
    (a+(H-1-p))%2 = 1-p%2 := by omega

theorem reflectionSwapsBounds {H a x p : Nat} (hx : x<H) (hp : p<H) :
    (x≤p ↔ a+(H-1-p)≤a+(H-1-x)) ∧
    (p≤x ↔ a+(H-1-x)≤a+(H-1-p)) := by omega

#print axioms first
#print axioms widthLeft
#print axioms widthRight
#print axioms leftEndpoint
#print axioms rightEndpoint
#print axioms leftBounds
#print axioms rightBounds
#print axioms evenTargetBoth
#print axioms rightTarget
#print axioms evenCenterNotLast
#print axioms zeroCenterOnlyTrivial
#print axioms donorShape
#print axioms donorRootInjective
#print axioms pairPosition
#print axioms evenShift
#print axioms oddReflection
#print axioms reflectionSwapsBounds
end StarSlots
