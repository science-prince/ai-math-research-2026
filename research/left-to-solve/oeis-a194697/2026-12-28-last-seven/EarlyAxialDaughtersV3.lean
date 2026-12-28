import Lean

namespace Wider70EarlyAxialDaughters

def northCap (Q U V w : Nat) : Int := (Q:Int)+1-3*(U:Int)-(V:Int)-(w:Int)+3
def slantCap (Q U V w : Nat) : Int := (Q:Int)+1-3*(U:Int)-3*(V:Int)-2*(w:Int)-2
def northAge (n U V w : Nat) : Nat := n-(2*(U+V+w)-2)
def slantAge (n U V w : Nat) : Nat := n-2*(U+V+w+1)

theorem north_trichotomy {Q U V w n : Nat} {i : Int}
    (width : 2 ≤ w) (minTime : 2*Q ≤ n+8) (maxTime : n+7 ≤ 2*Q)
    (addr : (Q:Int)-3*(U:Int)-(V:Int)=2*(w:Int)*i)
    (uGrid : ∃ j : Nat, U=2*w*j)
    (orient : V+2*w≤U ∨ U=V ∨ U+2*w≤V) :
    northCap Q U V w≤4 ∨
    U+2*w≤V ∨
    (U=V ∧ northCap Q U V w≤2*(w:Int)+2) ∨
    (3*(w:Int)<northCap Q U V w ∧ 2*w≤northAge n U V w) ∨
    (northCap Q U V w=(w:Int)+4 ∧ V+2*w≤U ∧ 10*w-4≤northAge n U V w) ∨
    (Q=8*w ∧ U=2*w ∧ V=0 ∧ northCap Q U V w=(w:Int)+4 ∧
        (northAge n U V w=10*w-6 ∨ northAge n U V w=10*w-5)) := by
  by_cases low : i≤0
  · have le := Int.mul_nonpos_of_nonneg_of_nonpos
      (show 0≤2*(w:Int) by omega) low
    left
    unfold northCap
    omega
  by_cases eq : i=1
  · subst i
    have loc : Q=3*U+V+2*w := by omega
    have nc : northCap Q U V w=(w:Int)+4 := by unfold northCap;omega
    rcases orient with east | center | west
    · right;right;right;right
      obtain ⟨j,hj⟩ := uGrid
      by_cases small : j≤1
      · right
        have wide : U≤2*w := by
          rw [hj]
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*w) small
        refine ⟨by omega,by omega,by omega,nc,?_⟩
        unfold northAge
        omega
      · left
        have wide : 4*w≤U := by
          rw [hj,show 4*w=2*w*2 by omega]
          apply Nat.mul_le_mul_left
          omega
        refine ⟨nc,east,?_⟩
        unfold northAge
        omega
    · right;right;left
      exact ⟨center,by omega⟩
    · right;left
      exact west
  have ge := Int.mul_le_mul_of_nonneg_left (show (2:Int)≤i by omega)
    (show 0≤2*(w:Int) by omega)
  right;right;right;left
  unfold northCap northAge
  omega

theorem slant_trichotomy {Q U V w n : Nat} {i : Int}
    (width : 2 ≤ w) (minTime : 2*Q ≤ n+8) (maxTime : n+7 ≤ 2*Q)
    (addr : (Q:Int)-3*((U:Int)+(V:Int))=2*(w:Int)*i)
    (sGrid : ∃ j : Nat, U+V=2*w*j)
    (notThree : ∀ a : Nat, Q≠3*a) :
    slantCap Q U V w≤(w:Int)+3 ∨
    (4*(w:Int)≤slantCap Q U V w ∧ 2*w≤slantAge n U V w) ∨
    (slantCap Q U V w=2*(w:Int)-1 ∧ 6*w-7≤slantAge n U V w) ∨
    (Q=4*w ∧ U=0 ∧ V=0 ∧ slantCap Q U V w=2*(w:Int)-1 ∧
        (slantAge n U V w=6*w-10 ∨ slantAge n U V w=6*w-9)) := by
  by_cases low : i≤1
  · left
    have le := Int.mul_le_mul_of_nonneg_left low (show 0≤2*(w:Int) by omega)
    unfold slantCap
    omega
  by_cases eq : i=2
  · subst i
    have loc : Q=3*(U+V)+4*w := by omega
    have sc : slantCap Q U V w=2*(w:Int)-1 := by unfold slantCap;omega
    right;right
    obtain ⟨j,hj⟩ := sGrid
    by_cases zero : j=0
    · right
      simp only [zero,Nat.mul_zero] at hj
      refine ⟨by omega,by omega,by omega,sc,?_⟩
      unfold slantAge
      omega
    · left
      have wide : 2*w≤U+V := by
        rw [hj]
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left (2*w) (show 1≤j by omega)
      refine ⟨sc,?_⟩
      unfold slantAge
      omega
  have no : i≠3 := by
    intro three
    subst i
    exact notThree (U+V+2*w) (by omega)
  have ge := Int.mul_le_mul_of_nonneg_left (show (4:Int)≤i by omega)
    (show 0≤2*(w:Int) by omega)
  right;left
  unfold slantCap slantAge
  omega

theorem same_width_sleep {Q U V : Nat} (pos : 0<Q) (fits : U+V+Q+Q≤2*Q) :
    U=V ∧ northCap Q U V Q≤2*(Q:Int)+2 ∧ slantCap Q U V Q≤(Q:Int)+3 := by
  unfold northCap slantCap
  omega

theorem no_triple_dyad (k a : Nat) : (2:Nat)^k≠3*a := by
  induction k generalizing a with
  | zero => simp only [Nat.pow_zero]; omega
  | succ k ih =>
    rw [Nat.pow_succ]
    intro h
    have ha : a=2*(a/2) := by omega
    exact ih (a/2) (by omega)

theorem north_exception_age {w n : Nat} (width : 2≤w)
    (left : 16*w≤n+8) (right : n+7≤16*w) :
    northCap (8*w) (2*w) 0 w=(w:Int)+4 ∧ northAge n (2*w) 0 w<10*w-4 := by
  unfold northCap northAge
  omega

theorem slant_exception_age {w n : Nat} (width : 2≤w)
    (left : 8*w≤n+8) (right : n+7≤8*w) :
    slantCap (4*w) 0 0 w=2*(w:Int)-1 ∧ slantAge n 0 0 w<6*w-7 := by
  unfold slantCap slantAge
  omega

#print axioms north_trichotomy
#print axioms slant_trichotomy
#print axioms same_width_sleep
#print axioms no_triple_dyad
#print axioms north_exception_age
#print axioms slant_exception_age
end Wider70EarlyAxialDaughters
