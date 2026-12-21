import Std

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace WiderCoverThree

theorem outer_hall_strict (m u : Int) (hm : 7 ≤ m)
    (hu : 4 ≤ u) (hv : u ≤ m-1) : 3*m+2 < u*(m+3-u) := by
  have h : 0 ≤ (u-4)*(m-1-u) := Int.mul_nonneg (by omega) (by omega)
  have e : u*(m+3-u)-4*(m-1) = (u-4)*(m-1-u) := by grind
  omega

theorem inner_hall_strict (m u : Int) (hm : 7 ≤ m)
    (hu : 3 ≤ u) (hv : u ≤ m-2) : 2*m < u*(m+1-u) := by
  have h : 0 ≤ (u-3)*(m-2-u) := Int.mul_nonneg (by omega) (by omega)
  have e : u*(m+1-u)-3*(m-2) = (u-3)*(m-2-u) := by grind
  omega

theorem third_bonferroni_for_positive_count (u : Int) (hu : 1 ≤ u) :
    6 ≤ 6*u - 3*u*(u-1) + u*(u-1)*(u-2) := by
  rcases show u=1 ∨ u=2 ∨ 3≤u by omega with h | h | h
  · subst u; decide
  · subst u; decide
  · have hh := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ u-1 by omega)
        (show 0 ≤ u-2 by omega)) (show 0 ≤ u-3 by omega)
    have e : 6*u - 3*u*(u-1) + u*(u-1)*(u-2) - 6 =
        (u-1)*(u-2)*(u-3) := by grind
    omega

def nc (n k : Nat) : Nat :=
  if n < k then 0 else
    (List.range k).foldl (fun acc i => acc*(n-i)) 1 /
      (List.range k).foldl (fun acc i => acc*(i+1)) 1

def th : Rat := (nc 181 3 : Rat)/(nc 181 4 : Rat)
def ph : Rat := (nc 181 2 : Rat)/(nc 181 4 : Rat)
def be : Rat := (nc 41 2 : Rat)*(nc 181 4 : Rat)/(nc 177 4 : Rat)
def ga : Rat := 4*th*be
def ka : Rat := (nc 41 3 : Rat)*(nc 181 4 : Rat)^2/
  ((nc 177 4 : Rat)*(nc 173 4 : Rat))
def a : Rat := (123 + 123*th + 41*ph - 83)/41
def b : Rat := 40/41
def A : Rat := 736*th
def V : Rat := 84*th
def G : Rat := ((nc 43 3 : Rat)-41)*ph

def upper : Rat := 408249/1000000
def lower3 : Rat := 68041/1000000
def lower2 : Rat := 83333/500000

theorem official_benchmark_and_star_choice :
    41 ≤ (41 : Nat) ∧ (41 : Nat) ≤ 300 ∧ 5*41 < (224 : Nat) ∧
    2*224 < (3*5-1)*(41-1) ∧ 4*41 ≤ (181 : Nat) ∧
    nc 204 5 = 2802350040 ∧
    nc 223 5 - nc 183 5 = 2774119998 ∧
    nc 224 5 - nc 184 5 = 2829198008 ∧
    nc 204 5 < nc 224 5 - nc 184 5 := by
  decide +kernel

theorem benchmark_exact_base_inequalities :
    0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < V ∧ 0 < G ∧
    123*th+41*ph < 3 ∧ 39*th+41*ph < 2 ∧
    (1 : Rat)/36 ≤ upper^4 ∧ lower3^4 ≤ (1 : Rat)/(36^3) ∧
    lower2^2 ≤ (1 : Rat)/36 ∧
    0 < A-a*ga/36 ∧ a < A*lower3 ∧
    a+b < (A+V)*lower3+G*lower2 := by
  decide +kernel

def p1 : List (Nat × Rat) :=
  [(0,A), (1,-a*41), (4,-a*ga), (5,a*be), (9,-a*ka)]
def p2 : List (Nat × Rat) :=
  [(0,G), (1,V), (2,-b*41), (5,-b*ga), (6,b*be), (10,-b*ka)]
def p3 : List (Nat × Rat) :=
  [(0,1), (4,-41-ga*b/V), (6,ga*G/V), (8,be), (12,-ka)]

/-- Bernstein coefficient on [0,upper], before inserting the binomial
factor in the Bernstein basis. -/
def coefficient (pol : List (Nat × Rat)) (d k : Nat) : Rat :=
  (pol.map fun (i,q) => if i ≤ k then
     q*upper^i*(nc k i : Rat)/(nc d i : Rat) else 0).sum

def coefficientsPositive (pol : List (Nat × Rat)) (d : Nat) : Bool :=
  (List.range (d+1)).all fun k => decide (0 < coefficient pol d k)

theorem medium_coefficients_positive : coefficientsPositive p1 9 = true := by
  decide +kernel

theorem severe_lower_coefficients_positive : coefficientsPositive p2 10 = true := by
  decide +kernel

theorem severe_upper_coefficients_positive : coefficientsPositive p3 12 = true := by
  decide +kernel

#print axioms outer_hall_strict
#print axioms inner_hall_strict
#print axioms third_bonferroni_for_positive_count
#print axioms official_benchmark_and_star_choice
#print axioms benchmark_exact_base_inequalities
#print axioms medium_coefficients_positive
#print axioms severe_lower_coefficients_positive
#print axioms severe_upper_coefficients_positive

end WiderCoverThree
