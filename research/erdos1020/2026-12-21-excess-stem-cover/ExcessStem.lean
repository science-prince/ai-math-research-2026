import Std
namespace ExcessStem
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem excess_identity (R L m t : Int) :
    (R-t)*(L-m+1+t)-(R-m+1)*L = (m-1-t)*(L-R+t) := by grind

theorem positive_gap (R L m t : Int) (hL : R+1 ≤ L) (t0 : 0 ≤ t)
    (t1 : t ≤ m-2) :
    (R-m+1)*L + (L-(R-m+1)-1) ≤ (R-t)*(L-m+1+t) := by
  have p : 0 ≤ (m-2-t)*(L-R+t-1) := Int.mul_nonneg (by omega) (by omega)
  have e : (m-1-t)*(L-R+t)-(L-R+m-2) = (m-2-t)*(L-R+t-1) := by grind
  have h := excess_identity R L m t
  omega

theorem square_gap (R m t : Int) (t0 : 1 ≤ t) (t1 : t ≤ m-2) :
    (R-m+1)*R+(m-2) ≤ (R-t)*(R-m+1+t) := by
  have p : 0 ≤ (t-1)*(m-2-t) := Int.mul_nonneg (by omega) (by omega)
  have e : (m-1-t)*t-(m-2) = (t-1)*(m-2-t) := by grind
  have h := excess_identity R R m t
  simp at h
  omega

theorem one_short_gap (R L m t : Int) (hr : L=R-1) (t0 : 2 ≤ t)
    (t1 : t ≤ m-2) :
    (R-m+1)*L+(m-3) ≤ (R-t)*(L-m+1+t) := by
  have p : 0 ≤ (t-2)*(m-2-t) := Int.mul_nonneg (by omega) (by omega)
  have e : (m-1-t)*(t-1)-(m-3) = (t-2)*(m-2-t) := by grind
  have h := excess_identity R L m t
  grind

theorem short_endpoints (R L m : Int) (h : L=R-1) :
    R*(L-m+1) = (R-m+1)*L-(m-1) ∧
    (R-1)*(L-m+2) = (R-m+1)*L ∧
    R*(L-m+2) = (R-m+1)*L+(R-m+1) := by grind

theorem hall_minimum (b q : Int) (h0 : 1 ≤ q) (h1 : q ≤ b) :
    b ≤ q*(b+1-q) := by
  have p : 0 ≤ (q-1)*(b-q) := Int.mul_nonneg (by omega) (by omega)
  have e : q*(b+1-q)-b = (q-1)*(b-q) := by grind
  omega

theorem hall_large_in_one_short (m R q : Int) (_hm : 4 ≤ m)
    (hr : m+2 ≤ R) (hq : 2 ≤ q) (hQ : q ≤ m-1) :
    2*m-4 < q*(R-1-q) := by
  have p : 0 ≤ (q-2)*(m-1-q) := Int.mul_nonneg (by omega) (by omega)
  have z : 0 ≤ q*(R-m-2) := Int.mul_nonneg (by omega) (by omega)
  have e : q*(R-1-q) - (2*m-2) =
      (q-2)*(m-1-q)+q*(R-m-2) := by grind
  omega

theorem limited_thin_cols (m R D : Int) (_hm : 4 ≤ m)
    (hr : m+2 ≤ R) (hd : D < 2*m-4) :
    D < 2*(R-2) ∧ D < 2*R := by omega

def c (n k : Nat) : Nat :=
  if n < k then 0 else
  (List.range k).foldl (fun z i => z*(n-i)) 1 /
  ((List.range k).foldl (fun z i => z*(i+1)) 1)
def excess (N L a : Nat) : Nat :=
  L*((List.range 4).map (fun j => c a (j+2)*c N (3-j))).sum
def stricterGap (R : Nat) (L : Nat) (N : Nat) (a : Nat) (m : Nat) : Prop :=
  excess N L a < c N 4*(m-3) ∧
  c N 3*((a-1)*c (R-1) 2) > c N 4*(m-1) + excess N L a ∧
  c N 4*a + c N 3*min ((a-1)*c R 2) (a*c (R-2) 2) > excess N L a

theorem cover45_gates :
    excess 179 44 5 * 939929 = c 179 4 * 9559496 ∧
    c 179 3*44 = c 179 4 ∧
    (4 : Nat)*c 44 2 = 86*44 ∧
    5*44+min (4*c 45 2) (5*c 43 2) = 95*44 ∧
    excess 179 44 5 < c 179 4*38 ∧
    c 179 3*(4*c 44 2) > c 179 4*40+excess 179 44 5 ∧
    c 179 4*5+c 179 3*min (4*c 45 2) (5*c 43 2) > excess 179 44 5 := by
  decide +kernel

theorem cover44_gates :
    excess 180 45 4 * 939929 = c 180 4 * 5799780 ∧
    excess 180 45 4 < c 180 4*40 := by decide +kernel

theorem official_benchmark :
    41 ≤ (41 : Nat) ∧ (41 : Nat) ≤ 300 ∧ 5*41 < (224 : Nat) ∧
    2*224 < (3*5-1)*(41-1) ∧ 44*4 ≤ (179 : Nat) ∧
    45*4 ≤ (180 : Nat) ∧ 179/4 = (44 : Nat) ∧ 180/4 = (45 : Nat) ∧
    c 204 5 = 2802350040 ∧ c 224 5-c 184 5 = 2829198008 ∧
    c 223 5-c 183 5 = 2774119998 := by decide +kernel

#print axioms excess_identity
#print axioms positive_gap
#print axioms square_gap
#print axioms one_short_gap
#print axioms short_endpoints
#print axioms hall_minimum
#print axioms hall_large_in_one_short
#print axioms limited_thin_cols
#print axioms cover45_gates
#print axioms cover44_gates
#print axioms official_benchmark
end ExcessStem
