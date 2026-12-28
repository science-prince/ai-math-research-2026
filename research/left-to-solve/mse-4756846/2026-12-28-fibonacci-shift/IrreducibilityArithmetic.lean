import Std

namespace FibQuotientIrreducibilityArithmetic

def sand (D e : Nat) : List Nat → Bool
  | [] => true
  | r::rs => (decide (r^e<D) && decide (D<(r+1)^e)) && sand D (e+1) rs

theorem sand_sound {D e : Nat} {rs : List Nat} (h : sand D e rs = true) (x j : Nat)
    (hj : j < rs.length) : x^(e+j) ≠ D := by
  induction rs generalizing e j with
  | nil => simp at hj
  | cons r rs ih =>
    have hh : (decide (r^e<D) = true ∧ decide (D<(r+1)^e) = true) ∧ sand D (e+1) rs = true := by
      simpa only [sand,Bool.and_eq_true] using h
    have hr := hh.1
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      intro e0
      by_cases hxr : x≤r
      · have h1 := Nat.pow_le_pow_left hxr e
        have h2 := of_decide_eq_true hr.1
        omega
      · have h1 := Nat.pow_le_pow_left (show r+1≤x by omega) e
        have h2 := of_decide_eq_true hr.2
        omega
    | succ j =>
      rw [show e+(j+1)=(e+1)+j by omega]
      exact ih hh.2 j (by simpa using hj)

theorem not_power {D : Nat} {roots : List Nat} (h : sand D 2 roots = true)
    (hD : 1 < D) (hB : D < 2^(roots.length+2)) (x e : Nat) (he : 2≤e) : x^e ≠ D := by
  by_cases he0 : e < roots.length+2
  · rw [show e=2+(e-2) by omega]
    exact sand_sound h x (e-2) (by omega)
  · intro heq
    have hx : 2≤x := by
      by_cases hh : 2≤x
      · exact hh
      · have : x=0 ∨ x=1 := by omega
        rcases this with hx | hx
        · simp [hx,Nat.zero_pow (show 0<e by omega)] at heq
          omega
        · simp [hx] at heq
          omega
    have h1 : 2^(roots.length+2) ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2^e ≤ x^e := Nat.pow_le_pow_left hx e
    omega

def lin (a b : Nat) : Nat → Nat
  | 0 => a
  | k+1 => lin b (a+b) k

def F := lin 0 1
def L := lin 2 1
def numerator (p : Nat) : Nat := 5*F p*F (p-4)+2*L (p-4)


theorem denominator_53 :
    L 53 = 119218851371 ∧ (L 53).gcd (numerator 53) = 1 ∧ L 53 % 2 = 1 ∧ L 53 % 5 ≠ 0 := by
  decide

theorem no_power_53 (x e : Nat) (h : 2 ≤ e) : x^e ≠ L 53 := by
  rw [denominator_53.1]
  exact not_power (roots := [345280, 4921, 587, 164, 70, 38, 24, 17, 12, 10, 8, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) (by decide) (by decide) (by decide) x e h

#print axioms denominator_53
#print axioms no_power_53


theorem denominator_73 :
    L 73 = 1803423556807921 ∧ (L 73).gcd (numerator 73) = 1 ∧ L 73 % 2 = 1 ∧ L 73 % 5 ≠ 0 := by
  decide

theorem no_power_73 (x e : Nat) (h : 2 ≤ e) : x^e ≠ L 73 := by
  rw [denominator_73.1]
  exact not_power (roots := [42466734, 121721, 6516, 1125, 348, 151, 80, 49, 33, 24, 18, 14, 12, 10, 8, 7, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) (by decide) (by decide) (by decide) x e h

#print axioms denominator_73
#print axioms no_power_73


theorem denominator_107 :
    L 107 = 22997334743627409910279 ∧ (L 107).gcd (numerator 107) = 1 ∧ L 107 % 2 = 1 ∧ L 107 % 5 ≠ 0 := by
  decide

theorem no_power_107 (x e : Nat) (h : 2 ≤ e) : x^e ≠ L 107 := by
  rw [denominator_107.1]
  exact not_power (roots := [151648721536, 28437571, 389421, 29671, 5332, 1565, 624, 305, 172, 107, 73, 52, 39, 30, 24, 20, 17, 15, 13, 11, 10, 9, 8, 7, 7, 6, 6, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) (by decide) (by decide) (by decide) x e h

#print axioms denominator_107
#print axioms no_power_107


theorem denominator_113 :
    L 113 = 412670427844921037470771 ∧ (L 113).gcd (numerator 113) = 1 ∧ L 113 % 2 = 1 ∧ L 113 % 5 ≠ 0 := by
  decide

theorem no_power_113 (x e : Nat) (h : 2 ≤ e) : x^e ≠ L 113 := by
  rw [denominator_113.1]
  exact not_power (roots := [642394293129, 74450528, 801495, 52859, 8628, 2364, 895, 420, 229, 140, 92, 65, 48, 37, 29, 24, 20, 17, 15, 13, 11, 10, 9, 8, 8, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) (by decide) (by decide) (by decide) x e h

#print axioms denominator_113
#print axioms no_power_113

end FibQuotientIrreducibilityArithmetic
