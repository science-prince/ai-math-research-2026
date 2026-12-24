import Std

/-! Finite arithmetic for MO104399. The analytic and adelic limit arguments
are separate paper proofs; there is no official statement adapter here. -/

namespace EulerAdelic

def fac : Nat → Int
  | 0 => 1
  | k+1 => ((k : Int) + 1) * fac k

def fall (a : Int) : Nat → Int
  | 0 => 1
  | k+1 => a * fall (a-1) k

def choose : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | a+1, k+1 => choose a k + choose a (k+1)

theorem fac_pos (k : Nat) : 0 < fac k := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact Int.mul_pos (by omega) ih

theorem choose_off (a k : Nat) (h : a < k) : choose a k = 0 := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih k (by omega), ih (k+1) (by omega)]
      rfl

theorem choose_diag (k : Nat) : choose k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [choose, ih, choose_off k (k+1) (by omega)]

theorem fall_last (a : Int) (k : Nat) :
    fall a (k+1) = fall a k * (a - (k : Int)) := by
  induction k generalizing a with
  | zero => simp [fall]
  | succ k ih =>
    change a * fall (a-1) (k+1) = a * fall (a-1) k * (a - ((k+1 : Nat) : Int))
    rw [ih (a-1)]
    simp only [Int.natCast_succ]
    grind

theorem factorial_choose (a k : Nat) :
    fall (a : Int) k = fac k * choose a k := by
  induction a generalizing k with
  | zero =>
    cases k <;> simp [fall, fac, choose]
  | succ a ih =>
    cases k with
    | zero => simp [fall, fac, choose]
    | succ k =>
      have ha : ((a+1 : Nat) : Int) - 1 = (a : Int) := by omega
      have htop := fall_last (a : Int) k
      rw [ih (k+1), ih k, fac] at htop
      change ((a+1 : Nat) : Int) * fall (((a+1 : Nat) : Int)-1) k =
        ((k : Int)+1) * fac k * (choose a k + choose a (k+1))
      rw [ha, ih k, Int.natCast_succ]
      grind

theorem fall_difference (d x y : Int) (k : Nat) (h : d ∣ x-y) :
    d ∣ fall x k - fall y k := by
  induction k generalizing x y with
  | zero => simp [fall]
  | succ k ih =>
    have hshift : d ∣ (x-1) - (y-1) := by
      have : (x-1) - (y-1) = x-y := by omega
      rwa [this]
    have hd := ih (x-1) (y-1) hshift
    have he : fall x (k+1) - fall y (k+1) =
        (fall (x-1) k - fall (y-1) k) * x + (x-y) * fall (y-1) k := by
      simp only [fall]
      grind
    rw [he]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left hd) (Int.dvd_mul_of_dvd_left h)

def wt (a k : Nat) : Int := choose a k * fall (a : Int) k

theorem wt_as_square (a k : Nat) : wt a k = fac k * (choose a k)^2 := by
  simp only [wt, factorial_choose]
  grind

theorem wt_difference (d : Int) (a b k : Nat) (h : d ∣ (a : Int) - (b : Int)) :
    d ∣ wt a k - wt b k := by
  have he : wt a k - wt b k =
      (fall (a : Int) k - fall (b : Int) k) * (choose a k + choose b k) := by
    simp only [wt, factorial_choose]
    grind
  rw [he]
  exact Int.dvd_mul_of_dvd_left (fall_difference d a b k h)

def denominatorPrefix (a : Nat) : Nat → Int
  | 0 => 0
  | k+1 => denominatorPrefix a k + wt a k

theorem denominator_prefix_lipschitz (d : Int) (a b k : Nat) (h : d ∣ (a : Int) - b) :
    d ∣ denominatorPrefix a k - denominatorPrefix b k := by
  induction k with
  | zero => simp [denominatorPrefix]
  | succ k ih =>
    have he : denominatorPrefix a (k+1) - denominatorPrefix b (k+1) =
      (denominatorPrefix a k - denominatorPrefix b k) + (wt a k - wt b k) := by
      simp only [denominatorPrefix]
      omega
    rw [he]
    exact Int.dvd_add ih (wt_difference d a b k h)

theorem denominator_stable (a k : Nat) (h : a+1 ≤ k) :
    denominatorPrefix a k = denominatorPrefix a (a+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = a
    · subst k
      rfl
    · have hka : a < k := by omega
      have hk : wt a k = 0 := by simp [wt, choose_off a k hka]
      simp only [denominatorPrefix, hk, Int.add_zero]
      exact ih (by omega)

def denominator (a : Nat) : Int := denominatorPrefix a (a+1)

theorem denominator_lipschitz (d : Int) (a b : Nat) (h : d ∣ (a : Int) - b) :
    d ∣ denominator a - denominator b := by
  let k := max (a+1) (b+1)
  have ha : a+1 ≤ k := Nat.le_max_left _ _
  have hb : b+1 ≤ k := Nat.le_max_right _ _
  unfold denominator
  rw [← denominator_stable a k ha, ← denominator_stable b k hb]
  exact denominator_prefix_lipschitz d a b k h

def remainderPrefix (a : Nat) : Nat → Int
  | 0 => 0
  | k+1 => remainderPrefix a k + (-1 : Int)^k * wt (a+k) k

def signedFactorialPrefix : Nat → Int
  | 0 => 0
  | k+1 => signedFactorialPrefix k + (-1 : Int)^k * fac k

theorem remainder_at_zero (k : Nat) : remainderPrefix 0 k = signedFactorialPrefix k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [remainderPrefix, signedFactorialPrefix, ih, wt_as_square, choose_diag]

theorem remainder_lipschitz (d : Int) (a b k : Nat) (h : d ∣ (a : Int) - b) :
    d ∣ remainderPrefix a k - remainderPrefix b k := by
  induction k with
  | zero => simp [remainderPrefix]
  | succ k ih =>
    have hshift : d ∣ ((a+k : Nat) : Int) - ((b+k : Nat) : Int) := by
      have : ((a+k : Nat) : Int) - ((b+k : Nat) : Int) = (a : Int) - b := by omega
      rwa [this]
    have he : remainderPrefix a (k+1) - remainderPrefix b (k+1) =
      (remainderPrefix a k - remainderPrefix b k) +
        (wt (a+k) k - wt (b+k) k) * (-1 : Int)^k := by
      simp only [remainderPrefix]
      grind
    rw [he]
    exact Int.dvd_add ih (Int.dvd_mul_of_dvd_left (wt_difference d (a+k) (b+k) k hshift))

theorem remainder_to_euler (a k : Nat) :
    (a : Int) ∣ remainderPrefix a k - signedFactorialPrefix k := by
  rw [← remainder_at_zero]
  exact remainder_lipschitz a a 0 k (by simp)

theorem denominator_to_one (a : Nat) : (a : Int) ∣ denominator a - 1 := by
  have h := denominator_lipschitz a a 0 (by simp)
  change (a : Int) ∣ denominator a - 1 at h
  exact h


def wtFast (a k : Nat) : Int :=
  let f := fall (a : Int) k
  (f / fac k) * f

theorem wt_fast_eq (a k : Nat) : wtFast a k = wt a k := by
  change (fall (a : Int) k / fac k) * fall (a : Int) k = choose a k * fall (a : Int) k
  have h : fac k ≠ 0 := by have := fac_pos k; omega
  have hdiv : fall (a : Int) k / fac k = choose a k := by
    rw [factorial_choose, Int.mul_ediv_cancel_left _ h]
  rw [hdiv]

def denFrom (a : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, _ => 0
  | len+1, k, f, g =>
      (f / g) * f + denFrom a len (k+1) (f * (a-(k : Int))) (((k : Int)+1)*g)

theorem den_from_eq (a len k : Nat) :
    denFrom (a : Int) len k (fall (a : Int) k) (fac k) =
      denominatorPrefix a (k+len) - denominatorPrefix a k := by
  induction len generalizing k with
  | zero => simp [denFrom]
  | succ len ih =>
    have he : k+(len+1) = (k+1)+len := by omega
    rw [he]
    change wtFast a k + denFrom (a : Int) len (k+1)
      (fall (a : Int) k * ((a : Int)-(k : Int))) (((k : Int)+1)*fac k) =
      denominatorPrefix a (k+1+len) - denominatorPrefix a k
    rw [← fall_last (a : Int) k]
    change wtFast a k + denFrom (a : Int) len (k+1)
      (fall (a : Int) (k+1)) (fac (k+1)) =
      denominatorPrefix a (k+1+len) - denominatorPrefix a k
    rw [ih, wt_fast_eq]
    simp only [denominatorPrefix]
    omega

def denFast (a : Nat) : Int := denFrom (a : Int) (a+1) 0 1 1

theorem den_fast_eq (a : Nat) : denFast a = denominator a := by
  have h := den_from_eq a (a+1) 0
  simpa [denFast, denominator, fall, fac, denominatorPrefix] using h

theorem denominator_mod_period (m a : Nat) :
    denominator a % (m : Int) = denominator (a % m) % (m : Int) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.dvd_iff_emod_eq_zero.mp
  apply denominator_lipschitz
  refine ⟨((a / m : Nat) : Int), ?_⟩
  have h := congrArg (fun x : Nat => (x : Int)) (Nat.mod_add_div a m)
  simp only [Int.natCast_add, Int.natCast_mul] at h
  omega

def nonzeroTable (m : Nat) : Bool :=
  (List.range m).all (fun a => decide (denFast a % (m : Int) ≠ 0))

theorem nonzero_global (m : Nat) (hm : 0 < m) (h : nonzeroTable m = true) (a : Nat) :
    denominator a % (m : Int) ≠ 0 := by
  have ha : a % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt _ hm)
  have htable := List.all_eq_true.mp h (a % m) ha
  have hnon : denFast (a % m) % (m : Int) ≠ 0 := of_decide_eq_true htable
  rw [denominator_mod_period, ← den_fast_eq]
  exact hnon

theorem full_two_bounded (a : Nat) : denominator a % 4 ≠ 0 :=
  nonzero_global 4 (by decide) (by decide) a

theorem full_three_unit (a : Nat) : denominator a % 3 ≠ 0 :=
  nonzero_global 3 (by decide) (by decide) a

theorem full_five_unit (a : Nat) : denominator a % 5 ≠ 0 :=
  nonzero_global 5 (by decide) (by decide) a

theorem full_thirteen_unit (a : Nat) : denominator a % 13 ≠ 0 :=
  nonzero_global 13 (by decide) (by decide) a

theorem full_twentythree_unit (a : Nat) : denominator a % 23 ≠ 0 :=
  nonzero_global 23 (by decide) (by decide) a

theorem full_fortyone_unit (a : Nat) : denominator a % 41 ≠ 0 :=
  nonzero_global 41 (by decide) (by decide) a

theorem full_fortythree_unit (a : Nat) : denominator a % 43 ≠ 0 :=
  nonzero_global 43 (by decide) (by decide) a

def classTable (m : Nat) : List Nat :=
  (List.range m).filter (fun a => denFast a % (m : Int) == 0)

theorem seven_exception : classTable 7 = [2] := by decide

theorem eleven_exception : classTable 11 = [4, 7] := by decide

theorem seven_square_exception : classTable 49 = [16] := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem eleven_square_exception : classTable 121 = [7, 103] := by decide

theorem zero_iff_classTable (m : Nat) (hm : m > 0) (a : Nat) :
    denominator a % (m : Int) = 0 ↔ a % m ∈ classTable m := by
  have ha := List.mem_range.mpr (Nat.mod_lt a hm)
  rw [denominator_mod_period, ← den_fast_eq]
  simp [classTable, ha]

theorem seven_square_iff (a : Nat) :
    denominator a % 49 = 0 ↔ a % 49 = 16 := by
  change denominator a % ((49 : Nat) : Int) = 0 ↔ a % 49 = 16
  rw [zero_iff_classTable 49 (by decide), seven_square_exception]
  simp

theorem eleven_square_iff (a : Nat) :
    denominator a % 121 = 0 ↔ a % 121 = 7 ∨ a % 121 = 103 := by
  change denominator a % ((121 : Nat) : Int) = 0 ↔ a % 121 = 7 ∨ a % 121 = 103
  rw [zero_iff_classTable 121 (by decide), eleven_square_exception]
  simp

theorem unique_short_residue (d start x y : Int)
    (hx0 : start ≤ x) (hx1 : x < start+d)
    (hy0 : start ≤ y) (hy1 : y < start+d) (h : d ∣ x-y) : x = y := by
  have hh : (x-start) - (y-start) = x-y := by omega
  have hm : (x-start) % d = (y-start) % d := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [hh]
    exact Int.dvd_iff_emod_eq_zero.mp h
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ x-start) (by omega : x-start < d),
      Int.emod_eq_of_lt (by omega : 0 ≤ y-start) (by omega : y-start < d)] at hm
  omega

theorem fac_dvd (a b : Nat) (h : a ≤ b) : fac a ∣ fac b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Int.dvd_refl _
  | succ b ih =>
    by_cases he : a = b+1
    · subst a
      exact Int.dvd_refl _
    · change fac a ∣ ((b : Int)+1)*fac b
      exact Int.dvd_mul_of_dvd_right (ih (by omega))

theorem power_dvd_fac_at_multiple (p : Nat) (hp : 0 < p) (k : Nat) :
    (p : Int)^k ∣ fac (p*k) := by
  induction k with
  | zero => simp [fac]
  | succ k ih =>
    let n := p*(k+1)
    have hn : n = p*k+p := Nat.mul_succ p k
    have hk : p*k ≤ n-1 := by omega
    have hns : n = (n-1)+1 := by omega
    have hcast : ((n-1 : Nat) : Int)+1 = ((p : Int)*((k : Int)+1)) := by
      have ht : ((n-1 : Nat) : Int)+1 = (n : Int) := by omega
      rw [ht]
      simp only [n, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    obtain ⟨t, ht⟩ : (p : Int)^k ∣ fac (n-1) :=
      Int.dvd_trans ih (fac_dvd _ _ hk)
    change (p : Int)^(k+1) ∣ fac n
    refine ⟨((k : Int)+1)*t, ?_⟩
    calc
      fac n = (((n-1 : Nat) : Int)+1)*fac (n-1) := by
        have aux (j : Nat) (hj : n = j+1) : fac n = ((j : Int)+1)*fac j := by
          rw [hj]
          rfl
        exact aux (n-1) hns
      _ = (p : Int)^(k+1)*(((k : Int)+1)*t) := by
        rw [hcast, ht, Int.pow_succ]
        grind

theorem factorial_cut (p k n : Nat) (hp : 0 < p) (hn : p*k ≤ n) :
    (p : Int)^k ∣ fac n :=
  Int.dvd_trans (power_dvd_fac_at_multiple p hp k) (fac_dvd _ _ hn)

theorem euler_two_prefix (k : Nat) (hk : 4 ≤ k) :
    signedFactorialPrefix k % 8 = 4 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = 3
    · subst k
      decide
    · have h : (8 : Int) ∣ signedFactorialPrefix (k+1) - signedFactorialPrefix k := by
        have d : (8 : Int) ∣ fac k := Int.dvd_trans (by decide : (8 : Int) ∣ fac 4)
          (fac_dvd 4 k (by omega))
        have er : signedFactorialPrefix (k+1)-signedFactorialPrefix k = (-1 : Int)^k * fac k := by
          simp only [signedFactorialPrefix]
          omega
        rw [er]
        exact Int.dvd_mul_of_dvd_right d
      have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)
      rw [heq]
      exact ih (by omega)

end EulerAdelic

#print axioms EulerAdelic.fac_pos
#print axioms EulerAdelic.choose_off
#print axioms EulerAdelic.choose_diag
#print axioms EulerAdelic.fall_last
#print axioms EulerAdelic.factorial_choose
#print axioms EulerAdelic.fall_difference
#print axioms EulerAdelic.wt_as_square
#print axioms EulerAdelic.wt_difference
#print axioms EulerAdelic.denominator_prefix_lipschitz
#print axioms EulerAdelic.denominator_stable
#print axioms EulerAdelic.denominator_lipschitz
#print axioms EulerAdelic.remainder_at_zero
#print axioms EulerAdelic.remainder_lipschitz
#print axioms EulerAdelic.remainder_to_euler
#print axioms EulerAdelic.denominator_to_one
#print axioms EulerAdelic.wt_fast_eq
#print axioms EulerAdelic.den_from_eq
#print axioms EulerAdelic.den_fast_eq
#print axioms EulerAdelic.denominator_mod_period
#print axioms EulerAdelic.nonzero_global
#print axioms EulerAdelic.full_two_bounded
#print axioms EulerAdelic.full_three_unit
#print axioms EulerAdelic.full_five_unit
#print axioms EulerAdelic.full_thirteen_unit
#print axioms EulerAdelic.full_twentythree_unit
#print axioms EulerAdelic.full_fortyone_unit
#print axioms EulerAdelic.full_fortythree_unit
#print axioms EulerAdelic.seven_exception
#print axioms EulerAdelic.eleven_exception
#print axioms EulerAdelic.seven_square_exception
#print axioms EulerAdelic.eleven_square_exception
#print axioms EulerAdelic.zero_iff_classTable
#print axioms EulerAdelic.seven_square_iff
#print axioms EulerAdelic.eleven_square_iff
#print axioms EulerAdelic.unique_short_residue
#print axioms EulerAdelic.fac_dvd
#print axioms EulerAdelic.power_dvd_fac_at_multiple
#print axioms EulerAdelic.factorial_cut
#print axioms EulerAdelic.euler_two_prefix
