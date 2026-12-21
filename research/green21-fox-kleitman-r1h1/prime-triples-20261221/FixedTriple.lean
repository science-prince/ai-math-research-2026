import Std

namespace Green21Fixed

private theorem pow_pos (v : Nat) : 0 < 3 ^ v :=
  Nat.pow_pos (by decide)

private theorem extra_pow_zero (v : Nat) (hv : 0 < v) (q : Nat) :
    (3 ^ v * q) % 3 = 0 := by
  cases v with
  | zero => omega
  | succ v =>
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ v) 3, Nat.mul_assoc]
    simp

private theorem split_exponents {u v : Nat} (h : u ≤ v) (q : Nat) :
    3 ^ v * q = 3 ^ u * (3 ^ (v - u) * q) := by
  have he : u + (v - u) = v := by omega
  conv => lhs; rw [← he, Nat.pow_add, Nat.mul_assoc]

private theorem val_unique {u v a b : Nat}
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (h : 3 ^ u * a = 3 ^ v * b) : u = v := by
  have step : ∀ {i j A B : Nat}, i < j → 3 ^ i * A = 3 ^ j * B → A % 3 = 0 := by
    intro i j A B hij h'
    rw [split_exponents (Nat.le_of_lt hij) B] at h'
    have hAB := Nat.eq_of_mul_eq_mul_left (pow_pos i) h'
    rw [hAB, extra_pow_zero (j - i) (by omega) B]
  by_cases huv : u < v
  · exact False.elim (ha (step huv h))
  by_cases hvu : v < u
  · exact False.elim (hb (step hvu h.symm))
  omega

private theorem val_add {u v a b : Nat}
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (hab : a % 3 = b % 3) :
    ∃ q : Nat, q % 3 ≠ 0 ∧ 3 ^ min u v * q = 3 ^ u * a + 3 ^ v * b := by
  by_cases huv : u < v
  · have hle := Nat.le_of_lt huv
    let c := 3 ^ (v - u) * b
    have hc : c % 3 = 0 := extra_pow_zero (v - u) (by omega) b
    refine ⟨a + c, ?_, ?_⟩
    · rw [Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod]
      exact ha
    · rw [Nat.min_eq_left hle, split_exponents hle b]
      exact Nat.mul_add _ _ _
  by_cases hvu : v < u
  · have hle := Nat.le_of_lt hvu
    let c := 3 ^ (u - v) * a
    have hc : c % 3 = 0 := extra_pow_zero (u - v) (by omega) a
    refine ⟨c + b, ?_, ?_⟩
    · rw [Nat.add_mod, hc, Nat.zero_add, Nat.mod_mod]
      exact hb
    · rw [Nat.min_eq_right hle, split_exponents hle a]
      exact Nat.mul_add _ _ _
  have hv : u = v := by omega
  subst v
  refine ⟨a + b, ?_, ?_⟩
  · rw [Nat.add_mod]
    have hlt := Nat.mod_lt a (by decide : 0 < 3)
    omega
  · rw [Nat.min_self, Nat.mul_add]

private theorem decomp (n : Nat) (hn : 0 < n) :
    ∃ v q : Nat, 3 ^ v * q = n ∧ q % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % 3 = 0
    · have hdiv : 3 * (n / 3) = n := by omega
      have hn' : 0 < n / 3 := by omega
      have hlt : n / 3 < n := by omega
      obtain ⟨v, q, hq, hq'⟩ := ih (n / 3) hlt hn'
      refine ⟨v + 1, q, ?_, hq'⟩
      rw [Nat.pow_succ, Nat.mul_comm (3^v) 3, Nat.mul_assoc, hq, hdiv]
    · exact ⟨0, n, by simp, h⟩

noncomputable def exponent3 (n : Nat) : Nat :=
  if h : 0 < n then Classical.choose (decomp n h) else 0

noncomputable def unit3 (n : Nat) : Nat :=
  if h : 0 < n then Classical.choose (Classical.choose_spec (decomp n h)) else 1

private theorem factor (n : Nat) (hn : 0 < n) :
    3 ^ exponent3 n * unit3 n = n ∧ unit3 n % 3 ≠ 0 := by
  simpa [exponent3, unit3, hn] using
    (Classical.choose_spec (Classical.choose_spec (decomp n hn)))

noncomputable def smallColor (n : Nat) : Nat :=
  2 * (exponent3 n % 2) + (unit3 n % 3 - 1)

theorem smallColor_lt {n : Nat} (hn : 0 < n) : smallColor n < 4 := by
  have h := (factor n hn).2
  have ha := Nat.mod_lt (exponent3 n) (by decide : 0 < 2)
  have hb := Nat.mod_lt (unit3 n) (by decide : 0 < 3)
  unfold smallColor
  omega

private theorem same_smallColor {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : smallColor m = smallColor n) :
    exponent3 m % 2 = exponent3 n % 2 ∧ unit3 m % 3 = unit3 n % 3 := by
  have ha := (factor m hm).2
  have hb := (factor n hn).2
  have ha' := Nat.mod_lt (unit3 m) (by decide : 0 < 3)
  have hb' := Nat.mod_lt (unit3 n) (by decide : 0 < 3)
  unfold smallColor at h
  omega

theorem small_avoids {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : smallColor x = smallColor y) (hxz : smallColor x = smallColor z) :
    x + y ≠ 3 * z := by
  intro h
  have ⟨hf₁, hg₁⟩ := factor x hx
  have ⟨hf₂, hg₂⟩ := factor y hy
  have ⟨hf₃, hg₃⟩ := factor z hz
  have ⟨hp₂, hu₂⟩ := same_smallColor hx hy hxy
  have ⟨hp₃, _⟩ := same_smallColor hx hz hxz
  obtain ⟨q, hq, hsum⟩ := val_add hg₁ hg₂ hu₂
  have hsum' : 3 ^ min (exponent3 x) (exponent3 y) * q =
      3 ^ (exponent3 z + 1) * unit3 z := by
    rw [hsum, hf₁, hf₂, h, Nat.pow_succ, Nat.mul_comm (3 ^ exponent3 z) 3, Nat.mul_assoc, hf₃]
  have he := val_unique hq hg₃ hsum'
  by_cases hh : exponent3 x ≤ exponent3 y
  · rw [Nat.min_eq_left hh] at he
    omega
  · rw [Nat.min_eq_right (by omega)] at he
    omega

noncomputable def bandColor (p n : Nat) : Nat :=
  if p < 3 * n then 4 else smallColor n

theorem bandColor_lt {p n : Nat} (hn : 0 < n) : bandColor p n < 5 := by
  have hh := smallColor_lt hn
  unfold bandColor
  split <;> omega

/-- The five-color positive-magnitude proof, with all wrap conditions explicit. -/
theorem positive_avoids {p x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hX : 2*x < p) (hY : 2*y < p) (hZ : 2*z < p)
    (hxy : bandColor p x = bandColor p y) (hxz : bandColor p x = bandColor p z) :
    ¬ (p : Int) ∣ (x : Int) + y - 3*z := by
  have hb₁ := smallColor_lt hx
  have hb₂ := smallColor_lt hy
  have hb₃ := smallColor_lt hz
  have splitBand : ∀ {m n : Nat}, 0 < m → 0 < n →
      bandColor p m = bandColor p n → (p < 3*m ↔ p < 3*n) := by
    intro m n hm hn hh
    have hbm := smallColor_lt hm
    have hbn := smallColor_lt hn
    unfold bandColor at hh
    split at hh <;> split at hh <;> omega
  have hbxy := splitBand hx hy hxy
  have hbxz := splitBand hx hz hxz
  have bounds : -(p : Int) < (x : Int) + y - 3*z ∧ (x : Int) + y - 3*z < p := by
    by_cases ht : p < 3*x
    · have hty := hbxy.mp ht
      have htz := hbxz.mp ht
      omega
    · have hty : ¬ p < 3*y := mt hbxy.mpr ht
      have htz : ¬ p < 3*z := mt hbxz.mpr ht
      omega
  have hn : (x : Int) + y - 3*z ≠ 0 := by
    by_cases ht : p < 3*x
    · have htz := hbxz.mp ht
      omega
    · have hty : ¬ p < 3*y := mt hbxy.mpr ht
      have htz : ¬ p < 3*z := mt hbxz.mpr ht
      simp only [bandColor, ht, hty, htz, ↓reduceIte] at hxy hxz
      have hs := small_avoids hx hy hz hxy hxz
      omega
  intro ⟨k, hk⟩
  have hp : (0 : Int) < p := by omega
  by_cases h₁ : 0 < k
  · have hprod := Int.mul_le_mul_of_nonneg_left (b := k) (a := 1) (by omega) (Int.le_of_lt hp)
    omega
  by_cases h₂ : k < 0
  · have hprod := Int.mul_le_mul_of_nonneg_left (b := -1) (a := k) (by omega) (Int.le_of_lt hp)
    omega
  have : k = 0 := by omega
  subst k
  simp at hk
  exact hn hk

noncomputable def signedColor (p : Nat) (x : Int) : Nat :=
  if 0 < x then bandColor p x.natAbs else 5 + bandColor p x.natAbs

theorem signedColor_lt {p : Nat} {x : Int} (hx : x ≠ 0) : signedColor p x < 10 := by
  have hh : bandColor p x.natAbs < 5 := bandColor_lt (Int.natAbs_pos.mpr hx)
  unfold signedColor
  split <;> omega

theorem signed_avoids {p : Nat} {x y z : Int}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hX : 2*x.natAbs < p) (hY : 2*y.natAbs < p) (hZ : 2*z.natAbs < p)
    (hxy : signedColor p x = signedColor p y) (hxz : signedColor p x = signedColor p z) :
    ¬ (p : Int) ∣ x + y - 3*z := by
  have hx0 := Int.natAbs_pos.mpr hx
  have hy0 := Int.natAbs_pos.mpr hy
  have hz0 := Int.natAbs_pos.mpr hz
  have pair : ∀ {m n : Int}, m ≠ 0 → n ≠ 0 → signedColor p m = signedColor p n →
      (0 < m ↔ 0 < n) ∧ bandColor p m.natAbs = bandColor p n.natAbs := by
    intro m n hm hn he
    have hm' : bandColor p m.natAbs < 5 := bandColor_lt (Int.natAbs_pos.mpr hm)
    have hn' : bandColor p n.natAbs < 5 := bandColor_lt (Int.natAbs_pos.mpr hn)
    unfold signedColor at he
    split at he <;> split at he <;> omega
  obtain ⟨hsxy, hcxy⟩ := pair hx hy hxy
  obtain ⟨hsxz, hcxz⟩ := pair hx hz hxz
  have hh := positive_avoids hx0 hy0 hz0 hX hY hZ hcxy hcxz
  by_cases hs : 0 < x
  · rwa [Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hs),
      Int.ofNat_natAbs_of_nonneg (Int.le_of_lt (hsxy.mp hs)),
      Int.ofNat_natAbs_of_nonneg (Int.le_of_lt (hsxz.mp hs))] at hh
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : x ≤ 0),
      Int.ofNat_natAbs_of_nonpos (by have := mt hsxy.mpr hs; omega : y ≤ 0),
      Int.ofNat_natAbs_of_nonpos (by have := mt hsxz.mpr hs; omega : z ≤ 0)] at hh
    have hlinear : -x + -y - 3 * -z = -(x + y - 3*z) := by omega
    rwa [hlinear, Int.dvd_neg] at hh

def centered (p n : Nat) : Int :=
  if 2*n < p then (n : Int) else (n : Int) - p

noncomputable def residueColor (p n : Nat) : Nat := signedColor p (centered p n)

private theorem centered_nonzero {p n : Nat} (hn : 0 < n) (hNp : n < p) :
    centered p n ≠ 0 := by
  unfold centered
  split <;> omega

private theorem centered_bound {p n : Nat} (ho : p % 2 = 1) (hn : 0 < n) (hNp : n < p) :
    2*(centered p n).natAbs < p := by
  unfold centered
  split
  · omega
  · rename_i h
    have ha := Int.ofNat_natAbs_of_nonpos (by omega : (n : Int) - p ≤ 0)
    omega

private theorem centered_shift (p n : Nat) : (p : Int) ∣ (n : Int) - centered p n := by
  unfold centered
  split
  · exact ⟨0, by simp⟩
  · exact ⟨1, by omega⟩

theorem residueColor_lt {p n : Nat} (hn : 0 < n) (hNp : n < p) : residueColor p n < 10 :=
  signedColor_lt (centered_nonzero hn hNp)

/-- Complete ten-color construction on the nonzero residue representatives of any odd modulus.
No primality is used for the upper bound. -/
theorem residue_avoids {p x y z : Nat} (ho : p % 2 = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hX : x < p) (hY : y < p) (hZ : z < p)
    (hxy : residueColor p x = residueColor p y) (hxz : residueColor p x = residueColor p z) :
    ¬ (p : Int) ∣ (x : Int) + y - 3*z := by
  have havoid := signed_avoids (centered_nonzero hx hX) (centered_nonzero hy hY)
    (centered_nonzero hz hZ) (centered_bound ho hx hX) (centered_bound ho hy hY)
    (centered_bound ho hz hZ) hxy hxz
  intro he
  have h₁ := centered_shift p x
  have h₂ := centered_shift p y
  have h₃ := Int.dvd_mul_of_dvd_right (b := 3) (centered_shift p z)
  have hh := Int.dvd_sub he (Int.dvd_sub (Int.dvd_add h₁ h₂) h₃)
  have hlinear : (x : Int) + y - 3*z -
      (((x : Int) - centered p x) + ((y : Int) - centered p y) -
        3 * ((z : Int) - centered p z)) =
      centered p x + centered p y - 3 * centered p z := by omega
  rw [hlinear] at hh
  exact havoid hh

theorem tenColoring (p : Nat) (ho : p % 2 = 1) :
    ∃ c : {x : Nat // 0 < x ∧ x < p} → Fin 10,
      ∀ (x y z : {x : Nat // 0 < x ∧ x < p}), c x = c y → c x = c z →
        ¬ (p : Int) ∣ (x.val : Int) + y.val - 3*z.val := by
  refine ⟨fun x => ⟨residueColor p x.val, residueColor_lt x.property.1 x.property.2⟩, ?_⟩
  intro x y z hxy hxz
  exact residue_avoids ho x.property.1 y.property.1 z.property.1
    x.property.2 y.property.2 z.property.2 (congrArg Fin.val hxy) (congrArg Fin.val hxz)

/-- For the modular equation with coefficients (1,1,-3), this is the nontrivial H1 height gate. -/
theorem positive_dilate_not_small {p m : Int} (hp : 16 < p) (hm : 0 < m) (hmp : m < p) :
    9 < m + m + ((-3)*m) % p := by
  by_cases h : 5 ≤ m
  · have he := Int.emod_nonneg ((-3)*m) (by omega : p ≠ 0)
    omega
  · have hpval : 0 ≤ p - 3*m := by omega
    have hupper : p - 3*m < p := by omega
    have hrem := Int.emod_eq_of_lt hpval hupper
    have hshift : ((-3)*m) % p = (p - 3*m) % p := by
      have hh : ((-3)*m) = (p - 3*m) - p := by omega
      rw [hh, Int.sub_emod, Int.emod_self]
      simp
    rw [hshift, hrem]
    omega

#print axioms tenColoring
#print axioms positive_dilate_not_small

end Green21Fixed
