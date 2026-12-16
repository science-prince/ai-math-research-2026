import OMAReductions.R_oeis_a262922_R2_H2_R2_H1_R1
import Mathlib

/-!
# Proof of `oeis-a262922.R2.H2.R2.H1.R1.H1`

We prove `OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H1`: in any affine tail of
`sequence R u` (`4 ≤ R`, `0 < u`, `R + 3 ≤ T`, `2 ^ R ≤ 24576 * T`) with a
unique reset class (immediately followed by a flat class) and at most two
dividing residue classes modulo `T`, we derive `False`.
-/

namespace OMA.P_oeis_a262922_R2_H2_R2_H1_R1_H1

open OMA.S_oeis_a262922

private theorem positive {R u : Nat} (hu : 0 < u) (n : Nat) : 0 < sequence R u n := by
  induction n with
  | zero => simpa [OMA.S_oeis_a262922.sequence] using hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

private theorem odd_before {a m : Nat} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem hit_even {R u n : Nat} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n + 2) = 1 ∧
       (sequence R u (n + 1)).gcd (n + 3) = 1 ∧
       (sequence R u (n + 2)).gcd (n + 4) = 1) := by
  rintro ⟨h0, h1, h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n + 1) = sequence R u n + (n + 2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n + 2) = sequence R u (n + 1) + (n + 3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_consec_div {R u m : Nat} :
    (sequence R u m).gcd (m + 2) ≠ 1 ∨
    (sequence R u (m + 1)).gcd (m + 3) ≠ 1 ∨
    (sequence R u (m + 2)).gcd (m + 4) ≠ 1 ∨
    (sequence R u (m + 3)).gcd (m + 5) ≠ 1 := by
  by_cases h0 : (sequence R u m).gcd (m + 2) = 1
  · by_cases h1 : (sequence R u (m + 1)).gcd (m + 3) = 1
    · by_cases h2 : (sequence R u (m + 2)).gcd (m + 4) = 1
      · by_cases h3 : (sequence R u (m + 3)).gcd (m + 5) = 1
        · exfalso
          by_cases he : 2 ∣ m
          · exact hit_even he ⟨h0, h1, h2⟩
          · exact hit_even (n := m + 1) (by omega) ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inl h1)
  · exact Or.inl h0

private theorem linear_progression {a : Nat → Nat} {T N x : Nat}
    (h : ∀ n, N ≤ n → a (n + 2 * T) + a n = 2 * a (n + T)) (hx : N ≤ x) (k : Nat) :
    (a (x + k * T) : Int) = a x + (k : Int) * ((a (x + T) : Int) - a x) ∧
    (a (x + (k + 1) * T) : Int) = a x + ((k + 1 : Nat) : Int) * ((a (x + T) : Int) - a x) := by
  induction k with
  | zero =>
    constructor
    · simp
    · simp
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h2 := h (x + k * T) (by omega)
    have e1 : x + k * T + T = x + (k + 1) * T := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have e2 : x + k * T + 2 * T = x + (k + 1 + 1) * T := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul]; omega
    rw [e1, e2] at h2
    have eqz : (a (x + (k + 1 + 1) * T) : Int) + a (x + k * T) =
        2 * (a (x + (k + 1) * T) : Int) := by omega
    have hk0 := ih.1
    have hk1 := ih.2
    have hmul : ((k + 1 + 1 : Nat) : Int) * ((a (x + T) : Int) - a x) =
        2 * (((k + 1 : Nat) : Int) * ((a (x + T) : Int) - a x)) -
          (k : Int) * ((a (x + T) : Int) - a x) := by
      have hc1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      have hc2 : ((k + 1 + 1 : Nat) : Int) = (k : Int) + 2 := by omega
      rw [hc1, hc2, Int.add_mul, Int.add_mul]
      omega
    omega

private theorem affine_lane {a : Nat → Nat} {T N x : Nat}
    (h : ∀ n, N ≤ n → a (n + 2 * T) + a n = 2 * a (n + T)) (hx : N ≤ x) :
    a x ≤ a (x + T) ∧ ∀ k, a (x + k * T) = a x + k * (a (x + T) - a x) := by
  have mono : a x ≤ a (x + T) := by
    by_cases hle : a x ≤ a (x + T)
    · exact hle
    · exfalso
      have hd : (a (x + T) : Int) - a x ≤ -1 := by omega
      have hz0 := (linear_progression h hx (a x + 1)).1
      have hmul : ((a x + 1 : Nat) : Int) * ((a (x + T) : Int) - a x) ≤
          ((a x + 1 : Nat) : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hd (by omega)
      omega
  refine ⟨mono, fun k => ?_⟩
  have hh := (linear_progression h hx k).1
  have hsub : ((a (x + T) - a x : Nat) : Int) = (a (x + T) : Int) - a x := by omega
  have hmul : (k : Int) * ((a (x + T) - a x : Nat) : Int) =
      ((k * (a (x + T) - a x) : Nat) : Int) := by
    rw [Int.natCast_mul]
  rw [← hsub, hmul] at hh
  omega

private theorem affine_dvd_implies_proportional {a b c d : Nat} (hb : 0 < b)
    (h : ∀ k : Nat, a + k * b ∣ c + k * d) : b * c = d * a := by
  let det : Int := (b : Int) * c - (d : Int) * a
  let k := det.natAbs + 1
  have hcast : ((a + k * b : Nat) : Int) ∣ ((c + k * d : Nat) : Int) :=
    Int.ofNat_dvd.mpr (h k)
  have hleft : ((a + k * b : Nat) : Int) ∣ det := by
    have h₁ : ((a + k * b : Nat) : Int) ∣ ((c + k * d : Nat) : Int) * (b : Int) :=
      Int.dvd_mul_of_dvd_left hcast
    have h₂ : ((a + k * b : Nat) : Int) ∣ ((a + k * b : Nat) : Int) * (d : Int) :=
      Int.dvd_mul_right _ _
    have hdet : ((c + k * d : Nat) : Int) * (b : Int) -
        ((a + k * b : Nat) : Int) * (d : Int) = det := by
      have hc1 : ((c + k * d : Nat) : Int) * (b : Int) = (c : Int) * b + (k : Int) * d * b := by
        rw [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_assoc]
      have ha1 : ((a + k * b : Nat) : Int) * (d : Int) = (a : Int) * d + (k : Int) * b * d := by
        rw [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_assoc]
      rw [hc1, ha1]
      have hkd : (k : Int) * d * b = (k : Int) * b * d := by
        rw [Int.mul_assoc, Int.mul_comm (d : Int) b, ← Int.mul_assoc]
      have hcb : (c : Int) * b = (b : Int) * c := Int.mul_comm _ _
      have had : (a : Int) * d = (d : Int) * a := Int.mul_comm _ _
      dsimp [det]
      omega
    rw [← hdet]
    exact Int.dvd_sub h₁ h₂
  have hnat : a + k * b ∣ det.natAbs := Int.ofNat_dvd_left.mp hleft
  by_cases hne : b * c = d * a
  · exact hne
  · exfalso
    have hd : det ≠ 0 := fun hz => hne (by
      have : (b : Int) * c = (d : Int) * a := Int.sub_eq_zero.mp hz
      exact Int.ofNat.inj this)
    have hlarge : det.natAbs < a + k * b := by
      have hmul := Nat.le_mul_of_pos_right k hb
      dsimp [k] at *
      omega
    exact (Nat.not_le_of_gt hlarge) (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat)

private theorem lane_add_all {R u T N x : Nat}
    (htail : ∀ n, N ≤ n → sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T))
    (hx : N ≤ x)
    (k1 k2 : Nat) (hk : k1 < k2)
    (hg1 : (sequence R u (x + k1 * T)).gcd (x + k1 * T + 2) = 1)
    (hg2 : (sequence R u (x + k2 * T)).gcd (x + k2 * T + 2) = 1) :
    (∀ k, (sequence R u (x + k * T)).gcd (x + k * T + 2) = 1) ∧
    (sequence R u (x + 1) = sequence R u x + (x + 2) + R) ∧
    (sequence R u (x + 1 + T) - sequence R u (x + 1) =
      (sequence R u (x + T) - sequence R u x) + T) := by
  obtain ⟨_, lx⟩ := affine_lane htail hx
  obtain ⟨_, lx1⟩ := affine_lane htail (show N ≤ x + 1 by omega)
  have step1 : sequence R u (x + k1 * T + 1) =
      sequence R u (x + k1 * T) + (x + k1 * T + 2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos hg1]
  have step2 : sequence R u (x + k2 * T + 1) =
      sequence R u (x + k2 * T) + (x + k2 * T + 2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos hg2]
  have e1 : x + k1 * T + 1 = x + 1 + k1 * T := by omega
  have e2 : x + k2 * T + 1 = x + 1 + k2 * T := by omega
  rw [e1, lx1 k1, lx k1] at step1
  rw [e2, lx1 k2, lx k2] at step2
  let b := sequence R u (x + T) - sequence R u x
  let d := sequence R u (x + 1 + T) - sequence R u (x + 1)
  change sequence R u (x + 1) + k1 * d = sequence R u x + k1 * b + (x + k1 * T + 2) + R at step1
  change sequence R u (x + 1) + k2 * d = sequence R u x + k2 * b + (x + k2 * T + 2) + R at step2
  have hd_eq : d = b + T := by
    have hdiff : ((k2 : Int) - k1) * ((d : Int) - b - T) = 0 := by
      have hmul1 : ((k2 : Int) - k1) * (d : Int) = (k2 * d : Nat) - (k1 * d : Nat) := by
        rw [Int.sub_mul, Int.natCast_mul, Int.natCast_mul]
      have hmul2 : ((k2 : Int) - k1) * (b : Int) = (k2 * b : Nat) - (k1 * b : Nat) := by
        rw [Int.sub_mul, Int.natCast_mul, Int.natCast_mul]
      have hmul3 : ((k2 : Int) - k1) * (T : Int) = (k2 * T : Nat) - (k1 * T : Nat) := by
        rw [Int.sub_mul, Int.natCast_mul, Int.natCast_mul]
      rw [Int.mul_sub, Int.mul_sub, hmul1, hmul2, hmul3]
      omega
    rcases Int.mul_eq_zero.mp hdiff with hz | hz <;> omega
  have hc_eq : sequence R u (x + 1) = sequence R u x + (x + 2) + R := by
    have hk1_eq : k1 * d = k1 * b + k1 * T := by rw [hd_eq, Nat.mul_add]
    omega
  have hall (k : Nat) : (sequence R u (x + k * T)).gcd (x + k * T + 2) = 1 := by
    by_cases he : (sequence R u (x + k * T)).gcd (x + k * T + 2) = 1
    · exact he
    · exfalso
      have hrec : sequence R u (x + k * T + 1) =
          sequence R u (x + k * T) / (sequence R u (x + k * T)).gcd (x + k * T + 2) := by
        rw [OMA.S_oeis_a262922.sequence, if_neg he]
      have ek : x + k * T + 1 = x + 1 + k * T := by omega
      rw [ek, lx1 k, lx k] at hrec
      change sequence R u (x + 1) + k * d = _ at hrec
      have hk_eq : k * d = k * b + k * T := by rw [hd_eq, Nat.mul_add]
      have hle : (sequence R u x + k * b) /
          (sequence R u x + k * b).gcd (x + k * T + 2) ≤
          sequence R u x + k * b := Nat.div_le_self _ _
      rw [hc_eq, hk_eq] at hrec
      change sequence R u x + (x + 2) + R + (k * b + k * T) =
        (sequence R u x + k * b) / (sequence R u x + k * b).gcd (x + k * T + 2) at hrec
      omega
  exact ⟨hall, hc_eq, hd_eq⟩

private theorem lane_div_const {R u T N x : Nat}
    (hu : 0 < u) (_hT : 0 < T)
    (htail : ∀ n, N ≤ n → sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T))
    (hx : N ≤ x)
    (hb_pos : 0 < sequence R u (x + T) - sequence R u x)
    (hnoreset : ¬ (sequence R u x < sequence R u (x + T) ∧
      T * sequence R u x = (sequence R u (x + T) - sequence R u x) * (x + 2)))
    (hdiv : ∀ k, (sequence R u (x + k * T)).gcd (x + k * T + 2) ≠ 1) :
    ∃ g : Nat, 2 ≤ g ∧ g ∣ T ∧
      sequence R u (x + 1) * g = sequence R u x ∧
      (sequence R u (x + 1 + T) - sequence R u (x + 1)) * g =
        sequence R u (x + T) - sequence R u x := by
  obtain ⟨hxmono, lx⟩ := affine_lane htail hx
  obtain ⟨_, lx1⟩ := affine_lane htail (show N ≤ x + 1 by omega)
  let a := sequence R u x
  let b := sequence R u (x + T) - sequence R u x
  let c := sequence R u (x + 1)
  let d := sequence R u (x + 1 + T) - sequence R u (x + 1)
  have hc : 0 < c := positive hu (x + 1)
  have hstep (k : Nat) : a + k * b = (c + k * d) * (a + k * b).gcd (x + k * T + 2) := by
    have hrec : sequence R u (x + k * T + 1) =
        sequence R u (x + k * T) / (sequence R u (x + k * T)).gcd (x + k * T + 2) := by
      rw [OMA.S_oeis_a262922.sequence, if_neg (hdiv k)]
    have ek : x + k * T + 1 = x + 1 + k * T := by omega
    rw [ek, lx1 k, lx k] at hrec
    change c + k * d = (a + k * b) / (a + k * b).gcd (x + k * T + 2) at hrec
    rw [hrec, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hd_pos : 0 < d := by
    by_cases hdp : 0 < d
    · exact hdp
    · exfalso
      have hd_eq : d = 0 := by omega
      have hdvd (k : Nat) : a + k * b ∣ c * (x + 2) + k * (c * T) := by
        have hk := hstep k
        rw [hd_eq, Nat.mul_zero, Nat.add_zero] at hk
        have hgd : (a + k * b).gcd (x + k * T + 2) ∣ x + k * T + 2 := Nat.gcd_dvd_right _ _
        obtain ⟨q, hq⟩ := hgd
        refine ⟨q, ?_⟩
        have h1 : x + k * T + 2 = x + 2 + k * T := by omega
        have hq' : c * (x + k * T + 2) = c * ((a + k * b).gcd (x + k * T + 2) * q) :=
          congrArg (c * ·) hq
        calc c * (x + 2) + k * (c * T)
            = c * (x + 2 + k * T) := by rw [Nat.mul_add c (x + 2) (k * T), Nat.mul_left_comm c k T]
          _ = c * (x + k * T + 2) := by rw [← h1]
          _ = c * ((a + k * b).gcd (x + k * T + 2) * q) := hq'
          _ = (c * (a + k * b).gcd (x + k * T + 2)) * q := by rw [← Nat.mul_assoc]
          _ = (a + k * b) * q := by rw [← hk]
      have hprop := affine_dvd_implies_proportional hb_pos hdvd
      have hprop2 : b * (x + 2) = T * a := by
        have hmul : c * (b * (x + 2)) = c * (T * a) := by
          calc c * (b * (x + 2)) = b * (c * (x + 2)) := by rw [Nat.mul_left_comm]
            _ = (c * T) * a := hprop
            _ = c * (T * a) := by rw [Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hc hmul
      exact hnoreset ⟨by change a < sequence R u (x + T); omega, hprop2.symm⟩
  have hda : d * a = b * c :=
    affine_dvd_implies_proportional hd_pos (fun k => ⟨(a + k * b).gcd (x + k * T + 2), hstep k⟩)
  let g := a.gcd (x + 2)
  have hg2 : 2 ≤ g := by
    have hne0 := hdiv 0
    simp only [Nat.zero_mul, Nat.add_zero] at hne0
    change g ≠ 1 at hne0
    have hpos : 0 < g := Nat.gcd_pos_of_pos_right a (show 0 < x + 2 by omega)
    omega
  have hcg : c * g = a := by
    have h0 := hstep 0
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    exact h0.symm
  have hdg : d * g = b := by
    have hmul : c * (d * g) = c * b := by
      calc c * (d * g) = d * (c * g) := by rw [Nat.mul_left_comm]
        _ = d * a := by rw [hcg]
        _ = b * c := hda
        _ = c * b := Nat.mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_left hc hmul
  have hg_all (k : Nat) : (a + k * b).gcd (x + k * T + 2) = g := by
    have hk := hstep k
    have h1 : a + k * b = (c + k * d) * g := by
      rw [Nat.add_mul, Nat.mul_assoc, hcg, hdg]
    have hk' : (c + k * d) * g = (c + k * d) * (a + k * b).gcd (x + k * T + 2) :=
      Eq.trans h1.symm hk
    have hpos : 0 < c + k * d := by omega
    exact (Nat.eq_of_mul_eq_mul_left hpos hk').symm
  have hgT : g ∣ T := by
    have h0 : g ∣ x + 2 := by
      have h0' := hg_all 0
      simp only [Nat.zero_mul, Nat.add_zero] at h0'
      rw [← h0']
      exact Nat.gcd_dvd_right _ _
    have h1 : g ∣ x + T + 2 := by
      have h1' := hg_all 1
      simp only [Nat.one_mul] at h1'
      rw [← h1']
      exact Nat.gcd_dvd_right _ _
    have hdvd : (g : Int) ∣ ((x + T + 2 : Nat) : Int) - ((x + 2 : Nat) : Int) :=
      Int.dvd_sub (Int.ofNat_dvd.mpr h1) (Int.ofNat_dvd.mpr h0)
    have heq : ((x + T + 2 : Nat) : Int) - ((x + 2 : Nat) : Int) = (T : Int) := by omega
    rw [heq] at hdvd
    exact Int.ofNat_dvd.mp hdvd
  exact ⟨g, hg2, hgT, hcg, hdg⟩

private theorem mod_add_ne {m j1 j2 T : Nat} (hj1 : j1 < T) (hj2 : j2 < T) (hne : j1 ≠ j2) :
    (m + j1) % T ≠ (m + j2) % T := by
  intro heq
  have h1 : (m + j1) % T = (m % T + j1) % T := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hj1]
  have h2 : (m + j2) % T = (m % T + j2) % T := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hj2]
  rw [h1, h2] at heq
  have hm := Nat.mod_lt m (by omega : 0 < T)
  have hsub : ∀ x : Nat, T ≤ x → x < 2 * T → x % T = x - T := fun x hx1 hx2 => by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt1 : m % T + j1 < T <;> by_cases hlt2 : m % T + j2 < T
  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq; omega
  · rw [Nat.mod_eq_of_lt hlt1, hsub (m % T + j2) (by omega) (by omega)] at heq; omega
  · rw [hsub (m % T + j1) (by omega) (by omega), Nat.mod_eq_of_lt hlt2] at heq; omega
  · rw [hsub (m % T + j1) (by omega) (by omega), hsub (m % T + j2) (by omega) (by omega)] at heq; omega

private theorem mod_ne_add {m j T : Nat} (hj1 : 1 ≤ j) (hjT : j < T) :
    m % T ≠ (m + j) % T := by
  intro heq
  have heq' : (m + 0) % T = (m + j) % T := by simpa using heq
  exact mod_add_ne (by omega) hjT (by omega) heq'

private theorem T7_arith_1 (C m R : Nat) (hR : 4 ≤ R) (hC : 0 < C)
    (h : C + 2 * m + 7 + 2 * R + 21 * m + 147 + 21 * R = 23 * (m + 7 + 2)) : False := by
  omega

private theorem T7_arith_2 (C m R : Nat) (hR : 4 ≤ R) (hC : 0 < C)
    (h : C + 3 * m + 12 + 3 * R + 14 * m + 105 + 14 * R = 17 * (m + 7 + 2)) : False := by
  omega

private theorem finish_T7 {R u N C m : Nat}
    (hR : 4 ≤ R) (hu : 0 < u) (hCpos : 0 < C) (hmN : N ≤ m)
    (htail : ∀ n, N ≤ n → sequence R u (n + 2 * 7) + sequence R u n = 2 * sequence R u (n + 7))
    (hsame : ∀ n m' : Nat, N ≤ n → N ≤ m' →
      sequence R u n < sequence R u (n + 7) ∧
        7 * sequence R u n = (sequence R u (n + 7) - sequence R u n) * (n + 2) →
      sequence R u m' < sequence R u (m' + 7) ∧
        7 * sequence R u m' = (sequence R u (m' + 7) - sequence R u m') * (m' + 2) →
      n % 7 = m' % 7)
    (hflat_m : sequence R u (m + 1) = C ∧ sequence R u (m + 1 + 7) = C)
    (hreset_m : sequence R u (m + 7) < sequence R u (m + 7 + 7) ∧
      7 * sequence R u (m + 7) =
        (sequence R u (m + 7 + 7) - sequence R u (m + 7)) * (m + 7 + 2))
    (r1 : Nat) (hr1 : r1 = 3 ∨ r1 = 4)
    (hadd_j : ∀ j, 1 ≤ j → j < 7 → j ≠ r1 →
      sequence R u (m + j + 1) = sequence R u (m + j) + (m + j + 2) + R ∧
      (sequence R u (m + j + 1 + 7) - sequence R u (m + j + 1)) =
        (sequence R u (m + j + 7) - sequence R u (m + j)) + 7)
    (hdiv_r1 : ∀ k, (sequence R u (m + r1 + k * 7)).gcd (m + r1 + k * 7 + 2) ≠ 1) :
    False := by
  have hnoreset_r1 : ¬ (sequence R u (m + r1) < sequence R u (m + r1 + 7) ∧
      7 * sequence R u (m + r1) =
        (sequence R u (m + r1 + 7) - sequence R u (m + r1)) * (m + r1 + 2)) := by
    intro hres
    have hmod := hsame (m + r1) (m + 7) (by omega) (by omega) hres hreset_m
    have : (m + 7) % 7 = m % 7 := by omega
    rw [this] at hmod
    rcases hr1 with rfl | rfl <;> exact mod_ne_add (by omega) (by omega) hmod.symm
  have hm1 : sequence R u (m + 1) ≤ sequence R u (m + 1 + 7) := by omega
  have hm2 : sequence R u (m + 2) ≤ sequence R u (m + 2 + 7) := (affine_lane htail (by omega)).1
  have hm3 : sequence R u (m + 3) ≤ sequence R u (m + 3 + 7) := (affine_lane htail (by omega)).1
  have hm4 : sequence R u (m + 4) ≤ sequence R u (m + 4 + 7) := (affine_lane htail (by omega)).1
  have hm5 : sequence R u (m + 5) ≤ sequence R u (m + 5 + 7) := (affine_lane htail (by omega)).1
  have hm6 : sequence R u (m + 6) ≤ sequence R u (m + 6 + 7) := (affine_lane htail (by omega)).1
  have hm7 : sequence R u (m + 7) ≤ sequence R u (m + 7 + 7) := (affine_lane htail (by omega)).1
  rcases hr1 with rfl | rfl
  · obtain ⟨hc1, hd1⟩ := hadd_j 1 (by omega) (by omega) (by omega)
    obtain ⟨hc2, hd2⟩ := hadd_j 2 (by omega) (by omega) (by omega)
    have hB1 : sequence R u (m + 1 + 7) - sequence R u (m + 1) = 0 := by
      rw [hflat_m.2, hflat_m.1, Nat.sub_self]
    have hA2 : sequence R u (m + 2) = C + m + 3 + R := by
      have e : m + 1 + 1 = m + 2 := by omega
      rw [e] at hc1; omega
    have hB2 : sequence R u (m + 2 + 7) - sequence R u (m + 2) = 7 := by
      have e : m + 1 + 1 = m + 2 := by omega
      have e' : m + 1 + 1 + 7 = m + 2 + 7 := by omega
      rw [e, e'] at hd1; omega
    have hA3 : sequence R u (m + 3) = C + 2 * m + 7 + 2 * R := by
      have e : m + 2 + 1 = m + 3 := by omega
      rw [e] at hc2; omega
    have hB3 : sequence R u (m + 3 + 7) - sequence R u (m + 3) = 14 := by
      have e : m + 2 + 1 = m + 3 := by omega
      have e' : m + 2 + 1 + 7 = m + 3 + 7 := by omega
      rw [e, e'] at hd2; omega
    obtain ⟨g, hg2, hg7, hcg, hdg⟩ :=
      lane_div_const hu (by omega) htail (by omega) (by omega) hnoreset_r1 hdiv_r1
    have hg_eq : g = 7 := by
      have hle := Nat.le_of_dvd (by decide) hg7
      rcases hg7 with ⟨q, hq⟩
      rcases (show g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hg_eq
    obtain ⟨hc4, hd4⟩ := hadd_j 4 (by omega) (by omega) (by omega)
    obtain ⟨hc5, hd5⟩ := hadd_j 5 (by omega) (by omega) (by omega)
    obtain ⟨hc6, hd6⟩ := hadd_j 6 (by omega) (by omega) (by omega)
    have hA4 : sequence R u (m + 4) * 7 = C + 2 * m + 7 + 2 * R := by
      have e : m + 3 + 1 = m + 4 := by omega
      rw [e] at hcg; rw [hA3] at hcg; exact hcg
    have hB4 : sequence R u (m + 4 + 7) - sequence R u (m + 4) = 2 := by
      have e : m + 3 + 1 = m + 4 := by omega
      have e' : m + 3 + 1 + 7 = m + 4 + 7 := by omega
      rw [e, e'] at hdg; rw [hB3] at hdg; omega
    have hA5 : sequence R u (m + 5) = sequence R u (m + 4) + m + 6 + R := by
      have e : m + 4 + 1 = m + 5 := by omega
      rw [e] at hc4; omega
    have hB5 : sequence R u (m + 5 + 7) - sequence R u (m + 5) = 9 := by
      have e : m + 4 + 1 = m + 5 := by omega
      have e' : m + 4 + 1 + 7 = m + 5 + 7 := by omega
      rw [e, e'] at hd4; omega
    have hA6 : sequence R u (m + 6) = sequence R u (m + 4) + 2 * m + 13 + 2 * R := by
      have e : m + 5 + 1 = m + 6 := by omega
      rw [e] at hc5; omega
    have hB6 : sequence R u (m + 6 + 7) - sequence R u (m + 6) = 16 := by
      have e : m + 5 + 1 = m + 6 := by omega
      have e' : m + 5 + 1 + 7 = m + 6 + 7 := by omega
      rw [e, e'] at hd5; omega
    have hA7 : sequence R u (m + 7) = sequence R u (m + 4) + 3 * m + 21 + 3 * R := by
      have e : m + 6 + 1 = m + 7 := by omega
      rw [e] at hc6; omega
    have hB7 : sequence R u (m + 7 + 7) - sequence R u (m + 7) = 23 := by
      have e : m + 6 + 1 = m + 7 := by omega
      have e' : m + 6 + 1 + 7 = m + 7 + 7 := by omega
      rw [e, e'] at hd6; omega
    have hres := hreset_m.2
    rw [hB7, hA7] at hres
    have hmul7 : 7 * (sequence R u (m + 4) + 3 * m + 21 + 3 * R) =
        sequence R u (m + 4) * 7 + 21 * m + 147 + 21 * R := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm 7 (sequence R u (m + 4)),
        ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hmul7, hA4] at hres
    have hres' : C + 2 * m + 7 + 2 * R + 21 * m + 147 + 21 * R = 23 * (m + 7 + 2) := hres
    exact T7_arith_1 C m R hR hCpos hres'
  · obtain ⟨hc1, hd1⟩ := hadd_j 1 (by omega) (by omega) (by omega)
    obtain ⟨hc2, hd2⟩ := hadd_j 2 (by omega) (by omega) (by omega)
    obtain ⟨hc3, hd3⟩ := hadd_j 3 (by omega) (by omega) (by omega)
    have hB1 : sequence R u (m + 1 + 7) - sequence R u (m + 1) = 0 := by
      rw [hflat_m.2, hflat_m.1, Nat.sub_self]
    have hA2 : sequence R u (m + 2) = C + m + 3 + R := by
      have e : m + 1 + 1 = m + 2 := by omega
      rw [e] at hc1; omega
    have hB2 : sequence R u (m + 2 + 7) - sequence R u (m + 2) = 7 := by
      have e : m + 1 + 1 = m + 2 := by omega
      have e' : m + 1 + 1 + 7 = m + 2 + 7 := by omega
      rw [e, e'] at hd1; omega
    have hA3 : sequence R u (m + 3) = C + 2 * m + 7 + 2 * R := by
      have e : m + 2 + 1 = m + 3 := by omega
      rw [e] at hc2; omega
    have hB3 : sequence R u (m + 3 + 7) - sequence R u (m + 3) = 14 := by
      have e : m + 2 + 1 = m + 3 := by omega
      have e' : m + 2 + 1 + 7 = m + 3 + 7 := by omega
      rw [e, e'] at hd2; omega
    have hA4 : sequence R u (m + 4) = C + 3 * m + 12 + 3 * R := by
      have e : m + 3 + 1 = m + 4 := by omega
      rw [e] at hc3; omega
    have hB4 : sequence R u (m + 4 + 7) - sequence R u (m + 4) = 21 := by
      have e : m + 3 + 1 = m + 4 := by omega
      have e' : m + 3 + 1 + 7 = m + 4 + 7 := by omega
      rw [e, e'] at hd3; omega
    obtain ⟨g, hg2, hg7, hcg, hdg⟩ :=
      lane_div_const hu (by omega) htail (by omega) (by omega) hnoreset_r1 hdiv_r1
    have hg_eq : g = 7 := by
      have hle := Nat.le_of_dvd (by decide) hg7
      rcases hg7 with ⟨q, hq⟩
      rcases (show g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hg_eq
    obtain ⟨hc5, hd5⟩ := hadd_j 5 (by omega) (by omega) (by omega)
    obtain ⟨hc6, hd6⟩ := hadd_j 6 (by omega) (by omega) (by omega)
    have hA5 : sequence R u (m + 5) * 7 = C + 3 * m + 12 + 3 * R := by
      have e : m + 4 + 1 = m + 5 := by omega
      rw [e] at hcg; rw [hA4] at hcg; exact hcg
    have hB5 : sequence R u (m + 5 + 7) - sequence R u (m + 5) = 3 := by
      have e : m + 4 + 1 = m + 5 := by omega
      have e' : m + 4 + 1 + 7 = m + 5 + 7 := by omega
      rw [e, e'] at hdg; rw [hB4] at hdg; omega
    have hA6 : sequence R u (m + 6) = sequence R u (m + 5) + m + 7 + R := by
      have e : m + 5 + 1 = m + 6 := by omega
      rw [e] at hc5; omega
    have hB6 : sequence R u (m + 6 + 7) - sequence R u (m + 6) = 10 := by
      have e : m + 5 + 1 = m + 6 := by omega
      have e' : m + 5 + 1 + 7 = m + 6 + 7 := by omega
      rw [e, e'] at hd5; omega
    have hA7 : sequence R u (m + 7) = sequence R u (m + 5) + 2 * m + 15 + 2 * R := by
      have e : m + 6 + 1 = m + 7 := by omega
      rw [e] at hc6; omega
    have hB7 : sequence R u (m + 7 + 7) - sequence R u (m + 7) = 17 := by
      have e : m + 6 + 1 = m + 7 := by omega
      have e' : m + 6 + 1 + 7 = m + 7 + 7 := by omega
      rw [e, e'] at hd6; omega
    have hres := hreset_m.2
    rw [hB7, hA7] at hres
    have hmul7 : 7 * (sequence R u (m + 5) + 2 * m + 15 + 2 * R) =
        sequence R u (m + 5) * 7 + 14 * m + 105 + 14 * R := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm 7 (sequence R u (m + 5)),
        ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hmul7, hA5] at hres
    have hres' : C + 3 * m + 12 + 3 * R + 14 * m + 105 + 14 * R = 17 * (m + 7 + 2) := hres
    exact T7_arith_2 C m R hR hCpos hres'

private theorem finish_T8 {R u N C m : Nat}
    (hR : 4 ≤ R) (hu : 0 < u) (hCpos : 0 < C) (hmN : N ≤ m)
    (htail : ∀ n, N ≤ n → sequence R u (n + 2 * 8) + sequence R u n = 2 * sequence R u (n + 8))
    (hsame : ∀ n m' : Nat, N ≤ n → N ≤ m' →
      sequence R u n < sequence R u (n + 8) ∧
        8 * sequence R u n = (sequence R u (n + 8) - sequence R u n) * (n + 2) →
      sequence R u m' < sequence R u (m' + 8) ∧
        8 * sequence R u m' = (sequence R u (m' + 8) - sequence R u m') * (m' + 2) →
      n % 8 = m' % 8)
    (hflat_m : sequence R u (m + 1) = C ∧ sequence R u (m + 1 + 8) = C)
    (hreset_m : sequence R u (m + 8) < sequence R u (m + 8 + 8) ∧
      8 * sequence R u (m + 8) =
        (sequence R u (m + 8 + 8) - sequence R u (m + 8)) * (m + 8 + 2))
    (hadd_j : ∀ j, 1 ≤ j → j < 8 → j ≠ 4 →
      sequence R u (m + j + 1) = sequence R u (m + j) + (m + j + 2) + R ∧
      (sequence R u (m + j + 1 + 8) - sequence R u (m + j + 1)) =
        (sequence R u (m + j + 8) - sequence R u (m + j)) + 8)
    (hdiv_4 : ∀ k, (sequence R u (m + 4 + k * 8)).gcd (m + 4 + k * 8 + 2) ≠ 1) :
    False := by
  have hnoreset_4 : ¬ (sequence R u (m + 4) < sequence R u (m + 4 + 8) ∧
      8 * sequence R u (m + 4) =
        (sequence R u (m + 4 + 8) - sequence R u (m + 4)) * (m + 4 + 2)) := by
    intro hres
    have hmod := hsame (m + 4) (m + 8) (by omega) (by omega) hres hreset_m
    have : (m + 8) % 8 = m % 8 := by omega
    rw [this] at hmod
    exact mod_ne_add (by omega) (by omega) hmod.symm
  obtain ⟨hc1, hd1⟩ := hadd_j 1 (by omega) (by omega) (by omega)
  obtain ⟨hc2, hd2⟩ := hadd_j 2 (by omega) (by omega) (by omega)
  obtain ⟨hc3, hd3⟩ := hadd_j 3 (by omega) (by omega) (by omega)
  have hB1 : sequence R u (m + 1 + 8) - sequence R u (m + 1) = 0 := by
    rw [hflat_m.2, hflat_m.1, Nat.sub_self]
  have hA2 : sequence R u (m + 2) = C + m + 3 + R := by
    have e : m + 1 + 1 = m + 2 := by omega
    rw [e] at hc1; omega
  have hB2 : sequence R u (m + 2 + 8) - sequence R u (m + 2) = 8 := by
    have e : m + 1 + 1 = m + 2 := by omega
    have e' : m + 1 + 1 + 8 = m + 2 + 8 := by omega
    rw [e, e'] at hd1; omega
  have hA3 : sequence R u (m + 3) = C + 2 * m + 7 + 2 * R := by
    have e : m + 2 + 1 = m + 3 := by omega
    rw [e] at hc2; omega
  have hB3 : sequence R u (m + 3 + 8) - sequence R u (m + 3) = 16 := by
    have e : m + 2 + 1 = m + 3 := by omega
    have e' : m + 2 + 1 + 8 = m + 3 + 8 := by omega
    rw [e, e'] at hd2; omega
  have hA4 : sequence R u (m + 4) = C + 3 * m + 12 + 3 * R := by
    have e : m + 3 + 1 = m + 4 := by omega
    rw [e] at hc3; omega
  have hB4 : sequence R u (m + 4 + 8) - sequence R u (m + 4) = 24 := by
    have e : m + 3 + 1 = m + 4 := by omega
    have e' : m + 3 + 1 + 8 = m + 4 + 8 := by omega
    rw [e, e'] at hd3; omega
  obtain ⟨g, hg2, hg8, hcg, hdg⟩ :=
    lane_div_const hu (by omega) htail (by omega) (by omega) hnoreset_4 hdiv_4
  obtain ⟨hc5, hd5⟩ := hadd_j 5 (by omega) (by omega) (by omega)
  obtain ⟨hc6, hd6⟩ := hadd_j 6 (by omega) (by omega) (by omega)
  obtain ⟨hc7, hd7⟩ := hadd_j 7 (by omega) (by omega) (by omega)
  have hcg' : sequence R u (m + 5) * g = C + 3 * m + 12 + 3 * R := by
    have e : m + 4 + 1 = m + 5 := by omega
    rw [e] at hcg; rw [hA4] at hcg; exact hcg
  have hdg' : (sequence R u (m + 5 + 8) - sequence R u (m + 5)) * g = 24 := by
    have e : m + 4 + 1 = m + 5 := by omega
    have e' : m + 4 + 1 + 8 = m + 5 + 8 := by omega
    rw [e, e'] at hdg; rw [hB4] at hdg; exact hdg
  have hA6 : sequence R u (m + 6) = sequence R u (m + 5) + m + 7 + R := by
    have e : m + 5 + 1 = m + 6 := by omega
    rw [e] at hc5; omega
  have hB6 : sequence R u (m + 6 + 8) - sequence R u (m + 6) =
      (sequence R u (m + 5 + 8) - sequence R u (m + 5)) + 8 := by
    have e : m + 5 + 1 = m + 6 := by omega
    have e' : m + 5 + 1 + 8 = m + 6 + 8 := by omega
    rw [e, e'] at hd5; exact hd5
  have hA7 : sequence R u (m + 7) = sequence R u (m + 5) + 2 * m + 15 + 2 * R := by
    have e : m + 6 + 1 = m + 7 := by omega
    rw [e] at hc6; omega
  have hB7 : sequence R u (m + 7 + 8) - sequence R u (m + 7) =
      (sequence R u (m + 5 + 8) - sequence R u (m + 5)) + 16 := by
    have e : m + 6 + 1 = m + 7 := by omega
    have e' : m + 6 + 1 + 8 = m + 7 + 8 := by omega
    rw [e, e'] at hd6; omega
  have hA8 : sequence R u (m + 8) = sequence R u (m + 5) + 3 * m + 24 + 3 * R := by
    have e : m + 7 + 1 = m + 8 := by omega
    rw [e] at hc7; omega
  have hB8 : sequence R u (m + 8 + 8) - sequence R u (m + 8) =
      (sequence R u (m + 5 + 8) - sequence R u (m + 5)) + 24 := by
    have e : m + 7 + 1 = m + 8 := by omega
    have e' : m + 7 + 1 + 8 = m + 8 + 8 := by omega
    rw [e, e'] at hd7; omega
  have hres := hreset_m.2
  rw [hB8, hA8] at hres
  have hmul : 8 * (sequence R u (m + 5) * g + (3 * m + 24 + 3 * R) * g) =
      ((sequence R u (m + 5 + 8) - sequence R u (m + 5)) * g + 24 * g) * (m + 10) := by
    calc 8 * (sequence R u (m + 5) * g + (3 * m + 24 + 3 * R) * g)
        = 8 * ((sequence R u (m + 5) + (3 * m + 24 + 3 * R)) * g) := by
          rw [Nat.add_mul (sequence R u (m + 5)) (3 * m + 24 + 3 * R) g]
      _ = (8 * (sequence R u (m + 5) + 3 * m + 24 + 3 * R)) * g := by
          rw [Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
      _ = (((sequence R u (m + 5 + 8) - sequence R u (m + 5)) + 24) * (m + 8 + 2)) * g := by
          rw [hres]
      _ = (((sequence R u (m + 5 + 8) - sequence R u (m + 5)) + 24) * g) * (m + 10) := by
          rw [Nat.mul_right_comm]
      _ = ((sequence R u (m + 5 + 8) - sequence R u (m + 5)) * g + 24 * g) * (m + 10) := by
          rw [Nat.add_mul]
  rw [hcg', hdg'] at hmul
  have h1 : (3 * m + 24 + 3 * R) * g = 3 * (m * g) + 24 * g + 3 * (R * g) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  have h2 : (24 + 24 * g) * (m + 10) = 24 * m + 240 + 24 * (g * m) + 240 * g := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 24 g m, Nat.mul_assoc 24 g 10]
    omega
  rw [h1, h2] at hmul
  have hmg : m * g = g * m := Nat.mul_comm _ _
  have hRg : 4 * g ≤ R * g := Nat.mul_le_mul_right g hR
  omega

private theorem H1_proof : OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H1 := by
  intro R u T N hR hu hT hspace hexp htail hflat hsame hcase htwo
  rcases hcase with ⟨n0, hn0N, hn0flat, hn0lt, hn0eq⟩
  let C := sequence R u n0
  have hCpos : 0 < C := positive hu n0
  obtain ⟨_, ln0⟩ := affine_lane htail (show N ≤ n0 by omega)
  have hflat_all (k : Nat) : sequence R u (n0 + k * T) = C := by
    rw [ln0 k, hn0flat, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  let m0 := n0 - 1 + (C + 1) * T
  have hm0N : N ≤ m0 := by omega
  have hm0_succ (k : Nat) : sequence R u (m0 + k * T + 1) = C := by
    have : m0 + k * T + 1 = n0 + (C + 1 + k) * T := by
      have hmul : (C + 1 + k) * T = (C + 1) * T + k * T := Nat.add_mul (C + 1) k T
      rw [hmul]; dsimp [m0]; omega
    rw [this, hflat_all]
  have hm0_div (k : Nat) : (sequence R u (m0 + k * T)).gcd (m0 + k * T + 2) ≠ 1 := by
    intro hg
    have hrec : sequence R u (m0 + k * T + 1) =
        sequence R u (m0 + k * T) + (m0 + k * T + 2) + R := by
      rw [OMA.S_oeis_a262922.sequence, if_pos hg]
    rw [hm0_succ k] at hrec
    dsimp [m0] at hrec
    have hmul : C + 1 ≤ (C + 1) * T := Nat.le_mul_of_pos_right (C + 1) hT
    omega
  have unique_div_in_block (k j1 j2 : Nat)
      (hj1 : 1 ≤ j1) (hj1T : j1 < T) (hj2 : 1 ≤ j2) (hj2T : j2 < T)
      (hd1 : (sequence R u (m0 + k * T + j1)).gcd (m0 + k * T + j1 + 2) ≠ 1)
      (hd2 : (sequence R u (m0 + k * T + j2)).gcd (m0 + k * T + j2 + 2) ≠ 1) :
      j1 = j2 := by
    by_cases he : j1 = j2
    · exact he
    · exfalso
      have h1 := htwo (m0 + k * T) (m0 + k * T + j1) (m0 + k * T + j2)
        (by omega) (by omega) (by omega)
        (mod_ne_add hj1 hj1T) (mod_ne_add hj2 hj2T)
        (mod_add_ne hj1T hj2T he)
      rcases h1 with h | h | h
      · exact hm0_div k h
      · exact hd1 h
      · exact hd2 h
  have hT_le : T ≤ 8 := by
    by_cases hle8 : T ≤ 8
    · exact hle8
    · exfalso
      have u1 (j1 j2 : Nat) (hj1 : 1 ≤ j1) (hj1T : j1 < T) (hj2 : 1 ≤ j2) (hj2T : j2 < T) (hne : j1 ≠ j2)
          (h1 : (sequence R u (m0 + j1)).gcd (m0 + j1 + 2) ≠ 1)
          (h2 : (sequence R u (m0 + j2)).gcd (m0 + j2 + 2) ≠ 1) : False :=
        hne (unique_div_in_block 0 j1 j2 hj1 hj1T hj2 hj2T (by simpa using h1) (by simpa using h2))
      rcases four_consec_div (R := R) (u := u) (m := m0 + 1) with h1 | h2 | h3 | h4
      · rcases four_consec_div (R := R) (u := u) (m := m0 + 5) with h5 | h6 | h7 | h8
        · exact u1 1 5 (by omega) (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h5)
        · exact u1 1 6 (by omega) (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h6)
        · exact u1 1 7 (by omega) (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h7)
        · exact u1 1 8 (by omega) (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h8)
      · rcases four_consec_div (R := R) (u := u) (m := m0 + 5) with h5 | h6 | h7 | h8
        · exact u1 2 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h5)
        · exact u1 2 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h6)
        · exact u1 2 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h7)
        · exact u1 2 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h8)
      · rcases four_consec_div (R := R) (u := u) (m := m0 + 5) with h5 | h6 | h7 | h8
        · exact u1 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h5)
        · exact u1 3 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h6)
        · exact u1 3 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h7)
        · exact u1 3 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h8)
      · rcases four_consec_div (R := R) (u := u) (m := m0 + 5) with h5 | h6 | h7 | h8
        · exact u1 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h4) (by simpa [Nat.add_assoc] using h5)
        · exact u1 4 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h4) (by simpa [Nat.add_assoc] using h6)
        · exact u1 4 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h4) (by simpa [Nat.add_assoc] using h7)
        · exact u1 4 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h4) (by simpa [Nat.add_assoc] using h8)
  have hT78 : T = 7 ∨ T = 8 := by omega
  rcases hT78 with hT7 | hT8
  · subst hT7
    have h34 (k : Nat) :
        (sequence R u (m0 + k * 7 + 3)).gcd (m0 + k * 7 + 3 + 2) ≠ 1 ∨
        (sequence R u (m0 + k * 7 + 4)).gcd (m0 + k * 7 + 4 + 2) ≠ 1 := by
      rcases four_consec_div (R := R) (u := u) (m := m0 + k * 7 + 1) with h1 | h2 | h3 | h4
      · rcases four_consec_div (R := R) (u := u) (m := m0 + k * 7 + 3) with h3' | h4' | h5' | h6'
        · exact Or.inl (by simpa [Nat.add_assoc] using h3')
        · exact Or.inr (by simpa [Nat.add_assoc] using h4')
        · exfalso; have := unique_div_in_block k 1 5 (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h5'); omega
        · exfalso; have := unique_div_in_block k 1 6 (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h6'); omega
      · rcases four_consec_div (R := R) (u := u) (m := m0 + k * 7 + 3) with h3' | h4' | h5' | h6'
        · exact Or.inl (by simpa [Nat.add_assoc] using h3')
        · exact Or.inr (by simpa [Nat.add_assoc] using h4')
        · exfalso; have := unique_div_in_block k 2 5 (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h5'); omega
        · exfalso; have := unique_div_in_block k 2 6 (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h6'); omega
      · exact Or.inl (by simpa [Nat.add_assoc] using h3)
      · exact Or.inr (by simpa [Nat.add_assoc] using h4)
    have hreset_m0 : sequence R u (m0 + 7) < sequence R u (m0 + 7 + 7) ∧
        7 * sequence R u (m0 + 7) =
          (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7)) * (m0 + 7 + 2) := by
      obtain ⟨_, l0⟩ := affine_lane htail (show N ≤ n0 - 1 by omega)
      have e1 : m0 + 7 = n0 - 1 + (C + 2) * 7 := by dsimp [m0]; omega
      have e2 : m0 + 7 + 7 = n0 - 1 + (C + 3) * 7 := by dsimp [m0]; omega
      rw [e2, e1, l0 (C + 2), l0 (C + 3)]
      have hdiff : (sequence R u (n0 - 1) + (C + 3) * (sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1))) -
          (sequence R u (n0 - 1) + (C + 2) * (sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1))) =
          sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1) := by
        have hC3 : C + 3 = (C + 2) + 1 := rfl
        rw [hC3, Nat.add_mul, Nat.one_mul]; omega
      rw [hdiff]
      refine ⟨by
        have hC3 : C + 3 = (C + 2) + 1 := rfl
        rw [hC3, Nat.add_mul (C + 2) 1, Nat.one_mul]; omega, ?_⟩
      calc 7 * (sequence R u (n0 - 1) + (C + 2) * (sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1)))
          = 7 * sequence R u (n0 - 1) + 7 * ((C + 2) * (sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1))) := by
            rw [Nat.mul_add]
        _ = (sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1)) * (n0 + 1) +
            (sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1)) * ((C + 2) * 7) := by
            rw [hn0eq, Nat.mul_comm 7 ((C + 2) * _), Nat.mul_comm (C + 2) _, Nat.mul_assoc _ (C + 2) 7]
        _ = (sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1)) * (n0 + 1 + (C + 2) * 7) := by
            rw [← Nat.mul_add]
        _ = (sequence R u (n0 - 1 + 7) - sequence R u (n0 - 1)) * (n0 - 1 + (C + 2) * 7 + 2) := by
            congr 1; omega
    by_cases hex3 : ∃ k1 k2 : Nat, k1 < k2 ∧
        (sequence R u (m0 + k1 * 7 + 3)).gcd (m0 + k1 * 7 + 3 + 2) = 1 ∧
        (sequence R u (m0 + k2 * 7 + 3)).gcd (m0 + k2 * 7 + 3 + 2) = 1
    · rcases hex3 with ⟨k1, k2, hk12, hg1, hg2⟩
      have hall3 := (lane_add_all htail (show N ≤ m0 + 3 by omega) k1 k2 hk12
        (by
          have e1' : m0 + 3 + k1 * 7 = m0 + k1 * 7 + 3 := by omega
          rw [e1']; exact hg1)
        (by
          have e1' : m0 + 3 + k2 * 7 = m0 + k2 * 7 + 3 := by omega
          rw [e1']; exact hg2)).1
      have hdiv4 (k : Nat) : (sequence R u (m0 + 4 + k * 7)).gcd (m0 + 4 + k * 7 + 2) ≠ 1 := by
        have h3k := hall3 k
        have e3 : m0 + 3 + k * 7 = m0 + k * 7 + 3 := by omega
        rw [e3] at h3k
        rcases h34 k with h | h
        · exact absurd h3k h
        · have e4 : m0 + 4 + k * 7 = m0 + k * 7 + 4 := by omega
          rw [e4]; exact h
      refine finish_T7 hR hu hCpos hm0N htail hsame ⟨hm0_succ 0, by simpa using hm0_succ 1⟩ hreset_m0 4 (Or.inr rfl)
        (fun j hj1 hj7 hj4 => ?_) hdiv4
      have hadd_all := lane_add_all htail (show N ≤ m0 + j by omega) 0 1 (by omega)
        (Classical.byContradiction fun hd => by
          have e0 : m0 + j + 0 * 7 = m0 + 0 * 7 + j := by omega
          have e4 : m0 + 4 + 0 * 7 = m0 + 0 * 7 + 4 := by omega
          rw [e0] at hd
          have hd4 := hdiv4 0; rw [e4] at hd4
          exact hj4 (unique_div_in_block 0 j 4 hj1 (by omega) (by omega) (by omega) hd hd4))
        (Classical.byContradiction fun hd => by
          have e1' : m0 + j + 1 * 7 = m0 + 1 * 7 + j := by omega
          have e4 : m0 + 4 + 1 * 7 = m0 + 1 * 7 + 4 := by omega
          rw [e1'] at hd
          have hd4 := hdiv4 1; rw [e4] at hd4
          exact hj4 (unique_div_in_block 1 j 4 hj1 (by omega) (by omega) (by omega) hd hd4))
      exact ⟨hadd_all.2.1, by simpa [Nat.add_assoc, Nat.add_right_comm] using hadd_all.2.2⟩
    · have hex_k0 : ∃ k0 : Nat, ∀ k ≥ k0,
          (sequence R u (m0 + k * 7 + 3)).gcd (m0 + k * 7 + 3 + 2) ≠ 1 := by
        by_cases h0 : ∃ k1, (sequence R u (m0 + k1 * 7 + 3)).gcd (m0 + k1 * 7 + 3 + 2) = 1
        · rcases h0 with ⟨k1, hk1⟩
          refine ⟨k1 + 1, fun k hk hd => hex3 ⟨k1, k, by omega, hk1, hd⟩⟩
        · refine ⟨0, fun k _ hd => h0 ⟨k, hd⟩⟩
      rcases hex_k0 with ⟨k0, hk0⟩
      let m := m0 + k0 * 7
      have hmN : N ≤ m := by omega
      have hflat_m : sequence R u (m + 1) = C ∧ sequence R u (m + 1 + 7) = C := by
        have e1 : m + 1 = m0 + k0 * 7 + 1 := by omega
        have e2 : m + 1 + 7 = m0 + (k0 + 1) * 7 + 1 := by dsimp [m]; rw [Nat.add_mul]; omega
        rw [e1, e2]; exact ⟨hm0_succ k0, hm0_succ (k0 + 1)⟩
      have hreset_m : sequence R u (m + 7) < sequence R u (m + 7 + 7) ∧
          7 * sequence R u (m + 7) =
            (sequence R u (m + 7 + 7) - sequence R u (m + 7)) * (m + 7 + 2) := by
        obtain ⟨_, l0⟩ := affine_lane htail (show N ≤ m0 + 7 by omega)
        have em1 : m + 7 = m0 + 7 + k0 * 7 := by dsimp [m]; omega
        have em2 : m + 7 + 7 = m0 + 7 + (k0 + 1) * 7 := by dsimp [m]; rw [Nat.add_mul]; omega
        rw [em2, em1, l0 k0, l0 (k0 + 1)]
        have hd_eq : (sequence R u (m0 + 7) + (k0 + 1) * (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7))) -
            (sequence R u (m0 + 7) + k0 * (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7))) =
            sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hd_eq]
        refine ⟨by rw [Nat.add_mul k0 1, Nat.one_mul]; omega, ?_⟩
        calc 7 * (sequence R u (m0 + 7) + k0 * (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7)))
            = 7 * sequence R u (m0 + 7) + 7 * (k0 * (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7))) := by
              rw [Nat.mul_add]
          _ = (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7)) * (m0 + 7 + 2) +
              (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7)) * (k0 * 7) := by
              rw [hreset_m0.2, Nat.mul_comm 7 (k0 * _), Nat.mul_comm k0 _, Nat.mul_assoc _ k0 7]
          _ = (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7)) * (m0 + 7 + 2 + k0 * 7) := by
              rw [← Nat.mul_add]
          _ = (sequence R u (m0 + 7 + 7) - sequence R u (m0 + 7)) * (m0 + 7 + k0 * 7 + 2) := by
              congr 1; omega
      have hdiv3 (k : Nat) : (sequence R u (m + 3 + k * 7)).gcd (m + 3 + k * 7 + 2) ≠ 1 := by
        have e3 : m + 3 + k * 7 = m0 + (k0 + k) * 7 + 3 := by dsimp [m]; rw [Nat.add_mul]; omega
        rw [e3]; exact hk0 (k0 + k) (by omega)
      refine finish_T7 hR hu hCpos hmN htail hsame hflat_m hreset_m 3 (Or.inl rfl) (fun j hj1 hj7 hj3 => ?_) hdiv3
      have hadd_all := lane_add_all htail (show N ≤ m + j by omega) 0 1 (by omega)
        (Classical.byContradiction fun hd => by
          have e0 : m + j + 0 * 7 = m0 + k0 * 7 + j := by dsimp [m]
          have e3 : m + 3 + 0 * 7 = m0 + k0 * 7 + 3 := by dsimp [m]
          rw [e0] at hd
          have hd3 := hdiv3 0; rw [e3] at hd3
          exact hj3 (unique_div_in_block k0 j 3 hj1 (by omega) (by omega) (by omega) hd hd3))
        (Classical.byContradiction fun hd => by
          have e1' : m + j + 1 * 7 = m0 + (k0 + 1) * 7 + j := by dsimp [m]; rw [Nat.add_mul]; omega
          have e3 : m + 3 + 1 * 7 = m0 + (k0 + 1) * 7 + 3 := by dsimp [m]; rw [Nat.add_mul]; omega
          rw [e1'] at hd
          have hd3 := hdiv3 1; rw [e3] at hd3
          exact hj3 (unique_div_in_block (k0 + 1) j 3 hj1 (by omega) (by omega) (by omega) hd hd3))
      exact ⟨hadd_all.2.1, by simpa [Nat.add_assoc, Nat.add_right_comm] using hadd_all.2.2⟩
  · subst hT8
    have hdiv4 (k : Nat) : (sequence R u (m0 + 4 + k * 8)).gcd (m0 + 4 + k * 8 + 2) ≠ 1 := by
      have e4 : m0 + 4 + k * 8 = m0 + k * 8 + 4 := by omega
      rw [e4]
      rcases four_consec_div (R := R) (u := u) (m := m0 + k * 8 + 1) with h1 | h2 | h3 | h4
      · rcases four_consec_div (R := R) (u := u) (m := m0 + k * 8 + 4) with h4' | h5' | h6' | h7'
        · exact by simpa [Nat.add_assoc] using h4'
        · exfalso; have := unique_div_in_block k 1 5 (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h5'); omega
        · exfalso; have := unique_div_in_block k 1 6 (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h6'); omega
        · exfalso; have := unique_div_in_block k 1 7 (by omega) (by omega) (by omega) (by omega) h1 (by simpa [Nat.add_assoc] using h7'); omega
      · rcases four_consec_div (R := R) (u := u) (m := m0 + k * 8 + 4) with h4' | h5' | h6' | h7'
        · exact by simpa [Nat.add_assoc] using h4'
        · exfalso; have := unique_div_in_block k 2 5 (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h5'); omega
        · exfalso; have := unique_div_in_block k 2 6 (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h6'); omega
        · exfalso; have := unique_div_in_block k 2 7 (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h7'); omega
      · rcases four_consec_div (R := R) (u := u) (m := m0 + k * 8 + 4) with h4' | h5' | h6' | h7'
        · exact by simpa [Nat.add_assoc] using h4'
        · exfalso; have := unique_div_in_block k 3 5 (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h5'); omega
        · exfalso; have := unique_div_in_block k 3 6 (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h6'); omega
        · exfalso; have := unique_div_in_block k 3 7 (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h7'); omega
      · exact by simpa [Nat.add_assoc] using h4
    have hreset_m0 : sequence R u (m0 + 8) < sequence R u (m0 + 8 + 8) ∧
        8 * sequence R u (m0 + 8) =
          (sequence R u (m0 + 8 + 8) - sequence R u (m0 + 8)) * (m0 + 8 + 2) := by
      obtain ⟨_, l0⟩ := affine_lane htail (show N ≤ n0 - 1 by omega)
      have e1 : m0 + 8 = n0 - 1 + (C + 2) * 8 := by dsimp [m0]; omega
      have e2 : m0 + 8 + 8 = n0 - 1 + (C + 3) * 8 := by dsimp [m0]; omega
      rw [e2, e1, l0 (C + 2), l0 (C + 3)]
      have hdiff : (sequence R u (n0 - 1) + (C + 3) * (sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1))) -
          (sequence R u (n0 - 1) + (C + 2) * (sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1))) =
          sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1) := by
        have hC3 : C + 3 = (C + 2) + 1 := rfl
        rw [hC3, Nat.add_mul, Nat.one_mul]; omega
      rw [hdiff]
      refine ⟨by
        have hC3 : C + 3 = (C + 2) + 1 := rfl
        rw [hC3, Nat.add_mul (C + 2) 1, Nat.one_mul]; omega, ?_⟩
      calc 8 * (sequence R u (n0 - 1) + (C + 2) * (sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1)))
          = 8 * sequence R u (n0 - 1) + 8 * ((C + 2) * (sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1))) := by
            rw [Nat.mul_add]
        _ = (sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1)) * (n0 + 1) +
            (sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1)) * ((C + 2) * 8) := by
            rw [hn0eq, Nat.mul_comm 8 ((C + 2) * _), Nat.mul_comm (C + 2) _, Nat.mul_assoc _ (C + 2) 8]
        _ = (sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1)) * (n0 + 1 + (C + 2) * 8) := by
            rw [← Nat.mul_add]
        _ = (sequence R u (n0 - 1 + 8) - sequence R u (n0 - 1)) * (n0 - 1 + (C + 2) * 8 + 2) := by
            congr 1; omega
    refine finish_T8 hR hu hCpos hm0N htail hsame ⟨hm0_succ 0, by simpa using hm0_succ 1⟩ hreset_m0
      (fun j hj1 hj8 hj4 => ?_) hdiv4
    have hadd_all := lane_add_all htail (show N ≤ m0 + j by omega) 0 1 (by omega)
      (Classical.byContradiction fun hd => by
        have e0 : m0 + j + 0 * 8 = m0 + 0 * 8 + j := by omega
        have e4 : m0 + 4 + 0 * 8 = m0 + 0 * 8 + 4 := by omega
        rw [e0] at hd
        have hd4 := hdiv4 0; rw [e4] at hd4
        exact hj4 (unique_div_in_block 0 j 4 hj1 (by omega) (by omega) (by omega) hd hd4))
      (Classical.byContradiction fun hd => by
        have e1' : m0 + j + 1 * 8 = m0 + 1 * 8 + j := by omega
        have e4 : m0 + 4 + 1 * 8 = m0 + 1 * 8 + 4 := by omega
        rw [e1'] at hd
        have hd4 := hdiv4 1; rw [e4] at hd4
        exact hj4 (unique_div_in_block 1 j 4 hj1 (by omega) (by omega) (by omega) hd hd4))
    exact ⟨hadd_all.2.1, by simpa [Nat.add_assoc, Nat.add_right_comm] using hadd_all.2.2⟩

end OMA.P_oeis_a262922_R2_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H1 :=
  OMA.P_oeis_a262922_R2_H2_R2_H1_R1_H1.H1_proof
