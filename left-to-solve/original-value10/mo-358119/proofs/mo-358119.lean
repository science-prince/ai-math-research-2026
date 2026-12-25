import OMAStatements.S_mo_358119
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Complete proof of `mo-358119`

Proves the exact admissible tuple counts for `mo-358119`: there are exactly 3 admissible subsets of `{0, ..., 6}`
containing `0` and `6` (namely `{0, 6}`, `{0, 2, 6}`, `{0, 4, 6}`), and exactly 4
admissible subsets of `{0, ..., 8}` containing `0` and `8` (namely `{0, 8}`, `{0, 2, 8}`,
`{0, 6, 8}`, `{0, 2, 6, 8}`).

The proof uses pigeonhole for primes `q ≥ 5` (when `S.card ≤ 4`, some residue class mod `q`
is uncovered) together with exact parity (`q = 2`) and modulo 3 (`q = 3`) characterization.
-/

open OMA.S_mo_358119

private lemma exists_avoid_of_card_lt {S : Finset ℕ} {q : ℕ} (hq : 0 < q) (hcard : S.card < q) :
    ∃ r : ℕ, ∀ h ∈ S, ¬ q ∣ r + h := by
  let A : Finset ℕ := S.image (fun h => (q - h % q) % q)
  have hAc : A.card < (Finset.range q).card := by
    calc A.card ≤ S.card := Finset.card_image_le
      _ < q := hcard
      _ = (Finset.range q).card := (Finset.card_range q).symm
  obtain ⟨r, hr, hrA⟩ := Finset.exists_mem_notMem_of_card_lt_card hAc
  have hrlt : r < q := Finset.mem_range.mp hr
  refine ⟨r, fun h hh hdvd => hrA ?_⟩
  refine Finset.mem_image.mpr ⟨h, hh, ?_⟩
  have hmod : (r + h) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hhm : h % q < q := Nat.mod_lt h hq
  rw [Nat.add_mod, Nat.mod_eq_of_lt hrlt] at hmod
  by_cases hh0 : h % q = 0
  · rw [hh0] at hmod ⊢
    simp only [Nat.sub_zero, Nat.mod_self]
    rw [Nat.add_zero, Nat.mod_eq_of_lt hrlt] at hmod
    exact hmod.symm
  · have hsum : r + h % q = q := by
      have hlt : r + h % q < q + q := by omega
      have : (r + h % q) % q = 0 := hmod
      have hge : q ≤ r + h % q := by
        by_contra hcon
        have hlt' : r + h % q < q := Nat.lt_of_not_ge hcon
        rw [Nat.mod_eq_of_lt hlt'] at this
        omega
      have : r + h % q - q < q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt this] at hmod
      omega
    rw [show q - h % q = r by omega, Nat.mod_eq_of_lt hrlt]

private lemma adm_iff_small {S : Finset ℕ} (hcard : S.card ≤ 4) :
    Adm S ↔ (∃ r : ℕ, ∀ h ∈ S, ¬ 2 ∣ r + h) ∧ (∃ r : ℕ, ∀ h ∈ S, ¬ 3 ∣ r + h) := by
  constructor
  · intro h
    exact ⟨h 2 Nat.prime_two, h 3 Nat.prime_three⟩
  · rintro ⟨h2, h3⟩ q hq
    by_cases hq2 : q = 2
    · exact hq2 ▸ h2
    by_cases hq3 : q = 3
    · exact hq3 ▸ h3
    have hq5 : 5 ≤ q := by
      have hge := hq.two_le
      have hne4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
      omega
    exact exists_avoid_of_card_lt (by omega) (by omega)

private lemma even_of_adm_zero {S : Finset ℕ} (h0 : 0 ∈ S) (hA : Adm S) :
    ∀ h ∈ S, h % 2 = 0 := by
  obtain ⟨r, hr⟩ := hA 2 Nat.prime_two
  have hr0 := hr 0 h0
  intro h hh
  have hrh := hr h hh
  omega

private lemma not_adm_of_mod_three_cover {S : Finset ℕ}
    (ha : ∃ a ∈ S, a % 3 = 0) (hb : ∃ b ∈ S, b % 3 = 1) (hc : ∃ c ∈ S, c % 3 = 2) :
    ¬ Adm S := by
  intro hA
  obtain ⟨r, hr⟩ := hA 3 Nat.prime_three
  have hcases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain ⟨a, haS, ha0⟩ := ha
    exact hr a haS (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  · obtain ⟨c, hcS, hc2⟩ := hc
    exact hr c hcS (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  · obtain ⟨b, hbS, hb1⟩ := hb
    exact hr b hbS (Nat.dvd_iff_mod_eq_zero.mpr (by omega))

private lemma adm_of_sub_even_avoid_mod3 {S : Finset ℕ} (hcard : S.card ≤ 4)
    (heven : ∀ h ∈ S, h % 2 = 0) (r3 : ℕ) (hr3 : ∀ h ∈ S, (r3 + h) % 3 ≠ 0) :
    Adm S := by
  rw [adm_iff_small hcard]
  refine ⟨⟨1, fun h hh => ?_⟩, ⟨r3, fun h hh => ?_⟩⟩
  · have := heven h hh
    exact fun hd => by have := Nat.dvd_iff_mod_eq_zero.mp hd; omega
  · exact fun hd => hr3 h hh (Nat.dvd_iff_mod_eq_zero.mp hd)

open Classical in
private lemma filter_eq_6 :
    ((Finset.range 7).powerset.filter (fun S => 0 ∈ S ∧ 6 ∈ S ∧ Adm S)) =
      ({({0, 6} : Finset ℕ), {0, 2, 6}, {0, 4, 6}} : Finset (Finset ℕ)) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, h0, h6, hA⟩
    have hev := even_of_adm_zero h0 hA
    have hsub_ev : S ⊆ ({0, 2, 4, 6} : Finset ℕ) := by
      intro x hx
      have hxlt : x < 7 := Finset.mem_range.mp (hsub hx)
      have hxev : x % 2 = 0 := hev x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hnot24 : ¬ (2 ∈ S ∧ 4 ∈ S) := by
      rintro ⟨h2, h4⟩
      exact not_adm_of_mod_three_cover ⟨0, h0, by decide⟩ ⟨4, h4, by decide⟩ ⟨2, h2, by decide⟩ hA
    by_cases h2 : 2 ∈ S
    · have h4 : 4 ∉ S := fun h4 => hnot24 ⟨h2, h4⟩
      right; left
      ext x
      constructor
      · intro hx
        have := hsub_ev hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact (h4 hx).elim
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    · by_cases h4 : 4 ∈ S
      · right; right
        ext x
        constructor
        · intro hx
          have := hsub_ev hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact (h2 hx).elim | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      · left
        ext x
        constructor
        · intro hx
          have := hsub_ev hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact (h2 hx).elim | exact (h4 hx).elim | exact Or.inr rfl
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, by decide, by decide, adm_of_sub_even_avoid_mod3 (by decide) (by decide) 1 (by decide)⟩
    · refine ⟨by decide, by decide, by decide, adm_of_sub_even_avoid_mod3 (by decide) (by decide) 2 (by decide)⟩
    · refine ⟨by decide, by decide, by decide, adm_of_sub_even_avoid_mod3 (by decide) (by decide) 1 (by decide)⟩

open Classical in
private lemma filter_eq_8 :
    ((Finset.range 9).powerset.filter (fun S => 0 ∈ S ∧ 8 ∈ S ∧ Adm S)) =
      ({({0, 8} : Finset ℕ), {0, 2, 8}, {0, 6, 8}, {0, 2, 6, 8}} : Finset (Finset ℕ)) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, h0, h8, hA⟩
    have hev := even_of_adm_zero h0 hA
    have h4 : 4 ∉ S := by
      intro h4
      exact not_adm_of_mod_three_cover ⟨0, h0, by decide⟩ ⟨4, h4, by decide⟩ ⟨8, h8, by decide⟩ hA
    have hsub_ev : S ⊆ ({0, 2, 6, 8} : Finset ℕ) := by
      intro x hx
      have hxlt : x < 9 := Finset.mem_range.mp (hsub hx)
      have hxev : x % 2 = 0 := hev x hx
      have hxne4 : x ≠ 4 := fun h => h4 (h ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    by_cases h2 : 2 ∈ S <;> by_cases h6 : 6 ∈ S
    · right; right; right
      ext x; constructor
      · intro hx; exact hsub_ev hx
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · right; left
      ext x; constructor
      · intro hx; have := hsub_ev hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl <;> tauto
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · right; right; left
      ext x; constructor
      · intro hx; have := hsub_ev hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl <;> tauto
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · left
      ext x; constructor
      · intro hx; have := hsub_ev hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl <;> tauto
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨by decide, by decide, by decide, adm_of_sub_even_avoid_mod3 (by decide) (by decide) 2 (by decide)⟩
    · refine ⟨by decide, by decide, by decide, adm_of_sub_even_avoid_mod3 (by decide) (by decide) 2 (by decide)⟩
    · refine ⟨by decide, by decide, by decide, adm_of_sub_even_avoid_mod3 (by decide) (by decide) 2 (by decide)⟩
    · refine ⟨by decide, by decide, by decide, adm_of_sub_even_avoid_mod3 (by decide) (by decide) 2 (by decide)⟩

theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  constructor
  · rw [filter_eq_6]; decide
  · rw [filter_eq_8]; decide
