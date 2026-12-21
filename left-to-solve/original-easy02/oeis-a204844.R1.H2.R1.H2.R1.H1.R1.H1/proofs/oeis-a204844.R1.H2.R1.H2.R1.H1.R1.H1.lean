import OMAReductions.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1

section

open OMA.S_oeis_a204844 OMA.R_oeis_a204844_R1_H2_R1_H2_R1 OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1

private lemma prime_gt_five_mod_ten {q : ℕ} (hq : q.Prime) (hgt : 5 < q) :
    q % 10 = 1 ∨ q % 10 = 3 ∨ q % 10 = 7 ∨ q % 10 = 9 := by
  have h2 : ¬ 2 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    omega
  have h5 : ¬ 5 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h
    omega
  omega

private lemma ofDigits_pos_of_mem_pos : ∀ (t : List ℕ), (∃ x ∈ t, 0 < x) → 0 < Nat.ofDigits 10 t
  | [], ⟨_, hx, _⟩ => by simp at hx
  | a :: l, ⟨x, hx, hxpos⟩ => by
    simp only [Nat.ofDigits_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxl
    · omega
    · have := ofDigits_pos_of_mem_pos l ⟨x, hxl, hxpos⟩
      omega

private lemma getElem_cons_pos (a : ℕ) (t : List ℕ) {k : ℕ} (hk : k < (a :: t).length)
    (hpos : 0 < k) :
    (a :: t)[k]'hk = t[k - 1]'(by simp at hk; omega) := by
  cases k with
  | zero => omega
  | succ m => rfl

theorem OMA.solution : OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hc hlen d hd
  set L := Nat.digits 10 p with hL_def
  have hL_ne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hp_prime : p.Prime := by
    have h := hc 0 (by rw [← hL_def]; omega)
    rwa [List.rotate_zero, Nat.ofDigits_digits] at h
  have hp_ge10 : 10 ≤ p := by
    have h := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).mp
      (by rw [← hL_def]; omega : 1 < (Nat.digits 10 p).length)
    simpa using h
  have hL0_pos : 0 < L[0]'(by omega) := by
    have h0 : L[0]'(by omega) = p % 10 := by
      have h1 := Nat.ofDigits_digits 10 p
      rw [← hL_def] at h1
      obtain ⟨x, xs, hcons⟩ := List.exists_cons_of_ne_nil hL_ne
      have hx : L[0]'(by omega) = x := by simp [hcons]
      have hxlt : x < 10 := Nat.digits_lt_base (by decide) (by rw [← hL_def, hcons]; simp)
      rw [hcons, Nat.ofDigits_cons] at h1
      rw [hx]
      omega
    rw [h0]
    have h2 : ¬ 2 ∣ p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h
      omega
    omega
  have hLlast_pos : 0 < L[L.length - 1]'(by omega) := by
    have hnz : L.getLast hL_ne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega)
    rw [List.getLast_eq_getElem hL_ne] at hnz
    omega
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hrot_prime : (Nat.ofDigits 10 (L.rotate i)).Prime := hc i hi
  have hrot_len : (L.rotate i).length = L.length := List.length_rotate L i
  have hrot_ne : L.rotate i ≠ [] := by intro h; rw [h] at hrot_len; simp at hrot_len; omega
  rcases hcons : L.rotate i with _ | ⟨a, t⟩
  · exact (hrot_ne hcons).elim
  · have ha_eq : a = L[i] := by
      have h0 : (L.rotate i)[0]'(by omega) = L[i] := by
        simp [List.getElem_rotate, Nat.mod_eq_of_lt hi]
      simp [hcons] at h0
      exact h0
    have hd_lt : a < 10 := by
      rw [ha_eq]
      exact Nat.digits_lt_base (by decide) (List.getElem_mem hi)
    have hex_j : ∃ j : ℕ, ∃ hj : j < L.length, j ≠ i ∧ 0 < L[j] := by
      by_cases hi0 : i = 0
      · exact ⟨L.length - 1, by omega, by omega, hLlast_pos⟩
      · exact ⟨0, by omega, Ne.symm hi0, hL0_pos⟩
    rcases hex_j with ⟨j, hj, hji, hjpos⟩
    let k : ℕ := (j + L.length - i) % L.length
    have hk_lt : k < L.length := Nat.mod_lt _ (by omega)
    have hk_pos : 0 < k := by
      by_contra hk0
      have hmod0 : (j + L.length - i) % L.length = 0 := by omega
      have hjeq : j = i := by
        by_cases hle : i ≤ j
        · have : j + L.length - i = L.length + (j - i) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod0
          omega
        · have : j + L.length - i < L.length := by omega
          rw [Nat.mod_eq_of_lt this] at hmod0
          omega
      exact hji hjeq
    have hidx : (k + i) % L.length = j := by
      have h1 : (k + i) % L.length = ((j + L.length - i) + i) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : j + L.length - i + i = j + L.length := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hrot_k : (L.rotate i)[k]'(by omega) = L[j] := by
      simp [List.getElem_rotate, hidx]
    have ht_mem : L[j] ∈ t := by
      have hk_at : (a :: t)[k]'(by rw [← hcons]; omega) = L[j] := by
        simpa [hcons] using hrot_k
      have hk1 : k - 1 < t.length := by
        have := congrArg List.length hcons
        simp [hrot_len] at this
        omega
      have ht_eq : t[k - 1]'hk1 = L[j] := by
        rw [← getElem_cons_pos a t (by rw [← hcons]; omega) hk_pos, hk_at]
      rw [← ht_eq]
      exact List.getElem_mem hk1
    have ht_pos : 0 < Nat.ofDigits 10 t := ofDigits_pos_of_mem_pos t ⟨L[j], ht_mem, hjpos⟩
    have hgt5 : 5 < Nat.ofDigits 10 (a :: t) := by
      simp only [Nat.ofDigits_cons]
      omega
    rw [hcons] at hrot_prime
    have hmod := prime_gt_five_mod_ten hrot_prime hgt5
    have hmod_a : Nat.ofDigits 10 (a :: t) % 10 = a := by
      rw [Nat.ofDigits_cons]
      omega
    rw [hmod_a, ha_eq] at hmod
    exact hmod

end
