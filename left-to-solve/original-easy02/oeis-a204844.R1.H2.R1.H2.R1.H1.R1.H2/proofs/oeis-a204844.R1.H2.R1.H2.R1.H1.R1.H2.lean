import OMAReductions.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1

section

open OMA.S_oeis_a204844 OMA.R_oeis_a204844_R1_H2_R1_H2_R1 OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1

private def M7 : ℕ := 8525002063078397485950757069600046704502919

private def ps7 : List ℕ :=
  [3, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 61, 67, 71, 79, 83, 89, 107, 167, 193, 239, 487, 1193]

private lemma M7_eq : M7 = ps7.prod := by decide

private lemma ps7_bounds : ∀ q ∈ ps7, 0 < q ∧ q < 1111111 := by decide

private lemma prime_dvd_list_prod {v : ℕ} (hv : v.Prime) :
    ∀ l : List ℕ, v ∣ l.prod → ∃ q ∈ l, v ∣ q := by
  intro l
  induction l with
  | nil =>
    intro h
    simp at h
    exact (hv.ne_one h).elim
  | cons a t ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hv.dvd_mul.mp h with ha | ht
    · exact ⟨a, by simp, ha⟩
    · rcases ih ht with ⟨q, hq, hd⟩
      exact ⟨q, by simp [hq], hd⟩

private lemma not_prime_of_gcd_M7 {v : ℕ} (hv : 1111111 ≤ v) (hg : Nat.gcd v M7 ≠ 1) :
    ¬ v.Prime := by
  intro hp
  have hdvd_v : Nat.gcd v M7 ∣ v := Nat.gcd_dvd_left v M7
  have hdvd_M : Nat.gcd v M7 ∣ M7 := Nat.gcd_dvd_right v M7
  rcases (Nat.dvd_prime hp).mp hdvd_v with h1 | heq
  · exact hg h1
  · rw [heq, M7_eq] at hdvd_M
    rcases prime_dvd_list_prod hp ps7 hdvd_M with ⟨q, hq, hvq⟩
    have hqb := ps7_bounds q hq
    have hle := Nat.le_of_dvd hqb.1 hvq
    omega

private def rho7 (v : ℕ) : ℕ := v / 10 + (v % 10) * 1000000

private def kills7 (v : ℕ) : Bool :=
  let v1 := rho7 v
  let v2 := rho7 v1
  let v3 := rho7 v2
  let v4 := rho7 v3
  let v5 := rho7 v4
  let v6 := rho7 v5
  Nat.gcd v M7 != 1 || Nat.gcd v1 M7 != 1 || Nat.gcd v2 M7 != 1 ||
  Nat.gcd v3 M7 != 1 || Nat.gcd v4 M7 != 1 || Nat.gcd v5 M7 != 1 ||
  Nat.gcd v6 M7 != 1

private def allKills7 : ℕ → ℕ → Bool
  | 0, acc => kills7 acc
  | k + 1, acc =>
    allKills7 k (acc * 10 + 1) && allKills7 k (acc * 10 + 3) &&
    allKills7 k (acc * 10 + 7) && allKills7 k (acc * 10 + 9)

private lemma allKills7_1 : allKills7 6 1 = true := by decide
private lemma allKills7_3 : allKills7 6 3 = true := by decide
private lemma allKills7_7 : allKills7 6 7 = true := by decide
private lemma allKills7_9 : allKills7 6 9 = true := by decide

private lemma allKills7_sound : ∀ (k acc : ℕ) (ds : List ℕ),
    ds.length = k → (∀ d ∈ ds, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) →
    allKills7 k acc = true →
    kills7 (ds.foldr (fun d x => x * 10 + d) acc) = true := by
  intro k
  induction k with
  | zero =>
    intro acc ds hlen _ hall
    cases ds with
    | nil => exact hall
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro acc ds hlen hdig hall
    have hne : ds ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨d, r, hrev⟩
    have hds : ds = r.reverse ++ [d] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hds] at hlen hdig ⊢
    simp only [List.length_append, List.length_reverse, List.length_singleton] at hlen
    have hrlen : r.reverse.length = k := by simp; omega
    have hfold : (r.reverse ++ [d]).foldr (fun a x => x * 10 + a) acc =
        r.reverse.foldr (fun a x => x * 10 + a) (acc * 10 + d) := by
      simp [List.foldr_append]
    rw [hfold]
    have hd : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := hdig d (by simp)
    have hrdig : ∀ x ∈ r.reverse, x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9 := fun x hx =>
      hdig x (by simp [hx])
    simp only [allKills7, Bool.and_eq_true] at hall
    rcases hd with rfl | rfl | rfl | rfl
    · exact ih (acc * 10 + 1) r.reverse hrlen hrdig hall.1.1.1
    · exact ih (acc * 10 + 3) r.reverse hrlen hrdig hall.1.1.2
    · exact ih (acc * 10 + 7) r.reverse hrlen hrdig hall.1.2
    · exact ih (acc * 10 + 9) r.reverse hrlen hrdig hall.2

private lemma ofDigits_eq_foldr (ds : List ℕ) :
    Nat.ofDigits 10 ds = ds.foldr (fun d x => x * 10 + d) 0 := by
  induction ds with
  | nil => rfl
  | cons a t ih =>
    simp only [Nat.ofDigits_cons, List.foldr_cons, ih]
    ring

private lemma ofDigits_rotate1_7 (a b c d e f g : ℕ) (ha : a < 10) :
    Nat.ofDigits 10 [b, c, d, e, f, g, a] = rho7 (Nat.ofDigits 10 [a, b, c, d, e, f, g]) := by
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, rho7]
  omega

private lemma ofDigits_ge_1111111 (a b c d e f g : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) :
    1111111 ≤ Nat.ofDigits 10 [a, b, c, d, e, f, g] := by
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
  omega

theorem OMA.solution : OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p hc hlen hdig
  set L := Nat.digits 10 p with hL_def
  rcases hL : L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ha : a = 1 ∨ a = 3 ∨ a = 7 ∨ a = 9 := hdig a (by rw [hL]; simp)
    have hb : b = 1 ∨ b = 3 ∨ b = 7 ∨ b = 9 := hdig b (by rw [hL]; simp)
    have hc' : c = 1 ∨ c = 3 ∨ c = 7 ∨ c = 9 := hdig c (by rw [hL]; simp)
    have hd : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := hdig d (by rw [hL]; simp)
    have he : e = 1 ∨ e = 3 ∨ e = 7 ∨ e = 9 := hdig e (by rw [hL]; simp)
    have hf : f = 1 ∨ f = 3 ∨ f = 7 ∨ f = 9 := hdig f (by rw [hL]; simp)
    have hg : g = 1 ∨ g = 3 ∨ g = 7 ∨ g = 9 := hdig g (by rw [hL]; simp)
    have hkill : kills7 (Nat.ofDigits 10 [a, b, c, d, e, f, g]) = true := by
      rw [ofDigits_eq_foldr]
      have hfold : [a, b, c, d, e, f, g].foldr (fun x acc => acc * 10 + x) 0 =
          [a, b, c, d, e, f].foldr (fun x acc => acc * 10 + x) g := by simp
      rw [hfold]
      have h6 : ∀ x ∈ ([a, b, c, d, e, f] : List ℕ), x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9 := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      rcases hg with rfl | rfl | rfl | rfl
      · exact allKills7_sound 6 1 [a, b, c, d, e, f] rfl h6 allKills7_1
      · exact allKills7_sound 6 3 [a, b, c, d, e, f] rfl h6 allKills7_3
      · exact allKills7_sound 6 7 [a, b, c, d, e, f] rfl h6 allKills7_7
      · exact allKills7_sound 6 9 [a, b, c, d, e, f] rfl h6 allKills7_9
    have hp0 : (Nat.ofDigits 10 [a, b, c, d, e, f, g]).Prime := by
      have h := hc 0 (by rw [← hL_def]; omega)
      rwa [← hL_def, hL] at h
    have hp1 : (Nat.ofDigits 10 [b, c, d, e, f, g, a]).Prime := by
      have h := hc 1 (by rw [← hL_def]; omega)
      rwa [← hL_def, hL] at h
    have hp2 : (Nat.ofDigits 10 [c, d, e, f, g, a, b]).Prime := by
      have h := hc 2 (by rw [← hL_def]; omega)
      rwa [← hL_def, hL] at h
    have hp3 : (Nat.ofDigits 10 [d, e, f, g, a, b, c]).Prime := by
      have h := hc 3 (by rw [← hL_def]; omega)
      rwa [← hL_def, hL] at h
    have hp4 : (Nat.ofDigits 10 [e, f, g, a, b, c, d]).Prime := by
      have h := hc 4 (by rw [← hL_def]; omega)
      rwa [← hL_def, hL] at h
    have hp5 : (Nat.ofDigits 10 [f, g, a, b, c, d, e]).Prime := by
      have h := hc 5 (by rw [← hL_def]; omega)
      rwa [← hL_def, hL] at h
    have hp6 : (Nat.ofDigits 10 [g, a, b, c, d, e, f]).Prime := by
      have h := hc 6 (by rw [← hL_def]; omega)
      rwa [← hL_def, hL] at h
    have hr1 := ofDigits_rotate1_7 a b c d e f g (by rcases ha with rfl | rfl | rfl | rfl <;> omega)
    have hr2 := ofDigits_rotate1_7 b c d e f g a (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
    have hr3 := ofDigits_rotate1_7 c d e f g a b (by rcases hc' with rfl | rfl | rfl | rfl <;> omega)
    have hr4 := ofDigits_rotate1_7 d e f g a b c (by rcases hd with rfl | rfl | rfl | rfl <;> omega)
    have hr5 := ofDigits_rotate1_7 e f g a b c d (by rcases he with rfl | rfl | rfl | rfl <;> omega)
    have hr6 := ofDigits_rotate1_7 f g a b c d e (by rcases hf with rfl | rfl | rfl | rfl <;> omega)
    have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl | rfl <;> omega
    have hb1 : 1 ≤ b := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have hc1 : 1 ≤ c := by rcases hc' with rfl | rfl | rfl | rfl <;> omega
    have hd1 : 1 ≤ d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
    have he1 : 1 ≤ e := by rcases he with rfl | rfl | rfl | rfl <;> omega
    have hf1 : 1 ≤ f := by rcases hf with rfl | rfl | rfl | rfl <;> omega
    have hg1 : 1 ≤ g := by rcases hg with rfl | rfl | rfl | rfl <;> omega
    simp only [kills7, Bool.or_eq_true, bne_iff_ne, ne_eq] at hkill
    rw [← hr1] at hkill
    rw [← hr2] at hkill
    rw [← hr3] at hkill
    rw [← hr4] at hkill
    rw [← hr5] at hkill
    rw [← hr6] at hkill
    rcases hkill with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
    · exact not_prime_of_gcd_M7 (ofDigits_ge_1111111 a b c d e f g ha1 hb1 hc1 hd1 he1 hf1 hg1) h0 hp0
    · exact not_prime_of_gcd_M7 (ofDigits_ge_1111111 b c d e f g a hb1 hc1 hd1 he1 hf1 hg1 ha1) h1 hp1
    · exact not_prime_of_gcd_M7 (ofDigits_ge_1111111 c d e f g a b hc1 hd1 he1 hf1 hg1 ha1 hb1) h2 hp2
    · exact not_prime_of_gcd_M7 (ofDigits_ge_1111111 d e f g a b c hd1 he1 hf1 hg1 ha1 hb1 hc1) h3 hp3
    · exact not_prime_of_gcd_M7 (ofDigits_ge_1111111 e f g a b c d he1 hf1 hg1 ha1 hb1 hc1 hd1) h4 hp4
    · exact not_prime_of_gcd_M7 (ofDigits_ge_1111111 f g a b c d e hf1 hg1 ha1 hb1 hc1 hd1 he1) h5 hp5
    · exact not_prime_of_gcd_M7 (ofDigits_ge_1111111 g a b c d e f hg1 ha1 hb1 hc1 hd1 he1 hf1) h6 hp6
  · simp [hL] at hlen

end
