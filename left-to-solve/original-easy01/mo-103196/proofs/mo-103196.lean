import OMAStatements.S_mo_103196

-- Problem: Find polynoms f,g such that for any polynom p(x): |fp|+|gp| >= |f|+|g| ? Where |*| is number of non-zero monoms.
-- Upstream: statements/mo-103196.lean (declaration OMA.S_mo_103196.main)

open scoped Polynomial

private lemma two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat Polynomial.C 2]
  change Polynomial.C (0 : ZMod 2) = 0
  exact map_zero Polynomial.C

private lemma support_sum_X_pow (s : Finset ℕ) :
    (∑ i ∈ s, (Polynomial.X ^ i : (ZMod 2)[X])).support = s := by
  ext k
  rw [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq]
  by_cases h : k ∈ s <;> simp [h]

private lemma weight_sum_X_pow (s : Finset ℕ) :
    OMA.S_mo_103196.weight (∑ i ∈ s, (Polynomial.X ^ i : (ZMod 2)[X])) = s.card := by
  unfold OMA.S_mo_103196.weight
  rw [support_sum_X_pow]

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congr_arg (fun q : (ZMod 2)[X] => q.coeff 0) h
    simp [Polynomial.coeff_add] at h0
  · have hf_eq :
        OMA.S_mo_103196.f N =
          ∑ i ∈ ({N, 3, 2, 1, 0} : Finset ℕ), (Polynomial.X ^ i : (ZMod 2)[X]) := by
      unfold OMA.S_mo_103196.f
      simp only [Finset.sum_insert (by simp; omega : N ∉ ({3, 2, 1, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({2, 1, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({1, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({0} : Finset ℕ)),
        Finset.sum_singleton]
      ring
    have hg_eq :
        OMA.S_mo_103196.g N =
          ∑ i ∈ ({N, 4, 3, 2, 1, 0} : Finset ℕ), (Polynomial.X ^ i : (ZMod 2)[X]) := by
      unfold OMA.S_mo_103196.g
      simp only [Finset.sum_insert (by simp; omega : N ∉ ({4, 3, 2, 1, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({3, 2, 1, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({2, 1, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({1, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({0} : Finset ℕ)),
        Finset.sum_singleton]
      ring
    have hfp_eq :
        OMA.S_mo_103196.f N * (Polynomial.X + 1) =
          ∑ i ∈ ({N + 1, N, 4, 0} : Finset ℕ), (Polynomial.X ^ i : (ZMod 2)[X]) := by
      unfold OMA.S_mo_103196.f
      simp only [Finset.sum_insert (by simp; omega : N + 1 ∉ ({N, 4, 0} : Finset ℕ)),
        Finset.sum_insert (by simp; omega : N ∉ ({4, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({0} : Finset ℕ)),
        Finset.sum_singleton]
      ring_nf
      simp [two_eq_zero]
    have hgp_eq :
        OMA.S_mo_103196.g N * (Polynomial.X + 1) =
          ∑ i ∈ ({N + 1, N, 5, 0} : Finset ℕ), (Polynomial.X ^ i : (ZMod 2)[X]) := by
      unfold OMA.S_mo_103196.g
      simp only [Finset.sum_insert (by simp; omega : N + 1 ∉ ({N, 5, 0} : Finset ℕ)),
        Finset.sum_insert (by simp; omega : N ∉ ({5, 0} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({0} : Finset ℕ)),
        Finset.sum_singleton]
      ring_nf
      simp [two_eq_zero]
    have hcard_f : ({N, 3, 2, 1, 0} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp; omega : N ∉ ({3, 2, 1, 0} : Finset ℕ))]
      decide
    have hcard_g : ({N, 4, 3, 2, 1, 0} : Finset ℕ).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp; omega : N ∉ ({4, 3, 2, 1, 0} : Finset ℕ))]
      decide
    have hcard_fp : ({N + 1, N, 4, 0} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega : N + 1 ∉ ({N, 4, 0} : Finset ℕ)),
        Finset.card_insert_of_notMem (by simp; omega : N ∉ ({4, 0} : Finset ℕ))]
      decide
    have hcard_gp : ({N + 1, N, 5, 0} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega : N + 1 ∉ ({N, 5, 0} : Finset ℕ)),
        Finset.card_insert_of_notMem (by simp; omega : N ∉ ({5, 0} : Finset ℕ))]
      decide
    rw [hfp_eq, hgp_eq, hf_eq, hg_eq,
      weight_sum_X_pow, weight_sum_X_pow, weight_sum_X_pow, weight_sum_X_pow,
      hcard_f, hcard_g, hcard_fp, hcard_gp]
    omega
