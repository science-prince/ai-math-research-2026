import OMAStatements.S_mo_121509

-- Problem: Open subset in the flat topology on Spec(R), MathOverflow 121509 by Georg S.
-- https://mathoverflow.net/questions/121509 (see Laurent Moret-Bailly on generalization)
-- Statement by @YevhenDiachenko0, lefttosolve2/open-math-agents#106017.
-- Credit: @StefanSpengler for the first disproof (#128532) and the example { (0) } in Spec ℤ.
-- Shorter proof by @science-prince, using the upper set topology and the localization range.
-- SPDX-License-Identifier: Apache-2.0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121509.main) := by
  intro H
  -- Every V(f) is upward closed for inclusion of primes, hence so is every flat open.
  have finer : Topology.upperSet (PrimeSpectrum ℤ) ≤ OMA.S_mo_121509.flatTopology ℤ := by
    apply le_generateFrom
    rintro _ ⟨f, rfl⟩ p q hpq hp
    exact fun _ hx => hpq (hp hx)
  -- The primes in the image of the localization at (0) are all below (0).
  have up : IsUpperSet ({⊥} : Set (PrimeSpectrum ℤ)) := by
    apply finer _
    apply H
    intro P hP
    change P = ⊥ at hP
    subst P
    refine ⟨Set.univ, isOpen_univ, trivial, ?_⟩
    rw [Set.image_univ, PrimeSpectrum.localization_comap_range _ (⊥ : Ideal ℤ).primeCompl]
    intro Q hQ
    exact le_bot_iff.mp (show Q ≤ ⊥ from disjoint_compl_left_iff.mp hQ)
  -- Upward closure would make (0) maximal.
  apply Int.not_isField
  apply Ring.isField_iff_maximal_bot.mpr
  apply (PrimeSpectrum.isMax_iff (x := (⊥ : PrimeSpectrum ℤ))).mp
  intro q hq
  exact (show q = ⊥ from up hq rfl).le
