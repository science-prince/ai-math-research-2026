import OMAReductions.R_mse_5038841_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @science-prince
-- Fixing 1 pads a finished walk by reflexivity, never by an illegal move.
-- The residue window chooses between the two legal options at odd multiples
-- of five. Its uniform 60-step budget is sharp (the start 711 needs 60).
open Relation OMA.S_mse_5038841

theorem OMA.solution : OMA.R_mse_5038841_R1.H1 := by
  let f (n : ℕ) :=
    if n = 1 then n
    else if n % 2 = 0 then n / 2
    else if n % 5 = 0 ∧ (n - 5) % 51 < 28 then n / 5
    else 3 * n + 1
  have h : ∀ i n, ReflTransGen Move n (f^[i] n) := by
    refine Nat.rec (fun _ ↦ .refl) fun _ ih n ↦ .trans ?_ (ih (f n))
    dsimp [f]
    split
    · exact .refl
    · exact .single (by grind [Move])
  have e : ∀ n < 1000, 0 < n → f^[60] n = 1 := by decide +kernel
  intro n p t
  exact e n t p ▸ h 60 n
