import OMAStatements.S_mse_4848183

-- Problem: Minimum number of edges for a tree that joins the $27$ nodes of a $3 \times 3 \times 3$ regular grid
-- Upstream: statements/mse-4848183.lean (declaration OMA.S_mse_4848183.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mse_4848183

private lemma cover_pt (i : Fin 12) (t : ℚ) (x y z : Fin 3)
    (a₁ a₂ a₃ b₁ b₂ b₃ xq yq zq : ℚ)
    (he : ends i = ((a₁, a₂, a₃), (b₁, b₂, b₃)))
    (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hx : (x.val : ℚ) = xq) (hy : (y.val : ℚ) = yq) (hz : (z.val : ℚ) = zq)
    (px : a₁ + t * (b₁ - a₁) = xq)
    (py : a₂ + t * (b₂ - a₂) = yq)
    (pz : a₃ + t * (b₃ - a₃) = zq) :
    ∃ i' : Fin 12, ∃ t' : ℚ, 0 ≤ t' ∧ t' ≤ 1 ∧
      pointOn i' t' = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) :=
  ⟨i, t, h0, h1, by
    rw [pointOn, he, hx, hy, hz]
    exact Prod.ext px (Prod.ext py pz)⟩

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  match x, y, z with
  | 0, 0, 0 => exact cover_pt 0 0 0 0 0 0 0 0 0 4 0 0 0 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 0, 1 => exact cover_pt 2 0 0 0 1 0 0 1 0 2 1 0 0 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 0, 2 => exact cover_pt 10 (1 / 2) 0 0 2 0 2 2 0 (-2) 2 0 0 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 1, 0 => exact cover_pt 0 (1 / 4) 0 1 0 0 0 0 0 4 0 0 1 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 1, 1 => exact cover_pt 2 (1 / 2) 0 1 1 0 0 1 0 2 1 0 1 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 1, 2 => exact cover_pt 10 (1 / 4) 0 1 2 0 2 2 0 (-2) 2 0 1 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 2, 0 => exact cover_pt 0 (1 / 2) 0 2 0 0 0 0 0 4 0 0 2 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 2, 1 => exact cover_pt 2 1 0 2 1 0 0 1 0 2 1 0 2 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 2, 2 => exact cover_pt 10 0 0 2 2 0 2 2 0 (-2) 2 0 2 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 0, 0 => exact cover_pt 6 1 1 0 0 1 2 0 1 0 0 1 0 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 0, 1 => exact cover_pt 11 (1 / 2) 1 0 1 0 (-2) 2 2 2 0 1 0 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 0, 2 => exact cover_pt 8 0 1 0 2 1 0 2 1 2 2 1 0 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 1, 0 => exact cover_pt 6 (1 / 2) 1 1 0 1 2 0 1 0 0 1 1 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 1, 1 => exact cover_pt 3 (1 / 2) 1 1 1 0 1 1 2 1 1 1 1 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 1, 2 => exact cover_pt 8 (1 / 2) 1 1 2 1 0 2 1 2 2 1 1 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 2, 0 => exact cover_pt 6 0 1 2 0 1 2 0 1 0 0 1 2 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 2, 1 => exact cover_pt 1 (1 / 2) 1 2 1 0 4 0 2 0 2 1 2 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 2, 2 => exact cover_pt 8 1 1 2 2 1 0 2 1 2 2 1 2 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 0, 0 => exact cover_pt 9 1 2 0 0 1 2 2 2 0 0 2 0 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 0, 1 => exact cover_pt 4 0 2 0 1 2 0 1 2 2 1 2 0 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 0, 2 => exact cover_pt 1 1 2 0 2 0 4 0 2 0 2 2 0 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 1, 0 => exact cover_pt 5 0 2 1 0 2 1 0 2 1 2 2 1 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 1, 1 => exact cover_pt 3 1 2 1 1 0 1 1 2 1 1 2 1 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 1, 2 => exact cover_pt 5 1 2 1 2 2 1 0 2 1 2 2 1 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 2, 0 => exact cover_pt 11 1 2 2 0 0 (-2) 2 2 2 0 2 2 0 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 2, 1 => exact cover_pt 4 1 2 2 1 2 0 1 2 2 1 2 2 1 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 2, 2 => exact cover_pt 7 1 2 2 2 1 0 0 2 2 2 2 2 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
