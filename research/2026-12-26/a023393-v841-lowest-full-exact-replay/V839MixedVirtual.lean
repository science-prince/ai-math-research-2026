import V838ClosedLowestProxy

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5

/-- The virtual inner configuration is used only on the inner pairs, with the
original angles. The real configuration and its cross distances are unchanged.
An adaptive J is allowed when the current physical upper V is smaller. -/
theorem same_angles_virtual_inner
    {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : r 6 < rad 3500)
    {J V : ℝ} (HV : r 6 ≤ V) (HJ : J ≤ rad 2358) (hs : V^2-4 ≤ J*V) :
    let e := offset 7 14 0 (by decide)
    ∃ q : Fin 7 → ℝ,
      Rays q (θ ∘ e) ∧
      (∀ i : Fin 7, 2 ≤ i → q i = V) ∧
      (∀ i : Fin 7, q i = if J ≤ r (e i) then V else r (e i)) := by
  intro e
  have Q := vertical_subset (offset_strict 7 14 0 (by decide)) P
  have I (j : Fin 7) : e j ≤ (6 : Fin 14) := by change 0+j.val ≤ 6; omega
  have R : ∀ j : Fin 7, (r ∘ e) j ≤ V := fun j => (P.ru (I j)).trans HV
  let q : Fin 7 → ℝ := sat J V ∘ (r ∘ e)
  have O : Rays q (θ ∘ e) := continuously_sorted_sat Q R hs
  have rad2 : rad 2358 ≤ r 2 := (exact_lowest_band_restrictions P H).2.2
  refine ⟨q,O,?_,?_⟩
  · intro i hi
    have I₂ : 2 ≤ i.val := hi
    have E : (2 : Fin 14) ≤ e i := by change 2 ≤ 0+i.val; omega
    have JI : J ≤ r (e i) := HJ.trans (rad2.trans (P.ru E))
    exact if_pos JI
  · intro i
    rfl

/-- At the full 3.500 cap, exactly the two radii proved below 2.358 remain
untouched. This gives virtual inner constraints on the original phases. -/
theorem fixed_virtual_inner
    {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : r 6 < rad 3500) :
    let e := offset 7 14 0 (by decide)
    ∃ q : Fin 7 → ℝ,
      Rays q (θ ∘ e) ∧ (∀ i : Fin 7, 2 ≤ i → q i = rad 3500) ∧
      q 0 = r 0 ∧ q 1 = r 1 := by
  intro e
  obtain ⟨q,R,O,E⟩ := same_angles_virtual_inner P H H.le (J:=rad 2358) le_rfl (by norm_num [rad])
  have L : r 1 < rad 2358 := (exact_lowest_band_restrictions P H).2.1
  have L0 : r 0 < rad 2358 := (P.ru (by decide : (0 : Fin 14) ≤ 1)).trans_lt L
  refine ⟨q,R,O,?_,?_⟩
  · rw [E 0]
    change (if rad 2358 ≤ r 0 then rad 3500 else r 0) = r 0
    rw [if_neg (not_le_of_gt L0)]
  · rw [E 1]
    change (if rad 2358 ≤ r 1 then rad 3500 else r 1) = r 1
    rw [if_neg (not_le_of_gt L)]

end A023393EarlyTrace
#print axioms A023393EarlyTrace.same_angles_virtual_inner
#print axioms A023393EarlyTrace.fixed_virtual_inner

