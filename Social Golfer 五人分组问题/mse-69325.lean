import OMAStatements.S_mse_69325

/-
Social Golfer Problem - Quintets, the 25-player question of Ed Pegg.
Jyrki Lahtonen gave the affine-plane schedule in comments 163998 and 164002
on https://math.stackexchange.com/questions/69325 (also IW33, answer 2891086).
Lean statement by Genbox (#88455). Earlier submissions include ember-lab-admin
(#88957), Genbox (#156738), Volkopat (#229330) and zazesty (#236065).
The last two also check a finite schedule by decision. Here the upper bound
allows unequal groups and only controls repeated meetings with one player.
Source: https://github.com/lefttosolve2/open-math-agents (Apache-2.0)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Credit: @science-prince (shorter Lean proof with a general partner bound).
-/

open Finset OMA.S_mse_69325

/-- The sum of daily partner counts is strictly less than the population.
Only repeated meetings with the chosen player need to be excluded. -/
theorem OMA.S_mse_69325.partner_bound {D P B : Type*} [Fintype D] [Fintype P]
    [DecidableEq B] (g : D → P → B) (p : P)
    (h : ∀ d e, d ≠ e → ∀ q, g d q = g d p → g e q = g e p → q = p) :
    ∑ d, (#{q | g d q = g d p} - 1) < Fintype.card P := by
  classical
  let f (d : D) := (univ.filter fun q => g d q = g d p).erase p
  have hd : (↑(univ : Finset D) : Set D).PairwiseDisjoint f := by
    intro d _ e _ ne
    apply disjoint_left.mpr
    intro q u v
    simp [f] at u v
    exact u.1 (h d e ne q u.2 v.2)
  have ht := card_lt_univ_of_notMem (s := univ.biUnion f) (x := p) (by simp [f])
  rw [card_biUnion hd] at ht
  simpa [f, card_erase_of_mem] using ht

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  refine ⟨⟨fun d p => d.elim p.1 (fun m => p.2 + m * p.1), ?_⟩, ?_⟩
  · unfold valid
    decide +kernel
  · intro D _ g ⟨size, unique⟩
    have h := partner_bound g 0 (fun d e ne q => unique d e ne q 0)
    simp [size, Golfer] at h
    omega
