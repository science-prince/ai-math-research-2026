import FormalConjectures.Wikipedia.BusyBeaver

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @science-prince
-- Earlier proofs include PRs #241, #14286, #35665 and #98704.

/- Induct backwards on the number of steps still to run. The tape may
   contain anything behind the head: a non-final command on a blank cell
   always moves in the same direction, uncovering another blank cell. -/
open Turing.BusyBeaver Machine

theorem OMA.solution : type_of% @BusyBeaver.BB_1 := by
  let M : Machine Bool Unit := fun _ _ ↦ some default
  refine IsGreatest.csSup_eq ⟨⟨⟨_, _, _, rfl, _, _, rfl, _, M,
    M.isHalting_iff_exists_haltsAt.2 ⟨1, rfl⟩⟩, M.haltingNumber_def 1 ⟨_, rfl⟩ rfl⟩, ?_⟩
  rintro n ⟨C, h⟩
  apply ENat.natCast_le_natCast.1
  rw [← h]
  refine sInf_le ⟨1, ?_, rfl⟩
  change ((C.M _ default).map _).bind _ = _
  rcases e : C.M default default with _ | ⟨_ | q, a, d⟩ <;> try rfl
  cases Fintype.card_le_one_iff.1 C.Λ_card.le q default
  obtain ⟨n, hn⟩ := C.M.isHalting_iff_exists_haltsAt.1 C.M_isHalting
  suffices ∀ m l, C.M.multiStep ⟨some default,
      if d = .left then ⟨default, default, l⟩ else ⟨default, l, default⟩⟩ m ≠ none from
    (this _ default (by cases d <;> exact hn)).elim
  refine Nat.rec (by simp) fun m ih l ↦ ?_
  cases d <;> simp [multiStep, step, e] <;> apply ih
