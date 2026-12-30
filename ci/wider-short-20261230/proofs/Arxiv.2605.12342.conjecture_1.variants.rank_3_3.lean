import FormalConjectures.Arxiv.«2605.12342».Conjecture1

/- The finite subgroup carrier proof is due to @jlgmaarav, shortened by @mnewlin and @xterLeVrai.
The carrier is the product of the two cyclic subgroups unless both generators are odd,
when it is {1,u,v,uv,vu,uvu}. All closure properties are checked by the kernel. -/

open Equiv Equiv.Perm Arxiv.«2605.12342»

private abbrev G := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)

private instance : Fintype G :=
  inferInstanceAs (Fintype (Perm (Fin 3) × Perm (Fin 3)))

private instance : DecidableEq G :=
  inferInstanceAs (DecidableEq (Perm (Fin 3) × Perm (Fin 3)))
private abbrev M (x : G) := sign x.1 = sign x.2

private instance (x : G) : Decidable (M x) :=
  inferInstanceAs (Decidable (sign x.1 = sign x.2))

private def t (u v : G) : List G :=
  if sign u.1 = -1 ∧ sign v.1 = -1 then [1,u,v,u*v,v*u,u*v*u]
  else [1,u,u*u,v,u*v,u*u*v,v*v,u*v*v,u*u*v*v]

private def C (u v : G) : Prop :=
    1 ∈ t u v ∧ u ∈ t u v ∧ v ∈ t u v ∧
    (t u v).all (fun x => decide (x⁻¹ ∈ t u v)) = true ∧
    (t u v).all (fun x => (t u v).all (fun y => decide (x*y ∈ t u v))) = true ∧
    ∃ b : G, M b ∧ b ∉ t u v

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
private instance (u v : G) : Decidable (C u v) := by
  unfold C
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
private theorem c : ∀ u v : G, M u → M v → C u v := by decide +kernel

private lemma m {x : G} : x ∈ gammaSubgroup 3 3 ↔ M x := by
  simp [gammaSubgroup, signDiffHom, mul_eq_one_iff_eq_inv, M]

theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_3_3 := by
  intro u v h
  have H := c u.val v.val (m.mp u.property) (m.mp v.property)
  unfold C at H
  obtain ⟨h1,hu,hv,hi,hm,b,hb,hn⟩ := H
  simp only [List.all_eq_true, decide_eq_true_eq] at hi hm
  let L : Subgroup (gammaSubgroup 3 3) := {
    carrier := {x | x.val ∈ t u.val v.val}
    one_mem' := h1
    mul_mem' := fun {_ _} hx hy => hm _ hx _ hy
    inv_mem' := fun {_} hx => hi _ hx }
  exact hn ((Subgroup.closure_le (K := L)).2 (by rintro x (rfl | rfl) <;> assumption)
    (h ▸ Subgroup.mem_top (⟨b,m.mpr hb⟩ : gammaSubgroup 3 3)))
