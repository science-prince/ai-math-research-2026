import FormalConjectures.Arxiv.«2605.12342».Conjecture1

/- The carrier proof is due to @jlgmaarav, shortened by @mnewlin and @xterLeVrai.
A single ten-word list covers every two-generator subgroup, replacing all parity cases.
Its closure and omission of a group element are checked in the kernel. -/
open Equiv Equiv.Perm Arxiv.«2605.12342»

private abbrev G := Perm (Fin 3) × Perm (Fin 3)
private abbrev M (x : G) := sign x.1 = sign x.2

private def t (u v : G) : List G :=
  [1,u,v,u*v,v*u,u*u,v*v,u*v*u,u*v*v,u*u*v*v]

set_option maxRecDepth 4096 in
private theorem c : ∀ u v : G, M u → M v →
    (t u v).all (fun x => decide (x⁻¹ ∈ t u v)) = true ∧
    (t u v).all (fun x => decide (x*u ∈ t u v ∧ x*v ∈ t u v)) = true ∧
    ∃ b : G, M b ∧ b ∉ t u v := by decide +kernel

private lemma m {x : G} : x ∈ gammaSubgroup 3 3 ↔ M x := by
  simp [M,gammaSubgroup,signDiffHom,mul_eq_one_iff_eq_inv]

theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_3_3 := by
  intro u v h
  obtain ⟨hi,hm,b,hb,hn⟩ := c u.val v.val (m.mp u.property) (m.mp v.property)
  simp only [List.all_eq_true,decide_eq_true_eq] at hi hm
  have hU {x} (hx : x ∈ t u.val v.val) := (hm x hx).1
  have hV {x} (hx : x ∈ t u.val v.val) := (hm x hx).2
  let L : Subgroup G := {
    carrier := {x | x ∈ t u.val v.val}
    one_mem' := by simp [t]
    mul_mem' := by
      intro x y hx hy
      change y ∈ t u.val v.val at hy
      simp only [t,List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [mul_one,←mul_assoc] <;>
        repeat first | exact hx | apply hU | apply hV
    inv_mem' := fun {_} hx => hi _ hx }
  have hu : u.val ∈ L := by change _ ∈ t u.val v.val; simp [t]
  have hv : v.val ∈ L := by change _ ∈ t u.val v.val; simp [t]
  let b' : gammaSubgroup 3 3 := ⟨b,m.mpr hb⟩
  have hb' : b' ∈ Subgroup.closure {u,v} := by rw [h]; exact Subgroup.mem_top _
  exact hn ((Subgroup.closure_le (K := L.comap (gammaSubgroup 3 3).subtype)).2
    (by rintro x (rfl|rfl) <;> assumption) hb')
