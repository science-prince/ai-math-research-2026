import FormalConjectures.Arxiv.«2605.12342».Conjecture1

/- The carrier proof is due to @jlgmaarav, shortened by @mnewlin and @xterLeVrai.
For odd u and v, take a = u⁻¹v so that
ua = v by cancellation, independently of the order of u. -/
namespace OMA.Rank33

open Equiv Equiv.Perm Arxiv.«2605.12342»

abbrev G := Perm (Fin 3) × Perm (Fin 3)
abbrev E (x : G) := sign x.1 = 1 ∧ sign x.2 = 1
abbrev O (x : G) := sign x.1 = -1 ∧ sign x.2 = -1

def t (r a : G) : List G := [1, a, a * a, r, r * a, r * a * a]

set_option maxRecDepth 4096 in
theorem c : ∀ r a : G, O r → E a →
    (t r a).all (fun x => decide (x⁻¹ ∈ t r a)) = true ∧
    (t r a).all (fun x => (t r a).all (fun y => decide (x * y ∈ t r a))) = true ∧
    ∃ b : G, E b ∧ b ∉ t r a := by decide +kernel


lemma X : ∃ r : G, O r := by decide

lemma m {x : G} : x ∈ gammaSubgroup 3 3 ↔ sign x.1 = sign x.2 := by
  simp [gammaSubgroup, signDiffHom, mul_eq_one_iff_eq_inv]

lemma s (x : gammaSubgroup 3 3) : E x.val ∨ O x.val := by
  have hx := m.1 x.property
  cases Int.units_eq_one_or (sign x.val.1) <;> simp_all [E, O]

def F : Subgroup G :=
  (sign.comp (MonoidHom.fst _ _)).ker ⊓
    (sign.comp (MonoidHom.snd _ _)).ker


lemma P (L : Subgroup G) {u v : gammaSubgroup 3 3} (hu : u.val ∈ L) (hv : v.val ∈ L)
    (b : gammaSubgroup 3 3) (hb : b.val ∉ L) : Subgroup.closure {u, v} ≠ ⊤ := by
  intro h
  exact hb ((Subgroup.closure_le (K := L.comap (gammaSubgroup 3 3).subtype)).2 (by rintro x (rfl | rfl) <;> assumption) (h ▸ Subgroup.mem_top b))

lemma K (r a : G) (hr : O r) (ha : E a)
    {u v : gammaSubgroup 3 3} (hu : u.val ∈ t r a) (hv : v.val ∈ t r a) :
    Subgroup.closure {u, v} ≠ ⊤ := by
  obtain ⟨hi, hm, b, hb, hn⟩ := c r a hr ha
  simp only [List.all_eq_true, decide_eq_true_eq] at hi hm
  let L : Subgroup G := {
    carrier := {x | x ∈ t r a}
    one_mem' := by simp [t]
    mul_mem' := fun {_ _} hx hy => hm _ hx _ hy
    inv_mem' := fun {_} hx => hi _ hx }
  exact P L hu hv ⟨b, m.2 (hb.1.trans hb.2.symm)⟩ hn

end OMA.Rank33

open OMA.Rank33 Equiv.Perm in
theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_3_3 := by
  intro u v
  rcases s u with hu | hu <;> rcases s v with hv | hv
  · obtain ⟨b, hb⟩ := X
    refine P F hu hv ⟨b, m.2 (hb.1.trans hb.2.symm)⟩ ?_
    exact fun he => (by decide : (1 : ℤˣ) ≠ -1) (he.1.symm.trans hb.1)
  · apply K _ _ hv hu <;> simp [t]
  · apply K _ _ hu hv <;> simp [t]
  · have ha : E (u.val⁻¹ * v.val) := by
      simp [E, Equiv.Perm.sign_mul, hu.1, hu.2, hv.1, hv.2]
    apply K _ _ hu ha <;> simp [t]
