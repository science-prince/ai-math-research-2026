
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology BigOperators

namespace A023393MaxRad
noncomputable section

def chord (x y c : ℝ) : ℝ := x^2+y^2-2*x*y*c

theorem chord_symm (x y c : ℝ) : chord x y c = chord y x c := by unfold chord; ring

variable {n : Nat}

def Box (L U : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {r | ∀ i, r i ∈ Icc (L i) (U i)}

def Pairs (c : Fin n → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {r | ∀ i j, i≠j → 4 ≤ chord (r i) (r j) (c i j)}

def Feasible (L U : Fin n → ℝ) (c : Fin n → Fin n → ℝ) : Set (Fin n → ℝ) :=
  Box L U ∩ Pairs c

def Total (r : Fin n → ℝ) : ℝ := ∑ i, r i

theorem box_compact (L U : Fin n → ℝ) : IsCompact (Box L U) := by
  exact isCompact_pi_infinite (fun _ => isCompact_Icc)

theorem pairs_closed (c : Fin n → Fin n → ℝ) : IsClosed (Pairs c) := by
  have hEq : Pairs c =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _h : i ≠ j,
        {r : Fin n → ℝ | 4 ≤ chord (r i) (r j) (c i j)} := by
    ext r
    simp [Pairs]
  rw [hEq]
  refine isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ => ?_)))
  apply isClosed_le continuous_const
  unfold chord
  fun_prop

theorem feasible_compact (L U : Fin n → ℝ) (c : Fin n → Fin n → ℝ) :
    IsCompact (Feasible L U c) :=
  (box_compact L U).of_isClosed_subset ((box_compact L U).isClosed.inter (pairs_closed c)) inter_subset_left

theorem total_cont : Continuous (fun r : Fin n → ℝ => Total r) := by
  unfold Total
  exact continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)

theorem total_lt_update (r : Fin n → ℝ) (i : Fin n) {t : ℝ} (ht : r i < t) :
    Total r < Total (Function.update r i t) := by
  let R := Function.update r i t
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hS : ∑ j ∈ (Finset.univ.erase i : Finset (Fin n)), R j =
      ∑ j ∈ (Finset.univ.erase i : Finset (Fin n)), r j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) t r
  have h0 := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) r hi
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) R hi
  have hEq : R i = t := Function.update_self i t r
  rw [hS,hEq] at h1
  change (∑ j, r j) < ∑ j, R j
  linarith only [h0,h1,ht]

theorem force_contact_at_maximum {L U : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hc : ∀ i j, c i j = c j i) {r : Fin n → ℝ}
    (hr : r ∈ Feasible L U c) (hM : IsMaxOn Total (Feasible L U c) r) {i : Fin n}
    (hi : r i < U i) :
    ∃ j, i≠j ∧ chord (r i) (r j) (c i j)=4 ∧ r i < r j * c i j := by
  by_contra hno
  let N := 𝓝[Ioi (r i)] (r i)
  have hNB : N.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have Hgt : ∀ᶠ t in N, r i < t := eventually_mem_nhdsWithin
  have Hlt0 : ∀ᶠ t in 𝓝 (r i), t < U i := Iio_mem_nhds hi
  have Hlt : ∀ᶠ t in N, t < U i := Hlt0.filter_mono nhdsWithin_le_nhds
  have Hadj : ∀ᶠ t in N, ∀ j, i≠j → 4 ≤ chord t (r j) (c i j) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hne : i≠j
    · have h0 := hr.2 i j hne
      rcases lt_or_eq_of_le h0 with hslack | heq
      · have hC : Continuous (fun t : ℝ => chord t (r j) (c i j)) := by unfold chord; fun_prop
        have hf : ∀ᶠ t in 𝓝 (r i), 4 < chord t (r j) (c i j) :=
          hC.continuousAt.eventually (Ioi_mem_nhds hslack)
        exact (hf.filter_mono nhdsWithin_le_nhds).mono (fun _ ht _ => ht.le)
      · have hder : r j * c i j ≤ r i := by
          by_contra! hbad
          exact hno ⟨j,hne,heq.symm,hbad⟩
        refine Hgt.mono ?_
        intro t ht _
        have hq : chord t (r j) (c i j) =
            chord (r i) (r j) (c i j) + (t-r i)^2 +
              2*(t-r i)*(r i-r j*c i j) := by unfold chord; ring
        rw [hq,← heq]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hder),sq_nonneg (t-r i)]
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hne h))
  obtain ⟨t,ht,hU,hT⟩ := (Hgt.and (Hlt.and Hadj)).exists
  let R := Function.update r i t
  have hR : R ∈ Feasible L U c := by
    refine ⟨?_,?_⟩
    · intro j
      by_cases h : j=i
      · subst j
        have hT' : t ∈ Icc (L i) (U i) := ⟨(hr.1 i).1.trans ht.le,hU.le⟩
        simpa only [R,Function.update_self] using hT'
      · simpa only [R,Function.update_of_ne h] using hr.1 j
    · intro j k hjk
      by_cases hj : j=i
      · subst j
        have hk : k≠i := Ne.symm hjk
        simpa only [R,Function.update_self,Function.update_of_ne hk] using hT k hjk
      · by_cases hk : k=i
        · subst k
          have hq := hT j (Ne.symm hj)
          rw [chord_symm, hc i j] at hq
          simpa only [R,Function.update_self,Function.update_of_ne hj] using hq
        · simpa only [R,Function.update_of_ne hj,Function.update_of_ne hk] using hr.2 j k hjk
  have hM' : Total R ≤ Total r := hM hR
  exact (not_lt_of_ge hM') (total_lt_update r i ht)

theorem exists_all_outward_blockers {L U : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hc : ∀ i j, c i j = c j i)
    (hne : (Feasible L U c).Nonempty)
    (hstrict : ∀ r ∈ Feasible L U c, ∀ i, L i < U i → r i < U i) :
    ∃ r ∈ Feasible L U c, ∀ i, L i < U i →
      ∃ j, i≠j ∧ chord (r i) (r j) (c i j)=4 ∧ r i < r j*c i j := by
  obtain ⟨r,hr,hM⟩ := (feasible_compact L U c).exists_isMaxOn hne total_cont.continuousOn
  exact ⟨r,hr,fun i hi => force_contact_at_maximum hc hr hM (hstrict r hr i hi)⟩

theorem blocker_radius {a b c : ℝ} (ha : 0 < a)
    (hd : chord a b c = 4) (hs : a < b*c) (hc : c ≤ 1) (hb : 0 ≤ b) :
    a^2+4 < b^2 ∧ b-a ≤ 2 := by
  have hd' : a^2+b^2-2*a*b*c=4 := hd
  have hp := mul_pos ha (sub_pos.mpr hs)
  have hq := mul_nonneg (mul_nonneg ha.le hb) (sub_nonneg.mpr hc)
  have h2 : (b-a)^2≤4 := by nlinarith only [hd',hq]
  have h3 : b-a≤2 := by
    by_contra! ht
    nlinarith only [h2,mul_pos (show 0 < b-a-2 by linarith only [ht])
      (show 0 < b-a+2 by linarith only [ht])]
  exact ⟨by nlinarith only [hd',hp],h3⟩

theorem safe_push {r s V c : ℝ} (hr : 0 < r) (hV : r ≤ V)
    (hs : 0 ≤ s) (hsV : s ≤ V) (hcut : V^2-4 ≤ r*V)
    (hd : 4 ≤ chord r s c) : 4 ≤ chord V s c := by
  have hPow : s^2 ≤ V^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsV) (add_nonneg hs (hs.trans hsV))]
  have hD : 4 ≤ r^2+s^2-2*r*s*c := hd
  have hb : 2*s*c ≤ V+r := by
    by_contra! h
    nlinarith only [hPow,hcut,hD,mul_pos hr (sub_pos.mpr h)]
  have hp := mul_nonneg (sub_nonneg.mpr hV) (sub_nonneg.mpr hb)
  unfold chord
  nlinarith only [hD,hp]

theorem blocker_annulus {a H V : ℝ}
    (B : ∃ b c : ℝ, 0≤b ∧ c≤1 ∧ (b≤H ∨ b=V) ∧ chord a b c=4 ∧ a<b*c)
    (ha : 0 < a) : a^2 + 4 < H^2 ∨ V-2 ≤ a := by
  obtain ⟨b,c,hb,hc,hbh,hh,ht⟩ := B
  have hg := blocker_radius ha hh ht hc hb
  rcases hbh with h | rfl
  · left
    have hb2 : b^2 ≤ H^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb (hb.trans h))]
    exact hg.1.trans_le hb2
  · right
    linarith only [hg.2]

#print axioms A023393MaxRad.exists_all_outward_blockers
#print axioms A023393MaxRad.blocker_annulus
end
end A023393MaxRad
