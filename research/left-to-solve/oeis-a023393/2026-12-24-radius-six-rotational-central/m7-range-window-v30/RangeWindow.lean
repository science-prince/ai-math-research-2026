import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Init.Data.List.SplitOn.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option autoImplicit false
namespace A023393Cos6
noncomputable section

theorem function_from_nonnegative_derivative {f fp : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (fp x) x) (h0 : f 0 = 0)
    (hp : ∀ x, 0 ≤ x → 0 ≤ fp x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hall : Differentiable ℝ f := fun y => (hf y).differentiableAt
  have hg : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hall.continuous.continuousOn hall.differentiableOn (by
      intro y hy
      rw [(hf y).deriv]
      exact hp y (interior_subset hy))
  have hi0 : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have hix : x ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr hx
  have hs := hg hi0 hix hx
  rw [h0] at hs
  exact hs

theorem sin_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ Real.sin x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.sin y-(y-y^3/6)) (fp:=fun y => Real.cos y-(1-y^2/2)) ?_
    (by simp) ?_ hx
  · intro y
    convert (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)) using 1
    all_goals first | rfl | ring
  · exact fun y _ => sub_nonneg.mpr (Real.one_sub_sq_div_two_le_cos (x:=y))

theorem cos_quartic_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (1-y^2/2+y^4/24)-Real.cos y) (fp:=fun y => Real.sin y-(y-y^3/6)) ?_
    (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_cubic_lower hy)

theorem sin_quintic_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (y-y^3/6+y^5/120)-Real.sin y)
    (fp := fun y => (1-y^2/2+y^4/24)-Real.cos y) ?_ (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (cos_quartic_upper hy)

def P6 (x : ℝ) : ℝ := 1-x^2/2+x^4/24-x^6/720

theorem cos_sextic_lower {x : ℝ} (hx : 0 ≤ x) : P6 x ≤ Real.cos x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.cos y-P6 y)
    (fp := fun y => (y-y^3/6+y^5/120)-Real.sin y) ?_ (by simp [P6]) ?_ hx
  · intro y
    convert (Real.hasDerivAt_cos y).sub ((((hasDerivAt_const y (1:ℝ)).sub
      ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_quintic_upper hy)

#print axioms A023393Cos6.cos_sextic_lower

theorem P6_derivative (x : ℝ) : HasDerivAt P6 (-x+x^3/6-x^5/120) x := by
  unfold P6
  convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
    ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720) using 1
  all_goals first | rfl | ring

theorem P6_antitone : AntitoneOn P6 (Set.Ici 0) := by
  have h : Differentiable ℝ P6 := fun x => (P6_derivative x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.continuous.continuousOn h.differentiableOn ?_
  intro x hx
  rw [(P6_derivative x).deriv]
  have h₀ : x ∈ Set.Ici (0:ℝ) := interior_subset hx
  have hx₀ : 0 ≤ x := h₀
  have hq : 0 ≤ x * ((x^2-10)^2+20) :=
    mul_nonneg hx₀ (by nlinarith only [sq_nonneg (x^2-10)])
  nlinarith only [hq]

#print axioms A023393Cos6.P6_antitone

end
end A023393Cos6


set_option autoImplicit false
namespace A023393AngleTick6
noncomputable section

def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z
def gamma (k : ℕ) : ℝ := A023393Cos6.P6 ((k:ℝ)*(3141592654/1000000000000000))

/-- If a ≤ b, then increasing only b does not reduce the squared chord at fixed cosine. -/
theorem increase_larger {a b H z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hH : b ≤ H) (hz : z ≤ 1) :
    D a b z ≤ D a H z := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hz)
  have ht : 0 ≤ H+b-2*a*z := by nlinarith only [hab,hH,h₁]
  have h₂ := mul_nonneg (sub_nonneg.mpr hH) ht
  unfold D
  nlinarith only [h₂]

/-- The squared chord is convex in the smaller radius at fixed larger radius and cosine. -/
theorem radial_endpoints {A B a H z : ℝ} (ha : A ≤ a ∧ a ≤ B)
    (h₀ : D A H z ≤ 4) (h₁ : D B H z ≤ 4) : D a H z ≤ 4 := by
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with h | h
  · have he : a = A := le_antisymm (ha.2.trans_eq h.symm) ha.1
    simpa only [he] using h₀
  · let t := (a-A)/(B-A)
    have hp : 0 < B-A := sub_pos.mpr h
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha.1) hp.le
    have ht₁ : t ≤ 1 := (div_le_one₀ hp).mpr (by linarith only [ha.2])
    have he : t*(B-A) = a-A := div_mul_cancel₀ _ hp.ne'
    have hq := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)
    have hE : (1-t)*D A H z + t*D B H z = D a H z + (B-a)*(a-A) := by
      calc
        _ = D A H z + (t*(B-A))*(B+A-2*H*z) := by unfold D; ring
        _ = _ := by rw [he]; unfold D; ring
    have ht := mul_nonneg ht₀ (sub_nonneg.mpr h₁)
    have hs := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h₀)
    nlinarith only [hE,hq,ht,hs]

theorem tick_cosine (k : ℕ) : gamma k ≤ Real.cos ((k:ℝ)*Real.pi/1000000) := by
  let x : ℝ := (k:ℝ)*(3141592654/1000000000000000)
  let d : ℝ := (k:ℝ)*Real.pi/1000000
  have hp : Real.pi < (3141592654/1000000000 : ℝ) := by
    have ha := Real.pi_lt_d20
    linarith only [ha]
  have hd : d ≤ x := by
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg hk (show 0 ≤ (3141592654/1000000000 : ℝ)-Real.pi by linarith only [hp])
    dsimp only [d,x]
    nlinarith only [hm]
  have hd0 : 0 ≤ d := by
    dsimp only [d]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxd : x ∈ Set.Ici (0:ℝ) := hd0.trans hd
  have hdd : d ∈ Set.Ici (0:ℝ) := hd0
  calc
    gamma k ≤ A023393Cos6.P6 d := A023393Cos6.P6_antitone hdd hxd hd
    _ ≤ _ := A023393Cos6.cos_sextic_lower hd0

theorem gamma_le_one (k : ℕ) : gamma k ≤ 1 := by

  have hA : (0:ℝ) ≤ (3141592654/1000000000000000 : ℝ) := by norm_num
  have hx : (k:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg _) hA)
  have hz : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have h := A023393Cos6.P6_antitone hz hx hx
  have h0 : A023393Cos6.P6 0 = 1 := by norm_num [A023393Cos6.P6]
  exact h.trans_eq h0

/-- A two-endpoint numerical certificate transfers to both circular gaps. -/
theorem ordered_box_gaps {A B H a b δ : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbH : b ≤ H) (haBox : A ≤ a ∧ a ≤ B)
    (hδ : 0 ≤ δ ∧ δ ≤ Real.pi) (hk : k ≤ 1000000)
    (h0 : D A H (gamma k) ≤ 4) (h1 : D B H (gamma k) ≤ 4)
    (hs : 4 ≤ D a b (Real.cos δ) ∧ 4 ≤ D a b (-Real.cos δ)) :
    (k:ℝ)*Real.pi/1000000 ≤ δ ∧ δ ≤ Real.pi-(k:ℝ)*Real.pi/1000000 := by
  let x := (k:ℝ)*Real.pi/1000000
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxπ : x ≤ Real.pi := by
    have hk' : (k:ℝ) ≤ 1000000 := by exact_mod_cast hk
    have hm := mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le
    dsimp only [x]
    nlinarith only [hm]
  have hg := gamma_le_one k
  have dh : D a b (gamma k) ≤ 4 := (increase_larger ha.le hab hbH hg).trans
    (radial_endpoints haBox h0 h1)
  have stop (z : ℝ) (hd : 4 ≤ D a b z) : z ≤ gamma k := by
    by_contra! hz
    have hb := ha.trans_le hab
    have he := mul_pos (mul_pos ha hb) (sub_pos.mpr hz)
    unfold D at hd dh
    nlinarith only [hd,dh,he]
  have f : gamma k ≤ Real.cos x := tick_cosine k
  change x ≤ δ ∧ δ ≤ Real.pi-x
  constructor
  · by_contra! h
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hxπ h
    exact (not_lt_of_ge ((stop _ hs.1).trans f)) hl
  · by_contra! h
    have hl : Real.pi-δ < x := by linarith only [h]
    have hnon : 0 ≤ Real.pi-δ := sub_nonneg.mpr hδ.2
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hnon hxπ hl
    rw [Real.cos_pi_sub] at hh
    exact (not_lt_of_ge ((stop _ hs.2).trans f)) hh

#print axioms A023393AngleTick6.increase_larger
#print axioms A023393AngleTick6.radial_endpoints
#print axioms A023393AngleTick6.tick_cosine
#print axioms A023393AngleTick6.ordered_box_gaps
end
end A023393AngleTick6


set_option autoImplicit false

namespace A023393Assignment
noncomputable section
open scoped BigOperators

/-- An arbitrary finite list of angles can be sorted, with ties retained. -/
theorem sorted_enumeration {ι : Type} [Fintype ι] (θ : ι → ℝ) (m : ℕ)
    (hm : Fintype.card ι = m) :
    ∃ e : Fin m ≃ ι, Monotone (fun i => θ (e i)) := by
  classical
  let l := (Finset.univ : Finset ι).toList
  let le (i j : ι) := decide (θ i ≤ θ j)
  let s := l.mergeSort le
  have hs : s.Perm l := List.mergeSort_perm _ _
  have hn : s.length = m := hs.length_eq.trans
    ((Finset.length_toList _).trans (Finset.card_univ.trans hm))
  have hnd : s.Nodup := hs.nodup_iff.mpr (Finset.nodup_toList _)
  let f (i : Fin m) := s.get (Fin.cast hn.symm i)
  have hf : Function.Injective f := (List.nodup_iff_injective_get.mp hnd).comp (Fin.cast_injective hn.symm)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf,by simpa only [Fintype.card_fin] using hm.symm⟩
  refine ⟨Equiv.ofBijective f hb,?_⟩
  have htrans (a b c : ι) : le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact le_trans
  have htotal (a b : ι) : le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hsorted : s.Pairwise (fun i j => le i j) := List.pairwise_mergeSort htrans htotal l
  intro i j hji
  rcases Fin.eq_or_lt_of_le hji with h | h
  · exact h ▸ le_rfl
  · have hc : Fin.cast hn.symm i < Fin.cast hn.symm j := h
    have hj := hsorted.rel_get_of_lt hc
    exact of_decide_eq_true hj

/-- Certified assignment duals lower-bound every cyclic angle order, not just one chosen order. -/
theorem circular_assignment {n : ℕ} (θ : Fin (n+2) → ℝ) (C : ℝ)
    (u v : Fin (n+2) → ℝ)
    (hd : ∀ i j, i≠j → θ i ≤ θ j →
      u i+v j ≤ θ j-θ i ∧ u j+v i ≤ C-(θ j-θ i)) :
    (∑ i, u i) + (∑ i, v i) ≤ C := by
  classical
  obtain ⟨e,he⟩ := sorted_enumeration θ (n+2) (Fintype.card_fin _)
  let p := finRotate (n+2)
  let wrap (i : Fin (n+2)) := if i = Fin.last (n+1) then C else 0
  have hi (i : Fin (n+2)) :
      u (e i) + v (e (p i)) ≤ θ (e (p i)) - θ (e i) + wrap i := by
    by_cases hh : i = Fin.last (n+1)
    · have h0 : p i = 0 := by rw [hh]; exact finRotate_last
      have hz : (0 : Fin (n+2)) < i := by
        rw [hh]
        apply Fin.mk_lt_mk.mpr
        change 0 < n+1
        omega
      have hj := (hd (e 0) (e i) (fun hn => (ne_of_lt hz) (e.injective hn)) (he hz.le)).2
      rw [h0]
      simp only [wrap,if_pos hh]
      linarith only [hj]
    · have hz : i.val < n+1 := by
        by_contra! h
        apply hh
        apply Fin.ext
        change i.val = n+1
        have h' := i.isLt
        omega
      have h0 : p i = ⟨i.val+1,by omega⟩ := finRotate_of_lt hz
      have hn : i < p i := by rw [h0]; exact Fin.mk_lt_mk.mpr (by omega)
      have h := (hd (e i) (e (p i)) (fun hE => (ne_of_lt hn) (e.injective hE)) (he hn.le)).1
      simpa only [wrap,if_neg hh,add_zero] using h
  have hsum :
      (∑ i, (u (e i)+v (e (p i)))) ≤ (∑ i, (θ (e (p i))-θ (e i)+wrap i)) :=
    Finset.sum_le_sum (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_sub_distrib] at hsum
  have hu := e.sum_comp u
  have hv := (p.trans e).sum_comp v
  have hθ := Equiv.sum_comp p (fun i => θ (e i))
  have hw : ∑ i, wrap i = C := by simp [wrap]
  change (∑ i, u (e i))+(∑ i, v (e (p i))) ≤
    (∑ i, θ (e (p i)))-(∑ i, θ (e i))+(∑ i, wrap i) at hsum
  rw [hu] at hsum
  change (∑ i, v (e (p i))) = ∑ i, v i at hv
  rw [hv,hθ,hw] at hsum
  simpa using hsum

#print axioms A023393Assignment.sorted_enumeration
#print axioms A023393Assignment.circular_assignment
end
end A023393Assignment


namespace A023393M5
noncomputable section
open scoped BigOperators
open A023393AngleTick6

def rad (k : ℕ) : ℝ := (k:ℝ)/1000

structure TickRow where
  a : ℕ
  b : ℕ
  k : ℕ

def TickRow.OK (e : TickRow) : Prop :=
  let d : ℕ := 1000000000000000
  let y : ℕ := e.k * 3141592654
  e.a ≤ e.b ∧ e.k ≤ 1000000 ∧
    360*d^6*(e.b-e.a)^2 + 360*d^4*y^2*(e.a*e.b) + y^6*(e.a*e.b) ≤
      360*d^6*4000000 + 30*d^2*y^4*(e.a*e.b)

instance (e : TickRow) : Decidable e.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

inductive TickTable where
  | empty
  | node (key : TickRow) (left right : TickTable)

def tableOK : TickTable → Bool
  | .empty => true
  | .node e l r => decide e.OK && (tableOK l && tableOK r)

def look (T : TickTable) (a b : ℕ) : ℕ :=
  match T with
  | .empty => 0
  | .node e l r =>
    if e.a = a ∧ e.b = b then e.k
    else if a < e.a ∨ a = e.a ∧ b < e.b then look l a b else look r a b

theorem look_found {T : TickTable} {a b : ℕ} (hc : tableOK T = true) :
    look T a b = 0 ∨ (TickRow.mk a b (look T a b)).OK := by
  induction T with
  | empty => exact Or.inl rfl
  | node e l r ihl ihr =>
    have hh : decide e.OK = true ∧ tableOK l = true ∧ tableOK r = true := by
      simpa only [tableOK,Bool.and_eq_true] using hc
    by_cases h : e.a = a ∧ e.b = b
    · rcases e with ⟨x,y,k⟩
      change x=a ∧ y=b at h
      rcases h with ⟨rfl,rfl⟩
      exact Or.inr (by simpa [look] using of_decide_eq_true hh.1)
    · by_cases hg : a < e.a ∨ a = e.a ∧ b < e.b
      · simpa only [look,if_neg h,if_pos hg] using ihl hh.2.1
      · simpa only [look,if_neg h,if_neg hg] using ihr hh.2.2

theorem row_to_chord {a b k : ℕ} (h : (TickRow.mk a b k).OK) :
    D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases h with ⟨hab,_,hh⟩
  let y : ℝ := (k:ℝ)*3141592654
  let d : ℝ := 1000000000000000
  have hr : 360*d^6*((b:ℝ)-(a:ℝ))^2 + 360*d^4*y^2*((a:ℝ)*(b:ℝ)) + y^6*((a:ℝ)*(b:ℝ)) ≤
      360*d^6*4000000 + 30*d^2*y^4*((a:ℝ)*(b:ℝ)) := by
    dsimp only [d,y]
    exact_mod_cast hh
  have he : (360*d^6*1000000)*(D (rad a) (rad b) (gamma k)-4) =
      360*d^6*((b:ℝ)-(a:ℝ))^2 + 360*d^4*y^2*((a:ℝ)*(b:ℝ)) + y^6*((a:ℝ)*(b:ℝ)) -
        (360*d^6*4000000 + 30*d^2*y^4*((a:ℝ)*(b:ℝ))) := by
    unfold D rad gamma A023393Cos6.P6
    dsimp only [d,y]
    ring
  have hs : (360*d^6*1000000)*(D (rad a) (rad b) (gamma k)-4) ≤ 0 := by
    rw [he]
    linarith only [hr]
  have hpd : 0 < 360*d^6*1000000 := by norm_num [d]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs hpd)

theorem gamma_antitone {i j : ℕ} (h : i ≤ j) : gamma j ≤ gamma i := by
  have h₀ : (0:ℝ) ≤ 3141592654/1000000000000000 := by norm_num
  have hi : (i:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) h₀
  have hj : (j:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) h₀
  have hm := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast h) h₀
  exact A023393Cos6.P6_antitone hi hj hm

theorem read_bound {T : TickTable} {a b k : ℕ} (hT : tableOK T = true)
    (hk : 0 < k) (hle : k ≤ look T a b) :
    k ≤ 1000000 ∧ D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases look_found (a:=a) (b:=b) hT with h | h
  · omega
  · have hb := row_to_chord h
    have hs := gamma_antitone hle
    have h1 : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have h2 : 0 ≤ rad b := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hh := mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr hs)
    constructor
    · exact hle.trans h.2.1
    · unfold D at *
      nlinarith only [hb,hh]

structure Box where
  L : Fin 14 → ℕ
  H : Fin 14 → ℕ

def Box.Holds (b : Box) (r : Fin 14 → ℝ) : Prop :=
  ∀ i, rad (b.L i) ≤ r i ∧ r i ≤ rad (b.H i)

def goLeft (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨B.L,fun j => if j ≤ i then min (B.H j) p else B.H j⟩

def goRight (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨fun j => if i ≤ j then max (B.L j) p else B.L j,B.H⟩

theorem rad_mono : Monotone rad := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem rad_min (a b : ℕ) : rad (min a b) = min (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (rad_mono h)]
  · rw [min_eq_right h,min_eq_right (rad_mono h)]

theorem rad_max (a b : ℕ) : rad (max a b) = max (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (rad_mono h)]
  · rw [max_eq_left h,max_eq_left (rad_mono h)]

theorem left_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : r i ≤ rad p) : (goLeft B i p).Holds r := by
  intro j
  refine ⟨(h j).1,?_⟩
  by_cases hj : j ≤ i
  · change r j ≤ rad (if j ≤ i then min (B.H j) p else B.H j)
    rw [if_pos hj,rad_min]
    exact le_min (h j).2 ((hm hj).trans hp)
  · simpa only [goLeft,if_neg hj] using (h j).2

theorem right_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : rad p ≤ r i) : (goRight B i p).Holds r := by
  intro j
  refine ⟨?_,(h j).2⟩
  by_cases hj : i ≤ j
  · change rad (if i ≤ j then max (B.L j) p else B.L j) ≤ r j
    rw [if_pos hj,rad_max]
    exact max_le (h j).1 (hp.trans (hm hj))
  · simpa only [goRight,if_neg hj] using (h j).1

def rawW (T : TickTable) (B : Box) (i j : Fin 14) : ℕ :=
  min (look T (B.L i) (B.H j)) (look T (min (B.H i) (B.H j)) (B.H j))

def w (T : TickTable) (B : Box) (i j : Fin 14) : ℕ :=
  if i ≤ j then rawW T B i j else rawW T B j i

theorem rawW_valid {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi) (i j : Fin 14) (hij : i ≤ j)
    (hd : 4 ≤ D (r i) (r j) (Real.cos |θ j-θ i|) ∧
      4 ≤ D (r i) (r j) (-Real.cos |θ j-θ i|)) :
    (rawW T B i j : ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧
      |θ j-θ i|≤ Real.pi-(rawW T B i j : ℝ)*Real.pi/1000000 := by
  let k := rawW T B i j
  have hth : 0 ≤ |θ j-θ i| ∧ |θ j-θ i| ≤ Real.pi := by
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    have hi := hθ i
    have hj := hθ j
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  change (k:ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧ |θ j-θ i|≤ Real.pi-(k:ℝ)*Real.pi/1000000
  by_cases hk : k=0
  · simpa only [hk,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hth
  · have hpos := Nat.pos_of_ne_zero hk
    have hr0 := read_bound hT hpos (min_le_left _ _)
    have hr1 := read_bound hT hpos (min_le_right _ _)
    have hab := hm hij
    have hL := (hB i).1
    have hU : r i ≤ rad (min (B.H i) (B.H j)) := by
      rw [rad_min]
      exact le_min (hB i).2 (hab.trans (hB j).2)
    exact ordered_box_gaps (lt_of_lt_of_le (by norm_num) (hR i)) hab (hB j).2 ⟨hL,hU⟩
      hth hr0.1 hr0.2 hr1.2 hd

theorem absolute_cos_gap (x : ℝ) : Real.cos |x| = Real.cos x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg]

theorem D_swap (a b z : ℝ) : D a b z = D b a z := by unfold D; ring

theorem w_valid {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (i j : Fin 14) (hij : i≠j) (hijθ : θ i ≤ θ j) :
    (w T B i j : ℝ)*Real.pi/1000000 ≤ θ j-θ i ∧
      θ j-θ i≤ Real.pi-(w T B i j : ℝ)*Real.pi/1000000 := by
  have he : |θ j-θ i| = θ j-θ i := abs_of_nonneg (sub_nonneg.mpr hijθ)
  by_cases h : i ≤ j
  · have h' := rawW_valid hT hB hR hm hθ i j h (by rw [absolute_cos_gap]; exact hD i j hij)
    simpa only [w,if_pos h,he] using h'
  · have hji := (le_of_lt (lt_of_not_ge h))
    have h' := rawW_valid hT hB hR hm hθ j i hji (by rw [absolute_cos_gap]; exact hD j i hij.symm)
    rw [abs_sub_comm (θ i) (θ j),he] at h'
    simpa only [w,if_neg h] using h'

#print axioms A023393M5.w_valid

end
end A023393M5


namespace A023393M5
noncomputable section
open scoped BigOperators
open A023393AngleTick6

def insideIndex {m : ℕ} (start : ℕ) (hb : start+m+2 ≤ 14) (i : Fin (m+2)) : Fin 14 :=
  ⟨start+i.val,by have hi := i.isLt; omega⟩

theorem insideIndex_inj {m start : ℕ} (h : start+m+2 ≤ 14) :
    Function.Injective (insideIndex start h) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg Fin.val he
  change start+i.val = start+j.val at hh
  omega

def uVal (U : List ℤ) {n : ℕ} (i : Fin n) : ℤ := U[i.val]?.getD 0

def zScale (z : ℤ) : ℝ := (z : ℝ)*(Real.pi/1000000)

theorem zScale_add (x y : ℤ) : zScale (x+y) = zScale x+zScale y := by
  unfold zScale
  push_cast
  ring

theorem scaled_sum {n : ℕ} (f : Fin n → ℤ) : (∑ i, zScale (f i)) = zScale (∑ i, f i) := by
  unfold zScale
  rw [← Finset.sum_mul, Int.cast_sum]

theorem assignment_no {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (start n : ℕ) (hidx : start+n+2 ≤ 14) (U V : List ℤ)
    (hW : ∀ i j : Fin (n+2), i≠j →
      uVal U i+uVal V j ≤ (w T B (insideIndex start hidx i) (insideIndex start hidx j) : ℤ))
    (hpos : (1000000:ℤ) < (∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)) :
    False := by
  let f := insideIndex start hidx
  have hf : Function.Injective f := insideIndex_inj hidx
  let W (i j : Fin (n+2)) := w T B (f i) (f j)
  have hsymm (i j : Fin (n+2)) (hij : i ≠ j) : W i j = W j i := by
    have hne := fun h => hij (hf h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [W,w,h.le,not_le.mpr h]
    · simp [W,w,h.le,not_le.mpr h]
  have hsc (i j : Fin (n+2)) (hij : i≠j) :
      zScale (uVal U i) + zScale (uVal V j) ≤ (W i j : ℝ)*Real.pi/1000000 := by
    rw [← zScale_add]
    have hh : (↑(uVal U i+uVal V j):ℝ) ≤ (W i j:ℝ) := by exact_mod_cast hW i j hij
    have hmp := mul_le_mul_of_nonneg_right hh
      (div_nonneg Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 1000000))
    unfold zScale
    calc
      _ ≤ (W i j:ℝ)*(Real.pi/1000000) := hmp
      _ = _ := by ring
  have hd := A023393Assignment.circular_assignment (fun i : Fin (n+2) => θ (f i)) Real.pi
    (fun i => zScale (uVal U i)) (fun i => zScale (uVal V i)) (by
      intro i j hij hmo
      have hne := fun h => hij (hf h)
      have hv := w_valid hT hB hR hm hθ hD (f i) (f j) hne hmo
      change (W i j:ℝ)*Real.pi/1000000 ≤ _ ∧ _ at hv
      refine ⟨(hsc i j hij).trans hv.1,?_⟩
      have hs := hsc j i hij.symm
      rw [hsymm j i hij.symm] at hs
      linarith only [hv.2,hs])
  rw [scaled_sum, scaled_sum, ← zScale_add] at hd
  have hr : (1000000:ℝ) < (↑((∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)):ℝ) :=
    by exact_mod_cast hpos
  have hh := mul_lt_mul_of_pos_right hr
    (div_pos Real.pi_pos (by norm_num : (0:ℝ) < 1000000))
  unfold zScale at hd
  linarith only [hd,hh]

theorem opposite_radial_no {B : Box} {r θ : Fin 14 → ℝ}
    (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hsmall : (B.H 0)^2 + (B.H 1)^2 < 4000000) :
    False := by
  have hg := hD 0 1 (by decide)
  have hc : ((B.H 0:ℝ)^2+(B.H 1:ℝ)^2) < (4000000:ℝ) := by exact_mod_cast hsmall
  have ha : 0 ≤ r 0 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 0)
  have hb : 0 ≤ r 1 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 1)
  have h0 := (hB 0).2
  have h1 := (hB 1).2
  have hh0 := mul_nonneg (sub_nonneg.mpr h0)
    (add_nonneg (ha.trans h0) ha)
  have hh1 := mul_nonneg (sub_nonneg.mpr h1)
    (add_nonneg (hb.trans h1) hb)
  have hsum := add_le_add hg.1 hg.2
  unfold D at hsum
  unfold rad at h0 h1 hh0 hh1
  nlinarith only [hh0,hh1,hc,hsum]

inductive Tree where
  | radial
  | assign (start n : ℕ) (u v : List ℤ)
  | split (index : Fin 14) (pivot : ℕ) (left right : Tree)

def check (T : TickTable) (B : Box) : Tree → Bool
  | .radial => decide ((B.H 0)^2+(B.H 1)^2 < 4000000)
  | .assign start n u v =>
    if h : start+n+2 ≤ 14 then
      decide (∀ i j : Fin (n+2),
        i≠j → uVal u i+uVal v j ≤ (w T B (insideIndex start h i) (insideIndex start h j):ℤ)) &&
      decide ((1000000:ℤ) < (∑ i : Fin (n+2), uVal u i) + (∑ i : Fin (n+2), uVal v i))
    else false
  | .split i p l r => check T (goLeft B i p) l && check T (goRight B i p) r

theorem certificate_sound (T : TickTable) (t : Tree) (hT : tableOK T = true)
    (r θ : Fin 14 → ℝ) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    ∀ B, B.Holds r → check T B t = true → False := by
  induction t with
  | radial =>
    intro B hB hC
    exact opposite_radial_no hB hR hD (of_decide_eq_true hC)
  | assign start n u v =>
    intro B hB hC
    by_cases h : start+n+2≤14
    · rw [check,dif_pos h,Bool.and_eq_true] at hC
      exact assignment_no hT hB hR hm hθ hD start n h u v
        (of_decide_eq_true hC.1) (of_decide_eq_true hC.2)
    · simp only [check,dif_neg h,Bool.false_eq_true] at hC
  | split i p l q hl hq =>
    intro B hB hC
    have hc' : check T (goLeft B i p) l = true ∧ check T (goRight B i p) q = true := by
      simpa only [check,Bool.and_eq_true] using hC
    rcases le_total (r i) (rad p) with h | h
    · exact hl _ (left_holds hB hm i p h) hc'.1
    · exact hq _ (right_holds hB hm i p h) hc'.2

#print axioms A023393M5.certificate_sound

end
end A023393M5

namespace A023393Joint
open A023393AngleTick6

noncomputable def q (a b : ℝ) : ℝ := (a^2+b^2-4)/(2*a*b)

theorem mix_pos {l h u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvsum : u+v=1) : 0 < u*l+v*h := by
  rcases eq_or_lt_of_le hu with he | hp
  · have hv' : v = 1 := by linarith only [he,hvsum]
    rw [← he,hv']
    simpa using hh
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hl) (mul_nonneg hv hh.le)

theorem reciprocal_jensen {l h u v : ℝ} (hl : 0 < l) (hh : 0 < h)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    1/(u*l+v*h) ≤ u/l+v/h := by
  apply (div_le_iff₀ (mix_pos hl hh hu hv hs)).2
  have hE : (u/l+v/h)*(u*l+v*h) = (u+v)^2+u*v*((h-l)^2)/(l*h) := by
    field_simp [hl.ne',hh.ne']
    ring
  rw [hE,hs]
  have hn : 0 ≤ u*v*((h-l)^2)/(l*h) :=
    div_nonneg (mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)) (mul_nonneg hl.le hh.le)
  nlinarith only [hn]

theorem q_decomp {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    q a b = a/(2*b) + ((b^2-4)/(2*b))*(1/a) := by
  unfold q
  field_simp [ha,hb]
  ring

theorem q_jensen {l h H u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hH : 2≤H)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    q (u*l+v*h) H ≤ u*q l H+v*q h H := by
  have hb : 0 < H := (by norm_num : (0:ℝ)<2).trans_le hH
  rw [q_decomp (mix_pos hl hh hu hv hs).ne' hb.ne',
      q_decomp hl.ne' hb.ne',q_decomp hh.ne' hb.ne']
  have hc : 0 ≤ (H^2-4)/(2*H) := div_nonneg (by nlinarith only [hH]) (by positivity)
  have hr := mul_le_mul_of_nonneg_left (reciprocal_jensen hl hh hu hv hs) hc
  have he : u/l + v/h = u*(1/l)+v*(1/h) := by ring
  rw [he] at hr
  have hlin : (u*l+v*h)/(2*H) = u*(l/(2*H))+v*(h/(2*H)) := by ring
  rw [hlin]
  nlinarith only [hr]

theorem q_le_cos_from_chord {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : D a b (Real.cos t)≤4) : q a b ≤ Real.cos t := by
  apply (div_le_iff₀ (by positivity : 0 < 2*a*b)).2
  unfold D at h
  nlinarith only [h]

theorem cos_le_q_from_chord {a b H δ : ℝ} (ha : 0 < a) (hab : a≤b) (hH : b≤H)
    (hd : 4≤D a b (Real.cos δ)) : Real.cos δ≤q a H := by
  have hh := hd.trans (increase_larger ha.le hab hH (Real.cos_le_one δ))
  change Real.cos δ ≤ (a^2+H^2-4)/(2*a*H)
  apply (le_div_iff₀ (by have hp := ha.trans_le (hab.trans hH); positivity : 0 < 2*a*H)).2
  unfold D at hh
  nlinarith only [hh]

/-- A fixed affine interpolation in the radius gives an affine lower bound on a directed angle gap. -/
theorem affine_gap {l h b H δ x y u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hH : 2≤H)
    (hu : 0≤u) (hv : 0≤v) (hs : u+v=1) (hab : u*l+v*h≤b) (hbH : b≤H)
    (hx : x ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy : y ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi)
    (h0 : D l H (Real.cos x)≤4) (h1 : D h H (Real.cos y)≤4)
    (hD : 4≤D (u*l+v*h) b (Real.cos δ)) : u*x+v*y≤δ := by
  have ha := mix_pos hl hh hu hv hs
  have hb : 0 < H := (by norm_num : (0:ℝ)<2).trans_le hH
  have hsC := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx.1,hx.2⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hy.1,hy.2⟩) hu hv hs
  have hs' : u*Real.cos x+v*Real.cos y ≤ Real.cos (u*x+v*y) := by
    simpa only [smul_eq_mul] using hsC
  have hQ : Real.cos δ ≤ Real.cos (u*x+v*y) := calc
    _ ≤ q (u*l+v*h) H := cos_le_q_from_chord ha hab hbH hD
    _ ≤ _ := q_jensen hl hh hH hu hv hs
    _ ≤ u*Real.cos x+v*Real.cos y := add_le_add
      (mul_le_mul_of_nonneg_left (q_le_cos_from_chord hl hb h0) hu)
      (mul_le_mul_of_nonneg_left (q_le_cos_from_chord hh hb h1) hv)
    _ ≤ _ := hs'
  by_contra! hbad
  have hxU := mul_nonneg hu (sub_nonneg.mpr hx.2)
  have hyU := mul_nonneg hv (sub_nonneg.mpr hy.2)
  have hE : u*(Real.pi/2)+v*(Real.pi/2)=Real.pi/2 := by
    calc
      _ = (u+v)*(Real.pi/2) := by ring
      _ = _ := by rw [hs,one_mul]
  have hC : u*x+v*y≤Real.pi := by linarith only [hxU,hyU,hE,Real.pi_pos]
  exact (not_lt_of_ge hQ) (Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hC hbad)

theorem two_neighbors_shared_radius {l h b c H J δ ε x₀ x₁ y₀ y₁ u v : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hH : 2≤H) (hJ : 2≤J)
    (hu : 0≤u) (hv : 0≤v) (hs : u+v=1)
    (hab : u*l+v*h≤b) (hac : u*l+v*h≤c) (hb : b≤H) (hc : c≤J)
    (hx₀ : x₀ ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hx₁ : x₁ ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hy₀ : y₀ ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy₁ : y₁ ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi) (hε : ε ∈ Set.Icc (0:ℝ) Real.pi)
    (h0 : D l H (Real.cos x₀)≤4) (h1 : D h H (Real.cos x₁)≤4)
    (h2 : D l J (Real.cos y₀)≤4) (h3 : D h J (Real.cos y₁)≤4)
    (hg : 4≤D (u*l+v*h) b (Real.cos δ)) (hq : 4≤D (u*l+v*h) c (Real.cos ε)) :
    min (x₀+y₀) (x₁+y₁) ≤ δ+ε := by
  have x := affine_gap hl hh hH hu hv hs hab hb hx₀ hx₁ hδ h0 h1 hg
  have y := affine_gap hl hh hJ hu hv hs hac hc hy₀ hy₁ hε h2 h3 hq
  have hL := mul_le_mul_of_nonneg_left (min_le_left (x₀+y₀) (x₁+y₁)) hu
  have hR := mul_le_mul_of_nonneg_left (min_le_right (x₀+y₀) (x₁+y₁)) hv
  have he : u * min (x₀+y₀) (x₁+y₁) + v * min (x₀+y₀) (x₁+y₁) =
      min (x₀+y₀) (x₁+y₁) := by
    rw [← add_mul,hs,one_mul]
  nlinarith only [x,y,hL,hR,he]

#print axioms A023393Joint.reciprocal_jensen
#print axioms A023393Joint.q_jensen
#print axioms A023393Joint.affine_gap
#print axioms A023393Joint.two_neighbors_shared_radius
end A023393Joint

namespace A023393Joint
open A023393AngleTick6 A023393M5

def jointExampleTable : TickTable :=
  .node ⟨3430,3615,182505⟩
    (.node ⟨3120,5013,52003⟩ (.node ⟨3120,3615,186310⟩ .empty .empty) .empty)
    (.node ⟨3430,5013,94172⟩ .empty .empty)

theorem jointExample_checked : tableOK jointExampleTable = true := by decide

noncomputable def tick (k : ℕ) : ℝ := (k:ℝ)*Real.pi/1000000
theorem half_tick {k : ℕ} (hk : k≤500000) : tick k ∈ Set.Icc (0:ℝ) (Real.pi/2) := by
  have hK : (k:ℝ) ≤ 500000 := by exact_mod_cast hk
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  · unfold tick
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) Real.pi_pos.le]

theorem ticket {T : TickTable} {a b k : ℕ} (hT : tableOK T = true)
    (hk : 0 < k) (hp : k ≤ look T a b) :
    D (rad a) (rad b) (Real.cos (tick k))≤4 := by
  have hs := (read_bound hT hk hp).2
  have hγ := tick_cosine k
  have h0 : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have h1 : 0 ≤ rad b := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hc := mul_nonneg (mul_nonneg h0 h1) (sub_nonneg.mpr hγ)
  unfold D tick at *
  nlinarith only [hs,hc]

theorem joint_example_bridge {a b c δ ε : ℝ}
    (ha : rad 3120≤a ∧ a≤rad 3430)
    (hab : a≤b) (hac : a≤c) (hb : b≤rad 3615) (hc : c≤rad 5013)
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi) (hε : ε ∈ Set.Icc (0:ℝ) Real.pi)
    (hx : 4≤D a b (Real.cos δ)) (hy : 4≤D a c (Real.cos ε)) :
    tick 238313 ≤ δ+ε := by
  let v := (a-(3.12:ℝ))/(0.31:ℝ)
  let u := 1-v
  have ha' : (3.12:ℝ)≤a ∧ a≤(3.43:ℝ) := by norm_num [rad] at ha ⊢; exact ha
  have hv : 0≤v := div_nonneg (sub_nonneg.mpr ha'.1) (by norm_num)
  have hu : 0≤u := by
    exact sub_nonneg.mpr ((div_le_one₀ (by norm_num : (0:ℝ) < 0.31)).mpr (by linarith only [ha'.2]))
  have hs : u+v=1 := by dsimp only [u]; ring
  have mix : u*rad 3120+v*rad 3430=a := by
    dsimp only [u,v]
    norm_num [rad]
    ring
  have hR := two_neighbors_shared_radius (l:=rad 3120) (h:=rad 3430) (H:=rad 3615) (J:=rad 5013)
    (x₀:=tick 186310) (x₁:=tick 182505) (y₀:=tick 52003) (y₁:=tick 94172) (u:=u) (v:=v)
    (by norm_num [rad]) (by norm_num [rad]) (by norm_num [rad]) (by norm_num [rad])
    hu hv hs (by rwa [mix]) (by rwa [mix]) hb hc
    (half_tick (by decide)) (half_tick (by decide)) (half_tick (by decide)) (half_tick (by decide)) hδ hε
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (by rwa [mix]) (by rwa [mix])
  apply le_trans _ hR
  apply le_min
  · norm_num [tick]
    ring_nf
    norm_num
  · unfold tick
    norm_num
    nlinarith only [Real.pi_pos]

theorem joint_example_beats_separable :
    tick 182505 + tick 52003 < tick 238313 := by
  unfold tick
  norm_num
  nlinarith only [Real.pi_pos]

#print axioms A023393Joint.jointExample_checked
#print axioms A023393Joint.joint_example_bridge
#print axioms A023393Joint.joint_example_beats_separable
end A023393Joint

namespace A023393Joint
open A023393AngleTick6

theorem interval_mix {l h x : ℝ} (hx : l≤x ∧ x≤h) :
    ∃ u v : ℝ, 0≤u ∧ 0≤v ∧ u+v=1 ∧ u*l+v*h=x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hE | hE
  · have he : x=l := le_antisymm (hx.2.trans_eq hE.symm) hx.1
    refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_⟩
    simp [he]
  · let v := (x-l)/(h-l)
    have hp : 0 < h-l := sub_pos.mpr hE
    have hv : 0≤v := div_nonneg (sub_nonneg.mpr hx.1) hp.le
    have hu : 0≤1-v := sub_nonneg.mpr ((div_le_one₀ hp).mpr (sub_le_sub_right hx.2 l))
    refine ⟨1-v,v,hu,hv,by ring,?_⟩
    have hh : v*(h-l)=x-l := div_mul_cancel₀ _ hp.ne'
    calc
      _ = l+v*(h-l) := by ring
      _ = x := by rw [hh]; ring

theorem q_swap (a b : ℝ) : q a b=q b a := by
  unfold q
  rw [show a^2+b^2-4=b^2+a^2-4 by ring,show 2*a*b=2*b*a by ring]

theorem q_other_radius {a L H b g : ℝ}
    (ha : 2≤a) (hL : 0<L) (hH : 0<H) (hb : L≤b ∧ b≤H)
    (h0 : q a L≤g) (h1 : q a H≤g) : q a b≤g := by
  obtain ⟨u,v,hu,hv,hs,hm⟩ := interval_mix hb
  rw [q_swap a b,← hm]
  calc
    _ ≤ u*q L a+v*q H a := q_jensen hL hH ha hu hv hs
    _ = u*q a L+v*q a H := by rw [q_swap L a,q_swap H a]
    _ ≤ u*g+v*g := add_le_add (mul_le_mul_of_nonneg_left h0 hu) (mul_le_mul_of_nonneg_left h1 hv)
    _ = g := by rw [← add_mul,hs,one_mul]

/-- Unlike affine_gap, no hypothesis compares the two actual radii. -/
theorem affine_gap_unordered {l h L H b δ x y u v : ℝ}
    (hl : 2≤l) (hh : 2≤h) (hL2 : 2≤L) (hH : 0<H) (hb : L≤b ∧ b≤H)
    (hu : 0≤u) (hv : 0≤v) (hs : u+v=1)
    (hx : x ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy : y ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : 0≤δ)
    (h00 : D l L (Real.cos x)≤4) (h01 : D l H (Real.cos x)≤4)
    (h10 : D h L (Real.cos y)≤4) (h11 : D h H (Real.cos y)≤4)
    (hD : 4≤D (u*l+v*h) b (Real.cos δ)) : u*x+v*y≤δ := by
  have hL : 0<L := (by norm_num : (0:ℝ)<2).trans_le hL2
  have hl0 : 0 < l := (by norm_num : (0:ℝ)<2).trans_le hl
  have hh0 : 0 < h := (by norm_num : (0:ℝ)<2).trans_le hh
  have hb0 : 0 < b := hL.trans_le hb.1
  have hmix := mix_pos hl0 hh0 hu hv hs
  have hcos : Real.cos δ ≤ q (u*l+v*h) b := by
    unfold q
    apply (le_div_iff₀ (by positivity : 0 < 2*(u*l+v*h)*b)).2
    unfold D at hD
    nlinarith only [hD]
  have hr : 2≤b := hL2.trans hb.1
  have hx' := q_other_radius hl hL hH hb (q_le_cos_from_chord hl0 hL h00) (q_le_cos_from_chord hl0 hH h01)
  have hy' := q_other_radius hh hL hH hb (q_le_cos_from_chord hh0 hL h10) (q_le_cos_from_chord hh0 hH h11)
  have hsC := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx.1,hx.2⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hy.1,hy.2⟩) hu hv hs
  have hs' : u*Real.cos x+v*Real.cos y ≤ Real.cos (u*x+v*y) := by
    simpa only [smul_eq_mul] using hsC
  have hQ : Real.cos δ ≤ Real.cos (u*x+v*y) := calc
    _ ≤ q (u*l+v*h) b := hcos
    _ ≤ _ := q_jensen hl0 hh0 hr hu hv hs
    _ ≤ u*Real.cos x+v*Real.cos y := add_le_add
      (mul_le_mul_of_nonneg_left hx' hu)
      (mul_le_mul_of_nonneg_left hy' hv)
    _ ≤ _ := hs'
  by_contra! hbad
  have hxU := mul_nonneg hu (sub_nonneg.mpr hx.2)
  have hyU := mul_nonneg hv (sub_nonneg.mpr hy.2)
  have hE : u*(Real.pi/2)+v*(Real.pi/2)=Real.pi/2 := by
    calc
      _ = (u+v)*(Real.pi/2) := by ring
      _ = _ := by rw [hs,one_mul]
  have hC : u*x+v*y≤Real.pi := by linarith only [hxU,hyU,hE,Real.pi_pos]
  exact (not_lt_of_ge hQ) (Real.cos_lt_cos_of_nonneg_of_le_pi hδ hC hbad)

#print axioms A023393Joint.interval_mix
#print axioms A023393Joint.q_other_radius
#print axioms A023393Joint.affine_gap_unordered
end A023393Joint

namespace A023393Monge
noncomputable section
open A023393Joint

def phi (u : ℝ) : ℝ := u/Real.sqrt (1-u^2)
def U (a b : ℝ) : ℝ := (b^2-a^2-4)/(4*a)
def angle (a b : ℝ) : ℝ := Real.arccos (q a b)

theorem pos_radical {u : ℝ} (h0 : -1<u) (h1 : u<1) : 0 < 1-u^2 := by
  have hm := mul_pos (sub_pos.mpr h1) (show 0 < 1+u by linarith only [h0])
  nlinarith only [hm]

theorem phi_nonneg_monotone {a b : ℝ} (ha : 0≤a) (h : a≤b) (hb : b<1) :
    phi a≤phi b := by
  have hb0 := ha.trans h
  have ht : a^2≤b^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb0 ha)]
  have hp : 0<Real.sqrt (1-b^2) := Real.sqrt_pos.2 (pos_radical (by linarith only [hb0]) hb)
  unfold phi
  calc
    _ ≤ a/Real.sqrt (1-b^2) := div_le_div_of_nonneg_left ha hp (Real.sqrt_le_sqrt (by linarith only [ht]))
    _ ≤ _ := div_le_div_of_nonneg_right h hp.le

theorem phi_odd (x : ℝ) : phi (-x) = -phi x := by
  simp [phi,neg_div]

theorem phi_mono {a b : ℝ} (ha : -1<a) (hab : a≤b) (hb : b<1) : phi a≤phi b := by
  by_cases hz : 0≤a
  · exact phi_nonneg_monotone hz hab hb
  · by_cases hw : b≤0
    · have hh := phi_nonneg_monotone (neg_nonneg.mpr hw) (neg_le_neg hab) (by linarith only [ha])
      rw [phi_odd,phi_odd] at hh
      linarith only [hh]
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) (Real.sqrt_nonneg _)).trans
        (div_nonneg (le_of_not_ge hw) (Real.sqrt_nonneg _))

theorem q_domain {a b : ℝ} (ha : 0<a) (hb : 0<b) (hs : 2<a+b)
    (h₁ : a-b<2) (h₂ : b-a<2) : -1<q a b ∧ q a b<1 := by
  have hh : 0 < 2*a*b := by positivity
  unfold q
  constructor
  · apply (lt_div_iff₀ hh).2
    have hd := mul_pos (sub_pos.mpr hs) (show 0<a+b+2 by positivity)
    nlinarith only [hd]
  · apply (div_lt_iff₀ hh).2
    have hd := mul_pos (sub_pos.mpr h₁) (show 0<2+(a-b) by linarith only [h₂])
    nlinarith only [hd]

theorem U_domain {a b : ℝ} (ha : 0<a) (hb : 0<b) (hs : 2<a+b)
    (h₁ : a-b<2) (h₂ : b-a<2) : -1<U a b ∧ U a b<1 := by
  have hh : 0 < 4*a := by positivity
  unfold U
  constructor
  · apply (lt_div_iff₀ hh).2
    have hp := mul_pos (show 0<b+(a-2) by linarith only [hs])
      (show 0<b-(a-2) by linarith only [h₁])
    nlinarith only [hp]
  · apply (div_lt_iff₀ hh).2
    have hp := mul_pos (show 0<(a+2)+b by positivity)
      (show 0<(a+2)-b by linarith only [h₂])
    nlinarith only [hp]

theorem q_hasDerivAt (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    HasDerivAt (fun x => q x b) ((a^2+4-b^2)/(2*a^2*b)) a := by
  have hN : HasDerivAt (fun x : ℝ => x^2+b^2-4) (2*a) a := by
    simpa [id,Pi.pow_apply] using (((hasDerivAt_id a).pow 2).add_const (b^2)).sub_const 4
  have hD : HasDerivAt (fun x : ℝ => 2*x*b) (2*b) a := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id a).const_mul 2).mul_const b
  have he : ((2*a)*(2*a*b)-(a^2+b^2-4)*(2*b))/(2*a*b)^2 =
      (a^2+4-b^2)/(2*a^2*b) := by
    field_simp [ha.ne',hb.ne']
    ring
  have h := hN.div hD (by change 2*a*b≠0; positivity)
  change HasDerivAt _ (((2*a)*(2*a*b)-(a^2+b^2-4)*(2*b))/(2*a*b)^2) a at h
  rw [he] at h
  exact h

theorem deriv_angle {a b : ℝ} (ha : 0<a) (hb : 0<b) (hs : 2<a+b)
    (h₁ : a-b<2) (h₂ : b-a<2) :
    HasDerivAt (fun x => angle x b) (phi (U a b)/a) a := by
  have hq := q_domain ha hb hs h₁ h₂
  have hu := U_domain ha hb hs h₁ h₂
  have hroot : Real.sqrt (1-(q a b)^2) = (2/b)*Real.sqrt (1-(U a b)^2) := by
    have he : 1-(q a b)^2 = ((2/b)^2)*(1-(U a b)^2) := by
      unfold q U
      field_simp [ha.ne',hb.ne']
      ring
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
      abs_of_nonneg (div_nonneg (by norm_num) hb.le)]
  have hp : Real.sqrt (1-(U a b)^2) ≠ 0 :=
    (Real.sqrt_pos.2 (pos_radical hu.1 hu.2)).ne'
  have hr := (Real.hasDerivAt_arccos hq.1.ne' hq.2.ne).comp a (q_hasDerivAt a b ha hb)
  have he : (-(1 / Real.sqrt (1-(q a b)^2)))*((a^2+4-b^2)/(2*a^2*b)) = phi (U a b)/a := by
    rw [hroot]
    unfold phi U
    field_simp [ha.ne',hb.ne',hp]
    ring
  rw [he] at hr
  exact hr

theorem derby_monotone {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hbc : b≤c)
    (hbs : 2<a+b) (hb₁ : a-b<2) (hb₂ : b-a<2) (hc₂ : c-a<2) :
    phi (U a b)/a≤phi (U a c)/a := by
  have hu := U_domain ha hb hbs hb₁ hb₂
  have hc : 0<c := hb.trans_le hbc
  have hUc := U_domain ha hc (by linarith only [hbs,hbc])
    ((sub_le_sub_left hbc a).trans_lt hb₁) hc₂
  have hd : U a b≤U a c := by
    unfold U
    have hsq : b^2≤c^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hbc) (add_nonneg hb.le hc.le)]
    exact div_le_div_of_nonneg_right (by linarith only [hsq]) (by positivity)
  exact div_le_div_of_nonneg_right (phi_mono hu.1 hd hUc.2) ha.le

#print axioms A023393Monge.phi_mono
#print axioms A023393Monge.q_hasDerivAt
#print axioms A023393Monge.deriv_angle
#print axioms A023393Monge.derby_monotone
end
end A023393Monge

namespace A023393Monge
noncomputable section
open A023393Joint

theorem angle_continuousOn (l h b : ℝ) (hl : 0<l) (hb : 0<b) :
    ContinuousOn (fun x => angle x b) (Set.Icc l h) := by
  unfold angle q
  apply Real.continuous_arccos.comp_continuousOn
  apply ContinuousOn.div
  · exact (((continuous_id.pow 2).add continuous_const).sub continuous_const).continuousOn
  · exact ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  · intro x hx
    have hp : 0<x := hl.trans_le hx.1
    positivity

/-- Positive mixed differences of the chord-angle cost, without taking a second
derivative of arccos. The closed rectangle may touch the endpoint x+y=2. -/
theorem angle_monge {l h b c : ℝ} (hl : 1≤l) (hb : 1≤b)
    (hlh : l≤h) (hbc : b≤c) (h₁ : h-b<2) (h₂ : c-l<2) :
    angle l c + angle h b ≤ angle l b + angle h c := by
  let f (x : ℝ) := angle x c-angle x b
  have hx0 : 0<l := (by norm_num : (0:ℝ)<1).trans_le hl
  have hb0 : 0<b := (by norm_num : (0:ℝ)<1).trans_le hb
  have hc0 : 0<c := hb0.trans_le hbc
  have hcont : ContinuousOn f (Set.Icc l h) := (angle_continuousOn l h c hx0 hc0).sub
    (angle_continuousOn l h b hx0 hb0)
  have derivs (x : ℝ) (hx : x ∈ interior (Set.Icc l h)) :
      HasDerivAt f (phi (U x c)/x-phi (U x b)/x) x ∧
        phi (U x b)/x≤phi (U x c)/x := by
    rw [interior_Icc] at hx
    have hxp := hx0.trans hx.1
    have hbs : 2 < x+b := by linarith only [hl,hb,hx.1]
    have hcs : 2 < x+c := by linarith only [hbs,hbc]
    have hb₁ : x-b<2 := by linarith only [hx.2,h₁]
    have hb₂ : b-x<2 := by linarith only [hx.1,h₂,hbc]
    have hc₁ : x-c<2 := by linarith only [hbc,hb₁]
    have hc₂ : c-x<2 := by linarith only [hx.1,h₂]
    exact ⟨(deriv_angle hxp hc0 hcs hc₁ hc₂).sub (deriv_angle hxp hb0 hbs hb₁ hb₂),
      derby_monotone hxp hb0 hbc hbs hb₁ hb₂ hc₂⟩
  have hmon := monotoneOn_of_deriv_nonneg (convex_Icc l h) hcont
    (fun x hx => (derivs x hx).1.differentiableAt.differentiableWithinAt)
    (by
      intro x hx
      rw [(derivs x hx).1.deriv]
      exact sub_nonneg.mpr (derivs x hx).2)
  have hf := hmon ⟨le_rfl,hlh⟩ ⟨hlh,le_rfl⟩ hlh
  change angle l c-angle l b≤angle h c-angle h b at hf
  linarith only [hf]

theorem arccos_gap {a b x y : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0≤x) (hy : y≤Real.pi)
    (hxy : x≤y) (hD : 4≤A023393AngleTick6.D a b (Real.cos (y-x)) ∧
      4≤A023393AngleTick6.D a b (-Real.cos (y-x))) :
    angle a b≤y-x ∧ angle a b≤Real.pi-(y-x) := by
  have pair (c : ℝ) (hd : 4≤A023393AngleTick6.D a b c) : c≤q a b := by
    unfold q
    apply (le_div_iff₀ (by positivity : 0<2*a*b)).2
    unfold A023393AngleTick6.D at hd
    nlinarith only [hd]
  have h0 : 0≤y-x := sub_nonneg.mpr hxy
  have hπ : y-x≤Real.pi := by linarith only [hx,hy]
  constructor
  · unfold angle
    simpa only [Real.arccos_cos h0 hπ] using Real.arccos_le_arccos (pair _ hD.1)
  · have h1 : 0≤Real.pi-(y-x) := sub_nonneg.mpr hπ
    have h2 : Real.pi-(y-x)≤Real.pi := by linarith only [h0]
    have hc : Real.cos (Real.pi-(y-x)) ≤ q a b := by rw [Real.cos_pi_sub]; exact pair _ hD.2
    unfold angle
    simpa only [Real.arccos_cos h1 h2] using Real.arccos_le_arccos hc

#print axioms A023393Monge.angle_monge
#print axioms A023393Monge.arccos_gap
end
end A023393Monge

namespace A023393Monge
noncomputable section
open scoped BigOperators

/-- Monge costs have a reverse-matching dual, obtained by integrating one
slope per successive column. No particular order of actual angles is assumed. -/
def Super (n : ℕ) (A : Fin (n+1) → Fin (n+1) → ℝ) : Prop :=
  ∀ i i' j j', i ≤ i' → j ≤ j' → A i j + A i' j'  ≥  A i j' + A i' j

def ruler (n k : ℕ) : Fin (n+1) := ⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩

def stepCol {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ) (k : ℕ) : ℝ :=
  let r := ruler n (n-k)
  A r (ruler n (k+1)) - A r (ruler n k)

def V {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, stepCol A k

def F {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1)) (j : ℕ) : ℝ :=
  A i (ruler n j) - V A j

theorem successive (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b)
    (step : ∀ k, a ≤ k → k<b → f k ≤ f (k+1)) : f a ≤ f b := by
  have walk (d : ℕ) (hd : a+d ≤ b) : f a ≤ f (a+d) := by
    induction d with
    | zero => exact (by simp : f a≤f (a+0))
    | succ d ih =>
      have hi := ih (by omega)
      have hs := step (a+d) (by omega) (by omega)
      exact hi.trans hs
  have he : a+(b-a)=b := Nat.add_sub_of_le h
  simpa only [he] using walk (b-a) he.le

theorem F_step_up {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : Super n A) (i : Fin (n+1)) (k : ℕ) (hk : n-i.val ≤ k) :
    F A i k ≤ F A i (k+1) := by
  have h1 : ruler n (n-k) ≤ i := by
    change min (n-k) n  ≤  i.val
    omega
  have h2 : ruler n k ≤ ruler n (k+1) := by
    change min k n ≤ min (k+1) n
    omega
  have hh := hA (ruler n (n-k)) i (ruler n k) (ruler n (k+1)) h1 h2
  simp only [F,V,Finset.sum_range_succ,stepCol]
  linarith only [hh]

theorem F_step_down {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : Super n A) (i : Fin (n+1)) (k : ℕ) (hk : k<n-i.val) :
    F A i (k+1) ≤ F A i k := by
  have h1 : i ≤ ruler n (n-k) := by
    change i.val ≤ min (n-k) n
    omega
  have h2 : ruler n k ≤ ruler n (k+1) := by
    change min k n ≤ min (k+1) n
    omega
  have hh := hA i (ruler n (n-k)) (ruler n k) (ruler n (k+1)) h1 h2
  simp only [F,V,Finset.sum_range_succ,stepCol]
  linarith only [hh]

theorem F_min_reverse {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : Super n A) (i j : Fin (n+1)) : F A i (n-i.val) ≤ F A i j.val := by
  rcases le_total (n-i.val) j.val with h | h
  · exact successive (F A i) h (fun k hk _ => F_step_up hA i k hk)
  · have hh := successive (fun t => - F A i t) h
      (fun k _ hk => neg_le_neg (F_step_down hA i k hk))
    exact neg_le_neg_iff.mp hh

theorem ruler_at_fin {n : ℕ} (i : Fin (n+1)) : ruler n i.val=i := by
  apply Fin.ext
  change min i.val n=i.val
  omega

theorem ruler_at_rev {n : ℕ} (i : Fin (n+1)) : ruler n (n-i.val)=Fin.rev i := by
  apply Fin.ext
  simp only [ruler,Fin.val_rev]
  omega

theorem reverse_dual_exists {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : Super n A) :
    ∃ u v : Fin (n+1) → ℝ,
      (∀ i j, u i+v j ≤ A i j) ∧
      (∑ i, u i) + (∑ i, v i) = ∑ i, A i (Fin.rev i) := by
  let v (j : Fin (n+1)) : ℝ := V A j.val
  let u (i : Fin (n+1)) : ℝ := A i (Fin.rev i)-v (Fin.rev i)
  refine ⟨u,v,?_,?_⟩
  · intro i j
    have h := F_min_reverse hA i j
    simp only [F,ruler_at_rev,ruler_at_fin] at h
    have hrv : (Fin.rev i).val=n-i.val := by simp
    change A i (Fin.rev i) - V A (Fin.rev i).val + V A j.val  ≤  A i j
    rw [hrv]
    linarith only [h]
  · have hperm : (∑ i, v (Fin.rev i)) = ∑ i, v i := by
      exact Equiv.sum_comp Fin.revPerm v
    unfold u
    rw [Finset.sum_sub_distrib,hperm,sub_add_cancel]

#print axioms A023393Monge.reverse_dual_exists
end
end A023393Monge

namespace A023393Monge
noncomputable section
open scoped BigOperators
open A023393Joint A023393AngleTick6

theorem angle_swap (a b : ℝ) : angle a b=angle b a := by unfold angle; rw [q_swap]

/-- Under a spread strictly below two, the exact sum of reverse-paired costs
cannot exceed the projective circumference, whatever the order of actual angles. -/
theorem reverse_gap_bound {n : ℕ} (r θ : Fin (n+2) → ℝ)
    (hm : Monotone r) (hr : ∀ i, 1≤r i)
    (hs : ∀ i j, r i-r j<2)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤D (r i) (r j) (-Real.cos (θ j-θ i))) :
    (∑ i, angle (r i) (r (Fin.rev i)))≤Real.pi := by
  have hA : Super (n+1) (fun i j => angle (r i) (r j)) := by
    intro i i' j j' hi hj
    exact angle_monge (hr i) (hr j) (hm hi) (hm hj) (hs i' j) (hs j' i)
  obtain ⟨u,v,hW,hSum⟩ := reverse_dual_exists hA
  rw [← hSum]
  apply A023393Assignment.circular_assignment θ Real.pi u v
  intro i j hne ho
  have h0 : (0:ℝ)<1 := by norm_num
  have h := arccos_gap (h0.trans_le (hr i)) (h0.trans_le (hr j)) (hθ i).1 (hθ j).2 ho (hD i j hne)
  exact ⟨(hW i j).trans h.1,(hW j i).trans (by simpa only [angle_swap (r j) (r i)] using h.2)⟩

theorem angle_table_endpoint {A B H a b : ℝ} {k : ℕ}
    (ha : 0<a) (hab : a≤b) (hb : b≤H) (hBox : A≤a ∧ a≤B)
    (hk : k≤1000000) (h0 : D A H (gamma k)≤4) (h1 : D B H (gamma k)≤4) :
    (k:ℝ)*Real.pi/1000000 ≤ angle a b := by
  let x := (k:ℝ)*Real.pi/1000000
  have hx : 0≤x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hk' : (k:ℝ)≤1000000 := by exact_mod_cast hk
  have hπ : x≤Real.pi := by
    dsimp only [x]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le]
  have hh := (increase_larger ha.le hab hb (gamma_le_one k)).trans (radial_endpoints hBox h0 h1)
  have hg := mul_nonneg (mul_nonneg ha.le (ha.le.trans hab)) (sub_nonneg.mpr (tick_cosine k))
  have hD : D a b (Real.cos x)≤4 := by unfold D x at *; nlinarith only [hh,hg]
  have hc := q_le_cos_from_chord ha (ha.trans_le hab) hD
  have hs := Real.arccos_le_arccos hc
  unfold angle
  rwa [Real.arccos_cos hx hπ] at hs

#print axioms A023393Monge.reverse_gap_bound
#print axioms A023393Monge.angle_table_endpoint
end
end A023393Monge

namespace A023393Monge
noncomputable section
open scoped BigOperators
open A023393Joint A023393AngleTick6

theorem angle_zero_of_diff {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : 2≤b-a) :
    angle a b=0 := by
  apply Real.arccos_of_one_le
  unfold q
  apply (le_div_iff₀ (by positivity : 0<2*a*b)).2
  have hp := mul_nonneg (sub_nonneg.mpr h) (show 0≤b-a+2 by linarith only [h])
  nlinarith only [hp]

theorem reverse_gap_any {m : ℕ} (r θ : Fin m → ℝ)
    (hm : Monotone r) (hr : ∀ i, 1≤r i)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤D (r i) (r j) (-Real.cos (θ j-θ i))) :
    (∑ i, angle (r i) (r (Fin.rev i)))≤Real.pi := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [Real.pi_pos.le]
    | succ m =>
      cases m with
      | zero =>
        rw [Fin.sum_univ_one]
        exact Real.arccos_le_pi _
      | succ n =>
        by_cases h : r (Fin.last (n+1)) - r 0<2
        · apply reverse_gap_bound r θ hm hr _ hθ hD
          intro i j
          calc
            _ ≤ r (Fin.last (n+1)) - r 0 := sub_le_sub (hm (Fin.le_last _)) (hm (Fin.zero_le _))
            _ < 2 := h
        · let e (i : Fin n) : Fin (n+2) := i.castSucc.succ
          have hv (i : Fin n) : Fin.rev (e i)=e (Fin.rev i) := by
            apply Fin.ext
            simp only [e,Fin.val_succ,Fin.val_castSucc,Fin.val_rev]
            omega
          have hmono : Monotone e := by
            intro i j hij
            exact Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hij)
          have he : Function.Injective e := by
            intro i j h'
            have hg := congrArg Fin.val h'
            change i.val+1=j.val+1 at hg
            exact Fin.ext (by omega)
          have hD' (i j : Fin n) (hij : i≠j) :
              4≤D (r (e i)) (r (e j)) (Real.cos (θ (e j)-θ (e i))) ∧
              4≤D (r (e i)) (r (e j)) (-Real.cos (θ (e j)-θ (e i))) :=
            hD (e i) (e j) (fun h => hij (he h))
          have hp : (0:ℝ)<1 := by norm_num
          have h0 : angle (r 0) (r (Fin.last (n+1)))=0 :=
            angle_zero_of_diff (hp.trans_le (hr _)) (hp.trans_le (hr _)) (le_of_not_gt h)
          have h1 : angle (r (Fin.last (n+1))) (r 0)=0 := by rw [angle_swap,h0]
          have hmid := ih n (by omega : n<n+2) (r ∘ e) (θ ∘ e)
            (hm.comp hmono) (fun i => hr (e i)) (fun i => hθ (e i)) hD'
          rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
          simpa only [Fin.rev_zero,Fin.rev_last,Fin.succ_last,Function.comp_apply,e,hv,
            h0,h1,add_zero,zero_add] using hmid

#print axioms A023393Monge.reverse_gap_any
end
end A023393Monge

namespace A023393Weight
noncomputable section
open scoped BigOperators
open A023393Joint A023393Monge A023393AngleTick6 A023393M5

theorem plain_circumference {n : ℕ} (t v : Fin n → ℝ)
    (hV : ∀ i, v i≤Real.pi)
    (hP : ∀ i j, i≠j → t i≤t j →
      v i/2+v j/2≤t j-t i ∧ v j/2+v i/2≤Real.pi-(t j-t i)) :
    (∑ i, v i)≤Real.pi := by
  cases n with
  | zero => simp [Real.pi_pos.le]
  | succ n =>
    cases n with
    | zero =>
      rw [Fin.sum_univ_one]
      exact hV 0
    | succ k =>
      have h := A023393Assignment.circular_assignment t Real.pi (fun i => v i/2) (fun i => v i/2) hP
      rw [← Finset.sum_add_distrib] at h
      simpa only [add_halves] using h

theorem filtered_circumference {m : ℕ} (θ w : Fin m → ℝ)
    (hw : ∀ i, 0≤w i ∧ w i≤Real.pi)
    (hG : ∀ i j, i≠j → 0<w i → 0<w j → θ i≤θ j →
      w i/2+w j/2≤θ j-θ i ∧ w j/2+w i/2≤Real.pi-(θ j-θ i)) :
    (∑ i, w i)≤Real.pi := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i => 0<w i
  have hpos (i : ↑S) : 0<w i.val := (Finset.mem_filter.mp i.property).2
  have hsum : (∑ i, w i) = (∑ i ∈ S, w i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0<w i
    · simp [h]
    · have h0 : w i=0 := le_antisymm (le_of_not_gt h) (hw i).1
      simp [h0]
  rw [hsum,← Finset.sum_attach,Finset.attach_eq_univ]
  let n := Fintype.card (↑S)
  let e : Fin n ≃ ↑S := (Fintype.equivFin (↑S)).symm
  rw [← e.sum_comp (fun i : ↑S => w i.val)]
  apply plain_circumference (fun i => θ (e i).val) _ (fun i => (hw (e i).val).2)
  intro i j hne hle
  apply hG _ _ _ (hpos (e i)) (hpos (e j)) hle
  intro h
  exact hne (e.injective (Subtype.ext h))

def R : ℝ := 5013/1000
def J : ℝ := 4216/1000
def d : ℝ := (127850:ℝ)*Real.pi/1000000
def g (r : ℝ) : ℝ := angle r R
def inner (r : ℝ) : ℝ := max 0 (min d (2*g r-d))
def weight (r : ℝ) : ℝ := if r=R then d else inner r

theorem d_pos : 0<d := by
  unfold d
  positivity

theorem d_le_pi : d≤Real.pi := by
  unfold d
  linarith only [Real.pi_pos]

theorem inner_nonnegative (r : ℝ) : 0≤ inner r := le_max_left _ _
theorem inner_at_most (r : ℝ) : inner r≤d :=
  max_le d_pos.le (min_le_left _ _)

theorem inner_le_theta {r : ℝ} (h : 0 < inner r) : (inner r+d)/2≤g r := by
  have hn : 0<min d (2*g r-d) := by simpa [inner] using h
  have h' : inner r≤2*g r-d := by
    unfold inner
    rw [max_eq_right hn.le]
    exact min_le_right _ _
  linarith only [h']

theorem g_mono {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤J) : g a≤g b := by
  unfold g angle
  apply Real.arccos_le_arccos
  unfold q
  have hR : 0<R := by norm_num [R]
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) (ha.trans_le hab)) hR)
    (mul_pos (mul_pos (by norm_num) ha) hR)).2
  have hJ : 0<J := by norm_num [J]
  have habJ : a≤J := hab.trans hb
  have hm : a*b≤J*J := mul_le_mul habJ hb (ha.le.trans hab) hJ.le
  have hn : 0≤R^2-4-a*b := by nlinarith only [hm,show J*J≤R^2-4 by norm_num [J,R]]
  have hh := mul_nonneg (show 0≤2*R by norm_num [R]) (mul_nonneg (sub_nonneg.mpr hab) hn)
  nlinarith only [hh]

theorem charge_mono {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤J) :
    inner a≤ inner b := by
  unfold inner
  have h := g_mono ha hab hb
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith only [h]))

theorem inner_minimum {r : ℝ} (hR : 1≤r) (hp : 0 < inner r) : 3<r := by
  by_contra! h
  have he : g r=0 := by
    apply angle_zero_of_diff (by linarith only [hR]) (by norm_num [R])
    linarith only [h,show (5:ℝ)≤R by norm_num [R]]
  have hi := inner_le_theta hp
  rw [he] at hi
  linarith only [hp,d_pos,hi]

theorem inner_pair {a b : ℝ} (ha : 3≤a) (hb : 3≤b) (hA : a≤J) (hB : b≤J) :
    d≤angle a b := by
  have h0 : D 3 J (gamma 127850)≤4 := by
    have ha' : rad 3000 = 3 := by norm_num [rad]
    rw [← ha']
    exact row_to_chord (a:=3000) (b:=4216) (k:=127850) (by decide)
  have h1 : D J J (gamma 127850)≤4 := by
    simpa [rad,J] using row_to_chord (a:=4216) (b:=4216) (k:=127850) (by decide)
  rcases le_total a b with h|h
  · exact angle_table_endpoint (by linarith only [ha]) h hB ⟨ha,hA⟩ (by decide) h0 h1
  · rw [angle_swap]
    exact angle_table_endpoint (by linarith only [hb]) h hA ⟨hb,hB⟩ (by decide) h0 h1

theorem boundary_pair : d≤angle R R := by
  have h : D R R (gamma 127850)≤4 := by
    simpa [rad,R] using row_to_chord (a:=5013) (b:=5013) (k:=127850) (by decide)
  exact angle_table_endpoint (by norm_num [R]) le_rfl le_rfl ⟨le_rfl,le_rfl⟩ (by decide) h h

theorem pair_charge {a b : ℝ} (ha : 1≤a) (hb : 1≤b)
    (hA : a=R ∨ a≤J) (hB : b=R ∨ b≤J)
    (hp : 0<weight a) (hq : 0<weight b) :
    weight a/2+weight b/2≤angle a b := by
  have hJR : J<R := by norm_num [J,R]
  rcases hA with rfl|hA <;> rcases hB with rfl|hB
  · simpa [weight,add_self_div_two] using boundary_pair
  · have hne : b≠R := (lt_of_le_of_lt hB hJR).ne
    have hR : weight R=d := if_pos rfl
    have hq' : 0 < inner b := by simpa only [weight,if_neg hne] using hq
    have hh := inner_le_theta hq'
    unfold g at hh
    rw [hR,weight,if_neg hne,angle_swap R b]
    linarith only [hh]
  · have hne : a≠R := (lt_of_le_of_lt hA hJR).ne
    have hR : weight R=d := if_pos rfl
    have hp' : 0 < inner a := by simpa only [weight,if_neg hne] using hp
    have hh := inner_le_theta hp'
    unfold g at hh
    rw [hR,weight,if_neg hne]
    linarith only [hh]
  · simp only [weight,if_neg (lt_of_le_of_lt hA hJR).ne,if_neg (lt_of_le_of_lt hB hJR).ne] at hp hq ⊢
    have hh := inner_pair (inner_minimum ha hp).le (inner_minimum hb hq).le hA hB
    linarith only [hh,inner_at_most a,inner_at_most b]

theorem circumference_charge {m : ℕ} (r θ : Fin m → ℝ) (hr : ∀ i, 1≤r i)
    (hCut : ∀ i, r i=R ∨ r i≤J) (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
       4≤D (r i) (r j) (-Real.cos (θ j-θ i))) :
    (∑ i, weight (r i))≤Real.pi := by
  apply filtered_circumference θ
  · intro i
    by_cases h : r i=R
    · simpa only [weight,if_pos h] using And.intro d_pos.le d_le_pi
    · simpa only [weight,if_neg h] using
        And.intro (inner_nonnegative (r i)) ((inner_at_most (r i)).trans d_le_pi)
  · intro i j hij hi hj hijθ
    have hal := arccos_gap (by linarith only [hr i]) (by linarith only [hr j])
      (hθ i).1 (hθ j).2 hijθ (hD i j hij)
    have hw := pair_charge (hr i) (hr j) (hCut i) (hCut j) hi hj
    exact ⟨hw.trans hal.1,(by simpa only [add_comm (weight (r j)/2)] using hw.trans hal.2)⟩

def tick : ℝ := Real.pi/1000000
def intCharge (k : ℤ) : ℤ := max 0 (min 127850 (2*k-127850))

theorem tick_pos : 0<tick := div_pos Real.pi_pos (by norm_num)

theorem tick_d : tick * 127850=d := by
  unfold tick d
  ring

theorem int_charge_le_inner {k : ℤ} {r : ℝ} (h : tick*(k:ℝ)≤g r) :
    tick*(intCharge k : ℝ)≤ inner r := by
  unfold intCharge
  rw [Int.cast_max,Int.cast_min,mul_max_of_nonneg _ _ tick_pos.le,
    mul_min_of_nonneg _ _ tick_pos.le,Int.cast_zero,mul_zero]
  unfold inner
  apply max_le_max le_rfl (min_le_min _ _)
  · exact tick_d.le
  · push_cast
    linarith only [h,tick_d]

theorem int_charge_from_lower {k : ℤ} {a r : ℝ} (h0 : 0<a) (h1 : a≤r) (h2 : r≤J)
    (h : tick*(k:ℝ)≤g a) :
    tick*(intCharge k : ℝ)≤weight r := by
  have hn : r≠R := (lt_of_le_of_lt h2 (by norm_num [J,R])).ne
  rw [weight,if_neg hn]
  exact (int_charge_le_inner h).trans (charge_mono h0 h1 h2)

theorem checked_integer_budget {m : ℕ} (r θ : Fin m → ℝ) (z : Fin m → ℤ)
    (hr : ∀ i, 1≤r i) (hCut : ∀ i, r i=R ∨ r i≤J)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
       4≤D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hz : ∀ i, tick*(z i:ℝ)≤weight (r i)) :
    (∑ i, z i)≤1000000 := by
  have ht := circumference_charge r θ hr hCut hθ hD
  have hz' : (∑ i, tick*(z i:ℝ))≤(∑ i, weight (r i)) :=
    Finset.sum_le_sum (fun i _ => hz i)
  rw [← Finset.mul_sum,← Int.cast_sum] at hz'
  by_contra! h
  have h' : (1000000:ℝ)<((∑ i, z i):ℝ) := by exact_mod_cast h
  have hh := mul_lt_mul_of_pos_left h' tick_pos
  have hk : tick*1000000=Real.pi := by unfold tick; ring
  rw [hk,← Int.cast_sum] at hh
  exact (not_lt_of_ge (hz'.trans ht)) hh

#print axioms A023393Weight.int_charge_from_lower
#print axioms A023393Weight.checked_integer_budget
#print axioms A023393Weight.filtered_circumference
#print axioms A023393Weight.g_mono
#print axioms A023393Weight.charge_mono
#print axioms A023393Weight.pair_charge
#print axioms A023393Weight.circumference_charge
end
end A023393Weight


set_option autoImplicit false
namespace A023393V15Cos6
noncomputable section

theorem function_from_nonnegative_derivative {f fp : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (fp x) x) (h0 : f 0 = 0)
    (hp : ∀ x, 0 ≤ x → 0 ≤ fp x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hall : Differentiable ℝ f := fun y => (hf y).differentiableAt
  have hg : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hall.continuous.continuousOn hall.differentiableOn (by
      intro y hy
      rw [(hf y).deriv]
      exact hp y (interior_subset hy))
  have hi0 : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have hix : x ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr hx
  have hs := hg hi0 hix hx
  rw [h0] at hs
  exact hs

theorem sin_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ Real.sin x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.sin y-(y-y^3/6)) (fp:=fun y => Real.cos y-(1-y^2/2)) ?_
    (by simp) ?_ hx
  · intro y
    convert (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)) using 1
    all_goals first | rfl | ring
  · exact fun y _ => sub_nonneg.mpr (Real.one_sub_sq_div_two_le_cos (x:=y))

theorem cos_quartic_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (1-y^2/2+y^4/24)-Real.cos y) (fp:=fun y => Real.sin y-(y-y^3/6)) ?_
    (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_cubic_lower hy)

theorem sin_quintic_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (y-y^3/6+y^5/120)-Real.sin y)
    (fp := fun y => (1-y^2/2+y^4/24)-Real.cos y) ?_ (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (cos_quartic_upper hy)

def P6 (x : ℝ) : ℝ := 1-x^2/2+x^4/24-x^6/720

theorem cos_sextic_lower {x : ℝ} (hx : 0 ≤ x) : P6 x ≤ Real.cos x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.cos y-P6 y)
    (fp := fun y => (y-y^3/6+y^5/120)-Real.sin y) ?_ (by simp [P6]) ?_ hx
  · intro y
    convert (Real.hasDerivAt_cos y).sub ((((hasDerivAt_const y (1:ℝ)).sub
      ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_quintic_upper hy)

#print axioms A023393V15Cos6.cos_sextic_lower

theorem P6_derivative (x : ℝ) : HasDerivAt P6 (-x+x^3/6-x^5/120) x := by
  unfold P6
  convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
    ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720) using 1
  all_goals first | rfl | ring

theorem P6_antitone : AntitoneOn P6 (Set.Ici 0) := by
  have h : Differentiable ℝ P6 := fun x => (P6_derivative x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.continuous.continuousOn h.differentiableOn ?_
  intro x hx
  rw [(P6_derivative x).deriv]
  have h₀ : x ∈ Set.Ici (0:ℝ) := interior_subset hx
  have hx₀ : 0 ≤ x := h₀
  have hq : 0 ≤ x * ((x^2-10)^2+20) :=
    mul_nonneg hx₀ (by nlinarith only [sq_nonneg (x^2-10)])
  nlinarith only [hq]

#print axioms A023393V15Cos6.P6_antitone

end
end A023393V15Cos6


set_option autoImplicit false
namespace A023393V15AngleTick6
noncomputable section

def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z
def gamma (k : ℕ) : ℝ := A023393V15Cos6.P6 ((k:ℝ)*(3141592654/1000000000000000))

/-- If a ≤ b, then increasing only b does not reduce the squared chord at fixed cosine. -/
theorem increase_larger {a b H z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hH : b ≤ H) (hz : z ≤ 1) :
    D a b z ≤ D a H z := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hz)
  have ht : 0 ≤ H+b-2*a*z := by nlinarith only [hab,hH,h₁]
  have h₂ := mul_nonneg (sub_nonneg.mpr hH) ht
  unfold D
  nlinarith only [h₂]

/-- The squared chord is convex in the smaller radius at fixed larger radius and cosine. -/
theorem radial_endpoints {A B a H z : ℝ} (ha : A ≤ a ∧ a ≤ B)
    (h₀ : D A H z ≤ 4) (h₁ : D B H z ≤ 4) : D a H z ≤ 4 := by
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with h | h
  · have he : a = A := le_antisymm (ha.2.trans_eq h.symm) ha.1
    simpa only [he] using h₀
  · let t := (a-A)/(B-A)
    have hp : 0 < B-A := sub_pos.mpr h
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha.1) hp.le
    have ht₁ : t ≤ 1 := (div_le_one₀ hp).mpr (by linarith only [ha.2])
    have he : t*(B-A) = a-A := div_mul_cancel₀ _ hp.ne'
    have hq := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)
    have hE : (1-t)*D A H z + t*D B H z = D a H z + (B-a)*(a-A) := by
      calc
        _ = D A H z + (t*(B-A))*(B+A-2*H*z) := by unfold D; ring
        _ = _ := by rw [he]; unfold D; ring
    have ht := mul_nonneg ht₀ (sub_nonneg.mpr h₁)
    have hs := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h₀)
    nlinarith only [hE,hq,ht,hs]

theorem tick_cosine (k : ℕ) : gamma k ≤ Real.cos ((k:ℝ)*Real.pi/1000000) := by
  let x : ℝ := (k:ℝ)*(3141592654/1000000000000000)
  let d : ℝ := (k:ℝ)*Real.pi/1000000
  have hp : Real.pi < (3141592654/1000000000 : ℝ) := by
    have ha := Real.pi_lt_d20
    linarith only [ha]
  have hd : d ≤ x := by
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg hk (show 0 ≤ (3141592654/1000000000 : ℝ)-Real.pi by linarith only [hp])
    dsimp only [d,x]
    nlinarith only [hm]
  have hd0 : 0 ≤ d := by
    dsimp only [d]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxd : x ∈ Set.Ici (0:ℝ) := hd0.trans hd
  have hdd : d ∈ Set.Ici (0:ℝ) := hd0
  calc
    gamma k ≤ A023393V15Cos6.P6 d := A023393V15Cos6.P6_antitone hdd hxd hd
    _ ≤ _ := A023393V15Cos6.cos_sextic_lower hd0

theorem gamma_le_one (k : ℕ) : gamma k ≤ 1 := by

  have hA : (0:ℝ) ≤ (3141592654/1000000000000000 : ℝ) := by norm_num
  have hx : (k:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg _) hA)
  have hz : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have h := A023393V15Cos6.P6_antitone hz hx hx
  have h0 : A023393V15Cos6.P6 0 = 1 := by norm_num [A023393V15Cos6.P6]
  exact h.trans_eq h0

/-- A two-endpoint numerical certificate transfers to both circular gaps. -/
theorem ordered_box_gaps {A B H a b δ : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbH : b ≤ H) (haBox : A ≤ a ∧ a ≤ B)
    (hδ : 0 ≤ δ ∧ δ ≤ Real.pi) (hk : k ≤ 1000000)
    (h0 : D A H (gamma k) ≤ 4) (h1 : D B H (gamma k) ≤ 4)
    (hs : 4 ≤ D a b (Real.cos δ) ∧ 4 ≤ D a b (-Real.cos δ)) :
    (k:ℝ)*Real.pi/1000000 ≤ δ ∧ δ ≤ Real.pi-(k:ℝ)*Real.pi/1000000 := by
  let x := (k:ℝ)*Real.pi/1000000
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxπ : x ≤ Real.pi := by
    have hk' : (k:ℝ) ≤ 1000000 := by exact_mod_cast hk
    have hm := mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le
    dsimp only [x]
    nlinarith only [hm]
  have hg := gamma_le_one k
  have dh : D a b (gamma k) ≤ 4 := (increase_larger ha.le hab hbH hg).trans
    (radial_endpoints haBox h0 h1)
  have stop (z : ℝ) (hd : 4 ≤ D a b z) : z ≤ gamma k := by
    by_contra! hz
    have hb := ha.trans_le hab
    have he := mul_pos (mul_pos ha hb) (sub_pos.mpr hz)
    unfold D at hd dh
    nlinarith only [hd,dh,he]
  have f : gamma k ≤ Real.cos x := tick_cosine k
  change x ≤ δ ∧ δ ≤ Real.pi-x
  constructor
  · by_contra! h
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hxπ h
    exact (not_lt_of_ge ((stop _ hs.1).trans f)) hl
  · by_contra! h
    have hl : Real.pi-δ < x := by linarith only [h]
    have hnon : 0 ≤ Real.pi-δ := sub_nonneg.mpr hδ.2
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hnon hxπ hl
    rw [Real.cos_pi_sub] at hh
    exact (not_lt_of_ge ((stop _ hs.2).trans f)) hh

#print axioms A023393V15AngleTick6.increase_larger
#print axioms A023393V15AngleTick6.radial_endpoints
#print axioms A023393V15AngleTick6.tick_cosine
#print axioms A023393V15AngleTick6.ordered_box_gaps
end
end A023393V15AngleTick6


set_option autoImplicit false

namespace A023393V15Assignment
noncomputable section
open scoped BigOperators

/-- An arbitrary finite list of angles can be sorted, with ties retained. -/
theorem sorted_enumeration {ι : Type} [Fintype ι] (θ : ι → ℝ) (m : ℕ)
    (hm : Fintype.card ι = m) :
    ∃ e : Fin m ≃ ι, Monotone (fun i => θ (e i)) := by
  classical
  let l := (Finset.univ : Finset ι).toList
  let le (i j : ι) := decide (θ i ≤ θ j)
  let s := l.mergeSort le
  have hs : s.Perm l := List.mergeSort_perm _ _
  have hn : s.length = m := hs.length_eq.trans
    ((Finset.length_toList _).trans (Finset.card_univ.trans hm))
  have hnd : s.Nodup := hs.nodup_iff.mpr (Finset.nodup_toList _)
  let f (i : Fin m) := s.get (Fin.cast hn.symm i)
  have hf : Function.Injective f := (List.nodup_iff_injective_get.mp hnd).comp (Fin.cast_injective hn.symm)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf,by simpa only [Fintype.card_fin] using hm.symm⟩
  refine ⟨Equiv.ofBijective f hb,?_⟩
  have htrans (a b c : ι) : le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact le_trans
  have htotal (a b : ι) : le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hsorted : s.Pairwise (fun i j => le i j) := List.pairwise_mergeSort htrans htotal l
  intro i j hji
  rcases Fin.eq_or_lt_of_le hji with h | h
  · exact h ▸ le_rfl
  · have hc : Fin.cast hn.symm i < Fin.cast hn.symm j := h
    have hj := hsorted.rel_get_of_lt hc
    exact of_decide_eq_true hj

/-- Certified assignment duals lower-bound every cyclic angle order, not just one chosen order. -/
theorem circular_assignment {n : ℕ} (θ : Fin (n+2) → ℝ) (C : ℝ)
    (u v : Fin (n+2) → ℝ)
    (hd : ∀ i j, i≠j → θ i ≤ θ j →
      u i+v j ≤ θ j-θ i ∧ u j+v i ≤ C-(θ j-θ i)) :
    (∑ i, u i) + (∑ i, v i) ≤ C := by
  classical
  obtain ⟨e,he⟩ := sorted_enumeration θ (n+2) (Fintype.card_fin _)
  let p := finRotate (n+2)
  let wrap (i : Fin (n+2)) := if i = Fin.last (n+1) then C else 0
  have hi (i : Fin (n+2)) :
      u (e i) + v (e (p i)) ≤ θ (e (p i)) - θ (e i) + wrap i := by
    by_cases hh : i = Fin.last (n+1)
    · have h0 : p i = 0 := by rw [hh]; exact finRotate_last
      have hz : (0 : Fin (n+2)) < i := by
        rw [hh]
        apply Fin.mk_lt_mk.mpr
        change 0 < n+1
        omega
      have hj := (hd (e 0) (e i) (fun hn => (ne_of_lt hz) (e.injective hn)) (he hz.le)).2
      rw [h0]
      simp only [wrap,if_pos hh]
      linarith only [hj]
    · have hz : i.val < n+1 := by
        by_contra! h
        apply hh
        apply Fin.ext
        change i.val = n+1
        have h' := i.isLt
        omega
      have h0 : p i = ⟨i.val+1,by omega⟩ := finRotate_of_lt hz
      have hn : i < p i := by rw [h0]; exact Fin.mk_lt_mk.mpr (by omega)
      have h := (hd (e i) (e (p i)) (fun hE => (ne_of_lt hn) (e.injective hE)) (he hn.le)).1
      simpa only [wrap,if_neg hh,add_zero] using h
  have hsum :
      (∑ i, (u (e i)+v (e (p i)))) ≤ (∑ i, (θ (e (p i))-θ (e i)+wrap i)) :=
    Finset.sum_le_sum (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_sub_distrib] at hsum
  have hu := e.sum_comp u
  have hv := (p.trans e).sum_comp v
  have hθ := Equiv.sum_comp p (fun i => θ (e i))
  have hw : ∑ i, wrap i = C := by simp [wrap]
  change (∑ i, u (e i))+(∑ i, v (e (p i))) ≤
    (∑ i, θ (e (p i)))-(∑ i, θ (e i))+(∑ i, wrap i) at hsum
  rw [hu] at hsum
  change (∑ i, v (e (p i))) = ∑ i, v i at hv
  rw [hv,hθ,hw] at hsum
  simpa using hsum

#print axioms A023393V15Assignment.sorted_enumeration
#print axioms A023393V15Assignment.circular_assignment
end
end A023393V15Assignment


namespace A023393V15M5
noncomputable section
open scoped BigOperators
open A023393V15AngleTick6

def rad (k : ℕ) : ℝ := (k:ℝ)/1000

structure TickRow where
  a : ℕ
  b : ℕ
  k : ℕ

def TickRow.OK (e : TickRow) : Prop :=
  let d : ℕ := 1000000000000000
  let y : ℕ := e.k * 3141592654
  e.a ≤ e.b ∧ e.k ≤ 1000000 ∧
    360*d^6*(e.b-e.a)^2 + 360*d^4*y^2*(e.a*e.b) + y^6*(e.a*e.b) ≤
      360*d^6*4000000 + 30*d^2*y^4*(e.a*e.b)

instance (e : TickRow) : Decidable e.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

inductive TickTable where
  | empty
  | node (key : TickRow) (left right : TickTable)

def tableOK : TickTable → Bool
  | .empty => true
  | .node e l r => decide e.OK && (tableOK l && tableOK r)

def look (T : TickTable) (a b : ℕ) : ℕ :=
  match T with
  | .empty => 0
  | .node e l r =>
    if e.a = a ∧ e.b = b then e.k
    else if a < e.a ∨ a = e.a ∧ b < e.b then look l a b else look r a b

theorem look_found {T : TickTable} {a b : ℕ} (hc : tableOK T = true) :
    look T a b = 0 ∨ (TickRow.mk a b (look T a b)).OK := by
  induction T with
  | empty => exact Or.inl rfl
  | node e l r ihl ihr =>
    have hh : decide e.OK = true ∧ tableOK l = true ∧ tableOK r = true := by
      simpa only [tableOK,Bool.and_eq_true] using hc
    by_cases h : e.a = a ∧ e.b = b
    · rcases e with ⟨x,y,k⟩
      change x=a ∧ y=b at h
      rcases h with ⟨rfl,rfl⟩
      exact Or.inr (by simpa [look] using of_decide_eq_true hh.1)
    · by_cases hg : a < e.a ∨ a = e.a ∧ b < e.b
      · simpa only [look,if_neg h,if_pos hg] using ihl hh.2.1
      · simpa only [look,if_neg h,if_neg hg] using ihr hh.2.2

theorem row_to_chord {a b k : ℕ} (h : (TickRow.mk a b k).OK) :
    D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases h with ⟨hab,_,hh⟩
  let y : ℝ := (k:ℝ)*3141592654
  let d : ℝ := 1000000000000000
  have hr : 360*d^6*((b:ℝ)-(a:ℝ))^2 + 360*d^4*y^2*((a:ℝ)*(b:ℝ)) + y^6*((a:ℝ)*(b:ℝ)) ≤
      360*d^6*4000000 + 30*d^2*y^4*((a:ℝ)*(b:ℝ)) := by
    dsimp only [d,y]
    exact_mod_cast hh
  have he : (360*d^6*1000000)*(D (rad a) (rad b) (gamma k)-4) =
      360*d^6*((b:ℝ)-(a:ℝ))^2 + 360*d^4*y^2*((a:ℝ)*(b:ℝ)) + y^6*((a:ℝ)*(b:ℝ)) -
        (360*d^6*4000000 + 30*d^2*y^4*((a:ℝ)*(b:ℝ))) := by
    unfold D rad gamma A023393V15Cos6.P6
    dsimp only [d,y]
    ring
  have hs : (360*d^6*1000000)*(D (rad a) (rad b) (gamma k)-4) ≤ 0 := by
    rw [he]
    linarith only [hr]
  have hpd : 0 < 360*d^6*1000000 := by norm_num [d]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs hpd)

theorem gamma_antitone {i j : ℕ} (h : i ≤ j) : gamma j ≤ gamma i := by
  have h₀ : (0:ℝ) ≤ 3141592654/1000000000000000 := by norm_num
  have hi : (i:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) h₀
  have hj : (j:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) h₀
  have hm := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast h) h₀
  exact A023393V15Cos6.P6_antitone hi hj hm

theorem read_bound {T : TickTable} {a b k : ℕ} (hT : tableOK T = true)
    (hk : 0 < k) (hle : k ≤ look T a b) :
    k ≤ 1000000 ∧ D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases look_found (a:=a) (b:=b) hT with h | h
  · omega
  · have hb := row_to_chord h
    have hs := gamma_antitone hle
    have h1 : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have h2 : 0 ≤ rad b := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hh := mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr hs)
    constructor
    · exact hle.trans h.2.1
    · unfold D at *
      nlinarith only [hb,hh]

structure Box where
  L : Fin 14 → ℕ
  H : Fin 14 → ℕ

def Box.Holds (b : Box) (r : Fin 14 → ℝ) : Prop :=
  ∀ i, rad (b.L i) ≤ r i ∧ r i ≤ rad (b.H i)

def goLeft (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨B.L,fun j => if j ≤ i then min (B.H j) p else B.H j⟩

def goRight (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨fun j => if i ≤ j then max (B.L j) p else B.L j,B.H⟩

theorem rad_mono : Monotone rad := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem rad_min (a b : ℕ) : rad (min a b) = min (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (rad_mono h)]
  · rw [min_eq_right h,min_eq_right (rad_mono h)]

theorem rad_max (a b : ℕ) : rad (max a b) = max (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (rad_mono h)]
  · rw [max_eq_left h,max_eq_left (rad_mono h)]

theorem left_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : r i ≤ rad p) : (goLeft B i p).Holds r := by
  intro j
  refine ⟨(h j).1,?_⟩
  by_cases hj : j ≤ i
  · change r j ≤ rad (if j ≤ i then min (B.H j) p else B.H j)
    rw [if_pos hj,rad_min]
    exact le_min (h j).2 ((hm hj).trans hp)
  · simpa only [goLeft,if_neg hj] using (h j).2

theorem right_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : rad p ≤ r i) : (goRight B i p).Holds r := by
  intro j
  refine ⟨?_,(h j).2⟩
  by_cases hj : i ≤ j
  · change rad (if i ≤ j then max (B.L j) p else B.L j) ≤ r j
    rw [if_pos hj,rad_max]
    exact max_le (h j).1 (hp.trans (hm hj))
  · simpa only [goRight,if_neg hj] using (h j).1

def rawW (T : TickTable) (B : Box) (i j : Fin 14) : ℕ :=
  min (look T (B.L i) (B.H j)) (look T (min (B.H i) (B.H j)) (B.H j))

def w (T : TickTable) (B : Box) (i j : Fin 14) : ℕ :=
  if i ≤ j then rawW T B i j else rawW T B j i

theorem rawW_valid {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi) (i j : Fin 14) (hij : i ≤ j)
    (hd : 4 ≤ D (r i) (r j) (Real.cos |θ j-θ i|) ∧
      4 ≤ D (r i) (r j) (-Real.cos |θ j-θ i|)) :
    (rawW T B i j : ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧
      |θ j-θ i|≤ Real.pi-(rawW T B i j : ℝ)*Real.pi/1000000 := by
  let k := rawW T B i j
  have hth : 0 ≤ |θ j-θ i| ∧ |θ j-θ i| ≤ Real.pi := by
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    have hi := hθ i
    have hj := hθ j
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  change (k:ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧ |θ j-θ i|≤ Real.pi-(k:ℝ)*Real.pi/1000000
  by_cases hk : k=0
  · simpa only [hk,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hth
  · have hpos := Nat.pos_of_ne_zero hk
    have hr0 := read_bound hT hpos (min_le_left _ _)
    have hr1 := read_bound hT hpos (min_le_right _ _)
    have hab := hm hij
    have hL := (hB i).1
    have hU : r i ≤ rad (min (B.H i) (B.H j)) := by
      rw [rad_min]
      exact le_min (hB i).2 (hab.trans (hB j).2)
    exact ordered_box_gaps (lt_of_lt_of_le (by norm_num) (hR i)) hab (hB j).2 ⟨hL,hU⟩
      hth hr0.1 hr0.2 hr1.2 hd

theorem absolute_cos_gap (x : ℝ) : Real.cos |x| = Real.cos x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg]

theorem D_swap (a b z : ℝ) : D a b z = D b a z := by unfold D; ring

theorem w_valid {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (i j : Fin 14) (hij : i≠j) (hijθ : θ i ≤ θ j) :
    (w T B i j : ℝ)*Real.pi/1000000 ≤ θ j-θ i ∧
      θ j-θ i≤ Real.pi-(w T B i j : ℝ)*Real.pi/1000000 := by
  have he : |θ j-θ i| = θ j-θ i := abs_of_nonneg (sub_nonneg.mpr hijθ)
  by_cases h : i ≤ j
  · have h' := rawW_valid hT hB hR hm hθ i j h (by rw [absolute_cos_gap]; exact hD i j hij)
    simpa only [w,if_pos h,he] using h'
  · have hji := (le_of_lt (lt_of_not_ge h))
    have h' := rawW_valid hT hB hR hm hθ j i hji (by rw [absolute_cos_gap]; exact hD j i hij.symm)
    rw [abs_sub_comm (θ i) (θ j),he] at h'
    simpa only [w,if_neg h] using h'

#print axioms A023393V15M5.w_valid

end
end A023393V15M5


namespace A023393V15M5
noncomputable section
open scoped BigOperators
open A023393V15AngleTick6

def insideIndex {m : ℕ} (start : ℕ) (hb : start+m+2 ≤ 14) (i : Fin (m+2)) : Fin 14 :=
  ⟨start+i.val,by have hi := i.isLt; omega⟩

theorem insideIndex_inj {m start : ℕ} (h : start+m+2 ≤ 14) :
    Function.Injective (insideIndex start h) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg Fin.val he
  change start+i.val = start+j.val at hh
  omega

def uVal (U : List ℤ) {n : ℕ} (i : Fin n) : ℤ := U[i.val]?.getD 0

def zScale (z : ℤ) : ℝ := (z : ℝ)*(Real.pi/1000000)

theorem zScale_add (x y : ℤ) : zScale (x+y) = zScale x+zScale y := by
  unfold zScale
  push_cast
  ring

theorem scaled_sum {n : ℕ} (f : Fin n → ℤ) : (∑ i, zScale (f i)) = zScale (∑ i, f i) := by
  unfold zScale
  rw [← Finset.sum_mul, Int.cast_sum]

theorem assignment_no {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (start n : ℕ) (hidx : start+n+2 ≤ 14) (U V : List ℤ)
    (hW : ∀ i j : Fin (n+2), i≠j →
      uVal U i+uVal V j ≤ (w T B (insideIndex start hidx i) (insideIndex start hidx j) : ℤ))
    (hpos : (1000000:ℤ) < (∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)) :
    False := by
  let f := insideIndex start hidx
  have hf : Function.Injective f := insideIndex_inj hidx
  let W (i j : Fin (n+2)) := w T B (f i) (f j)
  have hsymm (i j : Fin (n+2)) (hij : i ≠ j) : W i j = W j i := by
    have hne := fun h => hij (hf h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [W,w,h.le,not_le.mpr h]
    · simp [W,w,h.le,not_le.mpr h]
  have hsc (i j : Fin (n+2)) (hij : i≠j) :
      zScale (uVal U i) + zScale (uVal V j) ≤ (W i j : ℝ)*Real.pi/1000000 := by
    rw [← zScale_add]
    have hh : (↑(uVal U i+uVal V j):ℝ) ≤ (W i j:ℝ) := by exact_mod_cast hW i j hij
    have hmp := mul_le_mul_of_nonneg_right hh
      (div_nonneg Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 1000000))
    unfold zScale
    calc
      _ ≤ (W i j:ℝ)*(Real.pi/1000000) := hmp
      _ = _ := by ring
  have hd := A023393V15Assignment.circular_assignment (fun i : Fin (n+2) => θ (f i)) Real.pi
    (fun i => zScale (uVal U i)) (fun i => zScale (uVal V i)) (by
      intro i j hij hmo
      have hne := fun h => hij (hf h)
      have hv := w_valid hT hB hR hm hθ hD (f i) (f j) hne hmo
      change (W i j:ℝ)*Real.pi/1000000 ≤ _ ∧ _ at hv
      refine ⟨(hsc i j hij).trans hv.1,?_⟩
      have hs := hsc j i hij.symm
      rw [hsymm j i hij.symm] at hs
      linarith only [hv.2,hs])
  rw [scaled_sum, scaled_sum, ← zScale_add] at hd
  have hr : (1000000:ℝ) < (↑((∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)):ℝ) :=
    by exact_mod_cast hpos
  have hh := mul_lt_mul_of_pos_right hr
    (div_pos Real.pi_pos (by norm_num : (0:ℝ) < 1000000))
  unfold zScale at hd
  linarith only [hd,hh]

theorem opposite_radial_no {B : Box} {r θ : Fin 14 → ℝ}
    (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hsmall : (B.H 0)^2 + (B.H 1)^2 < 4000000) :
    False := by
  have hg := hD 0 1 (by decide)
  have hc : ((B.H 0:ℝ)^2+(B.H 1:ℝ)^2) < (4000000:ℝ) := by exact_mod_cast hsmall
  have ha : 0 ≤ r 0 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 0)
  have hb : 0 ≤ r 1 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 1)
  have h0 := (hB 0).2
  have h1 := (hB 1).2
  have hh0 := mul_nonneg (sub_nonneg.mpr h0)
    (add_nonneg (ha.trans h0) ha)
  have hh1 := mul_nonneg (sub_nonneg.mpr h1)
    (add_nonneg (hb.trans h1) hb)
  have hsum := add_le_add hg.1 hg.2
  unfold D at hsum
  unfold rad at h0 h1 hh0 hh1
  nlinarith only [hh0,hh1,hc,hsum]

inductive Tree where
  | radial
  | assign (start n : ℕ) (u v : List ℤ)
  | split (index : Fin 14) (pivot : ℕ) (left right : Tree)

def check (T : TickTable) (B : Box) : Tree → Bool
  | .radial => decide ((B.H 0)^2+(B.H 1)^2 < 4000000)
  | .assign start n u v =>
    if h : start+n+2 ≤ 14 then
      decide (∀ i j : Fin (n+2),
        i≠j → uVal u i+uVal v j ≤ (w T B (insideIndex start h i) (insideIndex start h j):ℤ)) &&
      decide ((1000000:ℤ) < (∑ i : Fin (n+2), uVal u i) + (∑ i : Fin (n+2), uVal v i))
    else false
  | .split i p l r => check T (goLeft B i p) l && check T (goRight B i p) r

theorem certificate_sound (T : TickTable) (t : Tree) (hT : tableOK T = true)
    (r θ : Fin 14 → ℝ) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    ∀ B, B.Holds r → check T B t = true → False := by
  induction t with
  | radial =>
    intro B hB hC
    exact opposite_radial_no hB hR hD (of_decide_eq_true hC)
  | assign start n u v =>
    intro B hB hC
    by_cases h : start+n+2≤14
    · rw [check,dif_pos h,Bool.and_eq_true] at hC
      exact assignment_no hT hB hR hm hθ hD start n h u v
        (of_decide_eq_true hC.1) (of_decide_eq_true hC.2)
    · simp only [check,dif_neg h,Bool.false_eq_true] at hC
  | split i p l q hl hq =>
    intro B hB hC
    have hc' : check T (goLeft B i p) l = true ∧ check T (goRight B i p) q = true := by
      simpa only [check,Bool.and_eq_true] using hC
    rcases le_total (r i) (rad p) with h | h
    · exact hl _ (left_holds hB hm i p h) hc'.1
    · exact hq _ (right_holds hB hm i p h) hc'.2

#print axioms A023393V15M5.certificate_sound

end
end A023393V15M5

namespace A023393V15Joint
open A023393V15AngleTick6

noncomputable def q (a b : ℝ) : ℝ := (a^2+b^2-4)/(2*a*b)

theorem mix_pos {l h u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvsum : u+v=1) : 0 < u*l+v*h := by
  rcases eq_or_lt_of_le hu with he | hp
  · have hv' : v = 1 := by linarith only [he,hvsum]
    rw [← he,hv']
    simpa using hh
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hl) (mul_nonneg hv hh.le)

theorem reciprocal_jensen {l h u v : ℝ} (hl : 0 < l) (hh : 0 < h)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    1/(u*l+v*h) ≤ u/l+v/h := by
  apply (div_le_iff₀ (mix_pos hl hh hu hv hs)).2
  have hE : (u/l+v/h)*(u*l+v*h) = (u+v)^2+u*v*((h-l)^2)/(l*h) := by
    field_simp [hl.ne',hh.ne']
    ring
  rw [hE,hs]
  have hn : 0 ≤ u*v*((h-l)^2)/(l*h) :=
    div_nonneg (mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)) (mul_nonneg hl.le hh.le)
  nlinarith only [hn]

theorem q_decomp {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    q a b = a/(2*b) + ((b^2-4)/(2*b))*(1/a) := by
  unfold q
  field_simp [ha,hb]
  ring

theorem q_jensen {l h H u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hH : 2≤H)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    q (u*l+v*h) H ≤ u*q l H+v*q h H := by
  have hb : 0 < H := (by norm_num : (0:ℝ)<2).trans_le hH
  rw [q_decomp (mix_pos hl hh hu hv hs).ne' hb.ne',
      q_decomp hl.ne' hb.ne',q_decomp hh.ne' hb.ne']
  have hc : 0 ≤ (H^2-4)/(2*H) := div_nonneg (by nlinarith only [hH]) (by positivity)
  have hr := mul_le_mul_of_nonneg_left (reciprocal_jensen hl hh hu hv hs) hc
  have he : u/l + v/h = u*(1/l)+v*(1/h) := by ring
  rw [he] at hr
  have hlin : (u*l+v*h)/(2*H) = u*(l/(2*H))+v*(h/(2*H)) := by ring
  rw [hlin]
  nlinarith only [hr]

theorem q_le_cos_from_chord {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : D a b (Real.cos t)≤4) : q a b ≤ Real.cos t := by
  apply (div_le_iff₀ (by positivity : 0 < 2*a*b)).2
  unfold D at h
  nlinarith only [h]

theorem cos_le_q_from_chord {a b H δ : ℝ} (ha : 0 < a) (hab : a≤b) (hH : b≤H)
    (hd : 4≤D a b (Real.cos δ)) : Real.cos δ≤q a H := by
  have hh := hd.trans (increase_larger ha.le hab hH (Real.cos_le_one δ))
  change Real.cos δ ≤ (a^2+H^2-4)/(2*a*H)
  apply (le_div_iff₀ (by have hp := ha.trans_le (hab.trans hH); positivity : 0 < 2*a*H)).2
  unfold D at hh
  nlinarith only [hh]

/-- A fixed affine interpolation in the radius gives an affine lower bound on a directed angle gap. -/
theorem affine_gap {l h b H δ x y u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hH : 2≤H)
    (hu : 0≤u) (hv : 0≤v) (hs : u+v=1) (hab : u*l+v*h≤b) (hbH : b≤H)
    (hx : x ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy : y ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi)
    (h0 : D l H (Real.cos x)≤4) (h1 : D h H (Real.cos y)≤4)
    (hD : 4≤D (u*l+v*h) b (Real.cos δ)) : u*x+v*y≤δ := by
  have ha := mix_pos hl hh hu hv hs
  have hb : 0 < H := (by norm_num : (0:ℝ)<2).trans_le hH
  have hsC := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx.1,hx.2⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hy.1,hy.2⟩) hu hv hs
  have hs' : u*Real.cos x+v*Real.cos y ≤ Real.cos (u*x+v*y) := by
    simpa only [smul_eq_mul] using hsC
  have hQ : Real.cos δ ≤ Real.cos (u*x+v*y) := calc
    _ ≤ q (u*l+v*h) H := cos_le_q_from_chord ha hab hbH hD
    _ ≤ _ := q_jensen hl hh hH hu hv hs
    _ ≤ u*Real.cos x+v*Real.cos y := add_le_add
      (mul_le_mul_of_nonneg_left (q_le_cos_from_chord hl hb h0) hu)
      (mul_le_mul_of_nonneg_left (q_le_cos_from_chord hh hb h1) hv)
    _ ≤ _ := hs'
  by_contra! hbad
  have hxU := mul_nonneg hu (sub_nonneg.mpr hx.2)
  have hyU := mul_nonneg hv (sub_nonneg.mpr hy.2)
  have hE : u*(Real.pi/2)+v*(Real.pi/2)=Real.pi/2 := by
    calc
      _ = (u+v)*(Real.pi/2) := by ring
      _ = _ := by rw [hs,one_mul]
  have hC : u*x+v*y≤Real.pi := by linarith only [hxU,hyU,hE,Real.pi_pos]
  exact (not_lt_of_ge hQ) (Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hC hbad)

theorem two_neighbors_shared_radius {l h b c H J δ ε x₀ x₁ y₀ y₁ u v : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hH : 2≤H) (hJ : 2≤J)
    (hu : 0≤u) (hv : 0≤v) (hs : u+v=1)
    (hab : u*l+v*h≤b) (hac : u*l+v*h≤c) (hb : b≤H) (hc : c≤J)
    (hx₀ : x₀ ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hx₁ : x₁ ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hy₀ : y₀ ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy₁ : y₁ ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi) (hε : ε ∈ Set.Icc (0:ℝ) Real.pi)
    (h0 : D l H (Real.cos x₀)≤4) (h1 : D h H (Real.cos x₁)≤4)
    (h2 : D l J (Real.cos y₀)≤4) (h3 : D h J (Real.cos y₁)≤4)
    (hg : 4≤D (u*l+v*h) b (Real.cos δ)) (hq : 4≤D (u*l+v*h) c (Real.cos ε)) :
    min (x₀+y₀) (x₁+y₁) ≤ δ+ε := by
  have x := affine_gap hl hh hH hu hv hs hab hb hx₀ hx₁ hδ h0 h1 hg
  have y := affine_gap hl hh hJ hu hv hs hac hc hy₀ hy₁ hε h2 h3 hq
  have hL := mul_le_mul_of_nonneg_left (min_le_left (x₀+y₀) (x₁+y₁)) hu
  have hR := mul_le_mul_of_nonneg_left (min_le_right (x₀+y₀) (x₁+y₁)) hv
  have he : u * min (x₀+y₀) (x₁+y₁) + v * min (x₀+y₀) (x₁+y₁) =
      min (x₀+y₀) (x₁+y₁) := by
    rw [← add_mul,hs,one_mul]
  nlinarith only [x,y,hL,hR,he]

#print axioms A023393V15Joint.reciprocal_jensen
#print axioms A023393V15Joint.q_jensen
#print axioms A023393V15Joint.affine_gap
#print axioms A023393V15Joint.two_neighbors_shared_radius
end A023393V15Joint

namespace A023393V15Joint
open A023393V15AngleTick6 A023393V15M5

def jointExampleTable : TickTable :=
  .node ⟨3430,3615,182505⟩
    (.node ⟨3120,5013,52003⟩ (.node ⟨3120,3615,186310⟩ .empty .empty) .empty)
    (.node ⟨3430,5013,94172⟩ .empty .empty)

theorem jointExample_checked : tableOK jointExampleTable = true := by decide

noncomputable def tick (k : ℕ) : ℝ := (k:ℝ)*Real.pi/1000000
theorem half_tick {k : ℕ} (hk : k≤500000) : tick k ∈ Set.Icc (0:ℝ) (Real.pi/2) := by
  have hK : (k:ℝ) ≤ 500000 := by exact_mod_cast hk
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  · unfold tick
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) Real.pi_pos.le]

theorem ticket {T : TickTable} {a b k : ℕ} (hT : tableOK T = true)
    (hk : 0 < k) (hp : k ≤ look T a b) :
    D (rad a) (rad b) (Real.cos (tick k))≤4 := by
  have hs := (read_bound hT hk hp).2
  have hγ := tick_cosine k
  have h0 : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have h1 : 0 ≤ rad b := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hc := mul_nonneg (mul_nonneg h0 h1) (sub_nonneg.mpr hγ)
  unfold D tick at *
  nlinarith only [hs,hc]

theorem joint_example_bridge {a b c δ ε : ℝ}
    (ha : rad 3120≤a ∧ a≤rad 3430)
    (hab : a≤b) (hac : a≤c) (hb : b≤rad 3615) (hc : c≤rad 5013)
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi) (hε : ε ∈ Set.Icc (0:ℝ) Real.pi)
    (hx : 4≤D a b (Real.cos δ)) (hy : 4≤D a c (Real.cos ε)) :
    tick 238313 ≤ δ+ε := by
  let v := (a-(3.12:ℝ))/(0.31:ℝ)
  let u := 1-v
  have ha' : (3.12:ℝ)≤a ∧ a≤(3.43:ℝ) := by norm_num [rad] at ha ⊢; exact ha
  have hv : 0≤v := div_nonneg (sub_nonneg.mpr ha'.1) (by norm_num)
  have hu : 0≤u := by
    exact sub_nonneg.mpr ((div_le_one₀ (by norm_num : (0:ℝ) < 0.31)).mpr (by linarith only [ha'.2]))
  have hs : u+v=1 := by dsimp only [u]; ring
  have mix : u*rad 3120+v*rad 3430=a := by
    dsimp only [u,v]
    norm_num [rad]
    ring
  have hR := two_neighbors_shared_radius (l:=rad 3120) (h:=rad 3430) (H:=rad 3615) (J:=rad 5013)
    (x₀:=tick 186310) (x₁:=tick 182505) (y₀:=tick 52003) (y₁:=tick 94172) (u:=u) (v:=v)
    (by norm_num [rad]) (by norm_num [rad]) (by norm_num [rad]) (by norm_num [rad])
    hu hv hs (by rwa [mix]) (by rwa [mix]) hb hc
    (half_tick (by decide)) (half_tick (by decide)) (half_tick (by decide)) (half_tick (by decide)) hδ hε
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (by rwa [mix]) (by rwa [mix])
  apply le_trans _ hR
  apply le_min
  · norm_num [tick]
    ring_nf
    norm_num
  · unfold tick
    norm_num
    nlinarith only [Real.pi_pos]

theorem joint_example_beats_separable :
    tick 182505 + tick 52003 < tick 238313 := by
  unfold tick
  norm_num
  nlinarith only [Real.pi_pos]

#print axioms A023393V15Joint.jointExample_checked
#print axioms A023393V15Joint.joint_example_bridge
#print axioms A023393V15Joint.joint_example_beats_separable
end A023393V15Joint

namespace A023393V15Joint
open A023393V15AngleTick6

theorem interval_mix {l h x : ℝ} (hx : l≤x ∧ x≤h) :
    ∃ u v : ℝ, 0≤u ∧ 0≤v ∧ u+v=1 ∧ u*l+v*h=x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hE | hE
  · have he : x=l := le_antisymm (hx.2.trans_eq hE.symm) hx.1
    refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_⟩
    simp [he]
  · let v := (x-l)/(h-l)
    have hp : 0 < h-l := sub_pos.mpr hE
    have hv : 0≤v := div_nonneg (sub_nonneg.mpr hx.1) hp.le
    have hu : 0≤1-v := sub_nonneg.mpr ((div_le_one₀ hp).mpr (sub_le_sub_right hx.2 l))
    refine ⟨1-v,v,hu,hv,by ring,?_⟩
    have hh : v*(h-l)=x-l := div_mul_cancel₀ _ hp.ne'
    calc
      _ = l+v*(h-l) := by ring
      _ = x := by rw [hh]; ring

theorem q_swap (a b : ℝ) : q a b=q b a := by
  unfold q
  rw [show a^2+b^2-4=b^2+a^2-4 by ring,show 2*a*b=2*b*a by ring]

theorem q_other_radius {a L H b g : ℝ}
    (ha : 2≤a) (hL : 0<L) (hH : 0<H) (hb : L≤b ∧ b≤H)
    (h0 : q a L≤g) (h1 : q a H≤g) : q a b≤g := by
  obtain ⟨u,v,hu,hv,hs,hm⟩ := interval_mix hb
  rw [q_swap a b,← hm]
  calc
    _ ≤ u*q L a+v*q H a := q_jensen hL hH ha hu hv hs
    _ = u*q a L+v*q a H := by rw [q_swap L a,q_swap H a]
    _ ≤ u*g+v*g := add_le_add (mul_le_mul_of_nonneg_left h0 hu) (mul_le_mul_of_nonneg_left h1 hv)
    _ = g := by rw [← add_mul,hs,one_mul]

/-- Unlike affine_gap, no hypothesis compares the two actual radii. -/
theorem affine_gap_unordered {l h L H b δ x y u v : ℝ}
    (hl : 2≤l) (hh : 2≤h) (hL2 : 2≤L) (hH : 0<H) (hb : L≤b ∧ b≤H)
    (hu : 0≤u) (hv : 0≤v) (hs : u+v=1)
    (hx : x ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy : y ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : 0≤δ)
    (h00 : D l L (Real.cos x)≤4) (h01 : D l H (Real.cos x)≤4)
    (h10 : D h L (Real.cos y)≤4) (h11 : D h H (Real.cos y)≤4)
    (hD : 4≤D (u*l+v*h) b (Real.cos δ)) : u*x+v*y≤δ := by
  have hL : 0<L := (by norm_num : (0:ℝ)<2).trans_le hL2
  have hl0 : 0 < l := (by norm_num : (0:ℝ)<2).trans_le hl
  have hh0 : 0 < h := (by norm_num : (0:ℝ)<2).trans_le hh
  have hb0 : 0 < b := hL.trans_le hb.1
  have hmix := mix_pos hl0 hh0 hu hv hs
  have hcos : Real.cos δ ≤ q (u*l+v*h) b := by
    unfold q
    apply (le_div_iff₀ (by positivity : 0 < 2*(u*l+v*h)*b)).2
    unfold D at hD
    nlinarith only [hD]
  have hr : 2≤b := hL2.trans hb.1
  have hx' := q_other_radius hl hL hH hb (q_le_cos_from_chord hl0 hL h00) (q_le_cos_from_chord hl0 hH h01)
  have hy' := q_other_radius hh hL hH hb (q_le_cos_from_chord hh0 hL h10) (q_le_cos_from_chord hh0 hH h11)
  have hsC := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx.1,hx.2⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hy.1,hy.2⟩) hu hv hs
  have hs' : u*Real.cos x+v*Real.cos y ≤ Real.cos (u*x+v*y) := by
    simpa only [smul_eq_mul] using hsC
  have hQ : Real.cos δ ≤ Real.cos (u*x+v*y) := calc
    _ ≤ q (u*l+v*h) b := hcos
    _ ≤ _ := q_jensen hl0 hh0 hr hu hv hs
    _ ≤ u*Real.cos x+v*Real.cos y := add_le_add
      (mul_le_mul_of_nonneg_left hx' hu)
      (mul_le_mul_of_nonneg_left hy' hv)
    _ ≤ _ := hs'
  by_contra! hbad
  have hxU := mul_nonneg hu (sub_nonneg.mpr hx.2)
  have hyU := mul_nonneg hv (sub_nonneg.mpr hy.2)
  have hE : u*(Real.pi/2)+v*(Real.pi/2)=Real.pi/2 := by
    calc
      _ = (u+v)*(Real.pi/2) := by ring
      _ = _ := by rw [hs,one_mul]
  have hC : u*x+v*y≤Real.pi := by linarith only [hxU,hyU,hE,Real.pi_pos]
  exact (not_lt_of_ge hQ) (Real.cos_lt_cos_of_nonneg_of_le_pi hδ hC hbad)

#print axioms A023393V15Joint.interval_mix
#print axioms A023393V15Joint.q_other_radius
#print axioms A023393V15Joint.affine_gap_unordered
end A023393V15Joint


namespace A023393V15Bilinear
noncomputable section
open A023393V15AngleTick6 A023393V15Joint

def blend (t x y : ℝ) : ℝ := (1-t)*x+t*y

theorem blend_half {t x y : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (hx : x∈Set.Icc (0:ℝ) (Real.pi/2)) (hy : y∈Set.Icc (0:ℝ) (Real.pi/2)) :
    blend t x y ∈ Set.Icc (0:ℝ) (Real.pi/2) := by
  have h1 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2)
  have h2 := mul_nonneg ht.1 (sub_nonneg.mpr hy.2)
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hy.1),
    by unfold blend; nlinarith only [h1,h2]⟩

theorem cos_blend {t x y : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (hx : x∈Set.Icc (0:ℝ) (Real.pi/2)) (hy : y∈Set.Icc (0:ℝ) (Real.pi/2)) :
    blend t (Real.cos x) (Real.cos y) ≤ Real.cos (blend t x y) := by
  have h := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx.1,hx.2⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hy.1,hy.2⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  simpa only [blend,smul_eq_mul] using h

theorem blend_mono {t x y z w : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hx : x≤z) (hy : y≤w) :
    blend t x y≤blend t z w :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)

theorem q_blend {t x y b : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (hx : 0<x) (hy : 0<y) (hb : 2≤b) :
    q (blend t x y) b≤blend t (q x b) (q y b) :=
  q_jensen hx hy hb (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem between_two {x y t : ℝ} (hx : 2≤x) (hy : 2≤y) (ht : t∈Set.Icc (0:ℝ) 1) :
    2≤blend t x y := by
  have h := blend_mono ht hx hy
  have hz : blend t 2 2=2 := by unfold blend; ring
  exact hz ▸ h

/-- A genuine directed separation lower bounds the bilinear interpolation
of all four certified endpoint angles. Radii need not be ordered. -/
theorem gap_bilinear {x y a b t u δ c₀₀ c₀₁ c₁₀ c₁₁ : ℝ}
    (hx : 2≤x) (hy : 2≤y) (ha : 2≤a) (hb : 2≤b)
    (ht : t∈Set.Icc (0:ℝ) 1) (hu : u∈Set.Icc (0:ℝ) 1)
    (hc₀₀ : c₀₀∈Set.Icc (0:ℝ) (Real.pi/2)) (hc₀₁ : c₀₁∈Set.Icc (0:ℝ) (Real.pi/2))
    (hc₁₀ : c₁₀∈Set.Icc (0:ℝ) (Real.pi/2)) (hc₁₁ : c₁₁∈Set.Icc (0:ℝ) (Real.pi/2))
    (hD₀₀ : D x a (Real.cos c₀₀)≤4) (hD₀₁ : D x b (Real.cos c₀₁)≤4)
    (hD₁₀ : D y a (Real.cos c₁₀)≤4) (hD₁₁ : D y b (Real.cos c₁₁)≤4)
    (hδ : 0≤δ) (hd : 4≤D (blend t x y) (blend u a b) (Real.cos δ)) :
    blend t (blend u c₀₀ c₀₁) (blend u c₁₀ c₁₁) ≤ δ := by
  have hp : (0:ℝ)<2 := by norm_num
  have hx' := hp.trans_le hx
  have hy' := hp.trans_le hy
  have ha' := hp.trans_le ha
  have hb' := hp.trans_le hb
  have hB := between_two ha hb hu
  have hA := between_two hx hy ht
  have hqx : q x (blend u a b) ≤ Real.cos (blend u c₀₀ c₀₁) := calc
    _ = q (blend u a b) x := q_swap _ _
    _ ≤ blend u (q a x) (q b x) := q_blend hu ha' hb' hx
    _ = blend u (q x a) (q x b) := by rw [q_swap a x,q_swap b x]
    _ ≤ blend u (Real.cos c₀₀) (Real.cos c₀₁) :=
      blend_mono hu (q_le_cos_from_chord hx' ha' hD₀₀) (q_le_cos_from_chord hx' hb' hD₀₁)
    _ ≤ _ := cos_blend hu hc₀₀ hc₀₁
  have hqy : q y (blend u a b) ≤ Real.cos (blend u c₁₀ c₁₁) := calc
    _ = q (blend u a b) y := q_swap _ _
    _ ≤ blend u (q a y) (q b y) := q_blend hu ha' hb' hy
    _ = blend u (q y a) (q y b) := by rw [q_swap a y,q_swap b y]
    _ ≤ blend u (Real.cos c₁₀) (Real.cos c₁₁) :=
      blend_mono hu (q_le_cos_from_chord hy' ha' hD₁₀) (q_le_cos_from_chord hy' hb' hD₁₁)
    _ ≤ _ := cos_blend hu hc₁₀ hc₁₁
  have hq : Real.cos δ ≤ q (blend t x y) (blend u a b) := by
    unfold q
    have ha0 := hp.trans_le hA
    have hb0 := hp.trans_le hB
    apply (le_div_iff₀ (by positivity : 0<2*blend t x y*blend u a b)).2
    unfold D at hd
    nlinarith only [hd]
  have h0 := blend_half hu hc₀₀ hc₀₁
  have h1 := blend_half hu hc₁₀ hc₁₁
  have H : Real.cos δ≤Real.cos (blend t (blend u c₀₀ c₀₁) (blend u c₁₀ c₁₁)) := calc
    _ ≤ _ := hq
    _ ≤ blend t (q x (blend u a b)) (q y (blend u a b)) := q_blend ht hx' hy' hB
    _ ≤ blend t (Real.cos (blend u c₀₀ c₀₁)) (Real.cos (blend u c₁₀ c₁₁)) := blend_mono ht hqx hqy
    _ ≤ _ := cos_blend ht h0 h1
  by_contra! hn
  have h2 := (blend_half ht h0 h1).2.trans (by linarith only [Real.pi_pos] : Real.pi/2≤Real.pi)
  exact (not_lt_of_ge H) (Real.cos_lt_cos_of_nonneg_of_le_pi hδ h2 hn)

theorem mccormick {t u p x y d : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hu : u∈Set.Icc (0:ℝ) 1) :
    (if 0≤d then max (p+x*t+y*u) (p-d+(x+d)*t+(y+d)*u)
     else max (p+(x+d)*t+y*u) (p+x*t+(y+d)*u))
      ≤ p+x*t+y*u+d*t*u := by
  by_cases hd : 0≤d
  · rw [if_pos hd]
    apply max_le
    · nlinarith only [mul_nonneg (mul_nonneg hd ht.1) hu.1]
    · nlinarith only [mul_nonneg (mul_nonneg hd (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr hu.2)]
  · rw [if_neg hd]
    have hd0 : 0≤-d := neg_nonneg.mpr (le_of_not_ge hd)
    apply max_le
    · nlinarith only [mul_nonneg (mul_nonneg hd0 ht.1) (sub_nonneg.mpr hu.2)]
    · nlinarith only [mul_nonneg (mul_nonneg hd0 hu.1) (sub_nonneg.mpr ht.2)]

#print axioms A023393V15Bilinear.gap_bilinear
#print axioms A023393V15Bilinear.mccormick
end
end A023393V15Bilinear


namespace A023393V15Farkas
noncomputable section
open scoped BigOperators

/-- A nonnegative combination of rows whose box minimum exceeds its right
side is a checked contradiction, independent of how the weights were found. -/
theorem box_certificate {m n : ℕ} (A : Fin m → Fin n → ℝ) (b w : Fin m → ℝ)
    (L H x : Fin n → ℝ) (hw : ∀ j, 0≤w j)
    (hx : ∀ i, L i≤x i ∧ x i≤H i)
    (hAx : ∀ j, (∑ i, A j i*x i)≤b j)
    (hcert : (∑ j, w j*b j) <
      ∑ i, min ((∑ j, w j*A j i)*L i) ((∑ j, w j*A j i)*H i)) : False := by
  let c (i : Fin n) := ∑ j, w j*A j i
  have hU : (∑ i, c i*x i)≤∑ j, w j*b j := calc
    _ = ∑ i : Fin n, ∑ j : Fin m, (w j*A j i)*x i := by
      simp only [c, Finset.sum_mul]
    _ = ∑ j : Fin m, ∑ i : Fin n, (w j*A j i)*x i := Finset.sum_comm
    _ = ∑ j : Fin m, w j*(∑ i : Fin n, A j i*x i) := by
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hAx j) (hw j))
  have hL : (∑ i, min (c i*L i) (c i*H i))≤∑ i, c i*x i := by
    apply Finset.sum_le_sum
    intro i _
    rcases le_total 0 (c i) with hh | hh
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hx i).1 hh)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hx i).2 hh)
  exact (not_le_of_gt hcert) (hL.trans hU)

#print axioms A023393V15Farkas.box_certificate
end
end A023393V15Farkas


set_option autoImplicit false
namespace A023393V15Saturation
noncomputable section

/-- Squared separation at radial lengths a,b and unit-direction inner product z. -/
def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z

def pushed (R T a : ℝ) : ℝ := if T ≤ a then R else a

theorem D_swap (a b z : ℝ) : D a b z = D b a z := by
  unfold D
  ring

theorem pushing_ordered {R T a b z : ℝ}
    (hR : 2 < R) (hT : R - 4/R ≤ T)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ R) (hz : z ≤ 1)
    (hsep : 4 ≤ D a b z) : 4 ≤ D (pushed R T a) (pushed R T b) z := by
  have hRp : 0 < R := by linarith
  have hRne : R ≠ 0 := ne_of_gt hRp
  by_cases hBT : T ≤ b
  · have hAT : T ≤ a := hBT.trans hba
    simp only [pushed, if_pos hAT, if_pos hBT]
    let g : ℝ := 1-2/R^2
    have hg : g ≤ 1 := by
      have hh : 0 ≤ 2/R^2 := by positivity
      dsimp [g]
      linarith
    have inc : 0 ≤ R+a-2*g*b := by
      have hw := mul_nonneg (sub_nonneg.mpr hg) hb
      nlinarith only [ha,hba,hw]
    have step1 : D a b g ≤ D R b g := by
      have hw := mul_nonneg (sub_nonneg.mpr ha) inc
      unfold D
      nlinarith only [hw]
    have ident : D R b g-4 = (R-b)*(R-b-4/R) := by
      dsimp only [g,D]
      field_simp [hRne]
      ring
    have step2 : D R b g ≤ 4 := by
      have hx : 0 ≤ R-b := sub_nonneg.mpr (hba.trans ha)
      have hy : R-b-4/R ≤ 0 := by linarith only [hT,hBT]
      have hw := mul_nonpos_of_nonneg_of_nonpos hx hy
      linarith only [ident,hw]
    have hZ : z ≤ g := by
      by_contra! hn
      have h4R : (4 : ℝ)/R < R :=
        (div_lt_iff₀ hRp).mpr (by nlinarith only [hR,sq_nonneg (R-2)])
      have hbp : 0 < b := by linarith only [hT,hBT,h4R]
      have hap : 0 < a := hbp.trans_le hba
      have hw := mul_pos (mul_pos hap hbp) (sub_pos.mpr hn)
      have hlt : D a b z < D a b g := by unfold D; nlinarith only [hw]
      exact (not_lt_of_ge hsep) (hlt.trans_le (step1.trans step2))
    have eqg : D R R g = 4 := by
      dsimp only [g,D]
      field_simp [hRne]
      ring
    have hw := mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hZ)
    have hdiff : D R R g ≤ D R R z := by
      unfold D
      nlinarith only [hw]
    rw [← eqg]
    exact hdiff
  · by_cases hAT : T ≤ a
    · simp only [pushed, if_pos hAT, if_neg hBT]
      have inc : 0 ≤ R+a-2*z*b := by
        have hw := mul_nonneg (sub_nonneg.mpr hz) hb
        nlinarith only [ha,hba,hw]
      have hw := mul_nonneg (sub_nonneg.mpr ha) inc
      unfold D at *
      nlinarith only [hsep,hw]
    · simpa only [pushed, if_neg hAT, if_neg hBT] using hsep

/-- Moving all radii above a common threshold to R preserves separation 2. -/
theorem pushing_preserves_distance {R T a b z : ℝ}
    (hR : 2 < R) (hT : R - 4/R ≤ T)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ R) (hb : b ≤ R) (hz : z ≤ 1)
    (hsep : 4 ≤ D a b z) : 4 ≤ D (pushed R T a) (pushed R T b) z := by
  rcases le_total b a with h | h
  · exact pushing_ordered hR hT hb0 h ha hz hsep
  · rw [D_swap] at hsep ⊢
    exact pushing_ordered hR hT ha0 h hb hz hsep

abbrev Pt := ℝ × ℝ
def sq (x : Pt) : ℝ := x.1^2+x.2^2
def dot (x y : Pt) : ℝ := x.1*y.1+x.2*y.2
def diff (x y : Pt) : Pt := (x.1-y.1,x.2-y.2)
def scale (a : ℝ) (x : Pt) : Pt := (a*x.1,a*x.2)
def radius (x : Pt) : ℝ := Real.sqrt (sq x)
def unit (x : Pt) : Pt := if radius x = 0 then (1,0) else scale (1/radius x) x
def push (R T : ℝ) (x : Pt) : Pt := scale (pushed R T (radius x)) (unit x)

theorem sq_nonneg (x : Pt) : 0 ≤ sq x := by unfold sq; positivity

theorem radius_sq (x : Pt) : radius x ^ 2 = sq x := Real.sq_sqrt (sq_nonneg x)

theorem sq_scale (a : ℝ) (x : Pt) : sq (scale a x) = a^2 * sq x := by
  simp [sq,scale]
  ring

theorem unit_sq (x : Pt) : sq (unit x) = 1 := by
  by_cases h : radius x = 0
  · norm_num [unit,h,sq]
  · rw [unit, if_neg h, sq_scale, ← radius_sq]
    field_simp [h]

theorem normalized (x : Pt) : scale (radius x) (unit x) = x := by
  by_cases h : radius x = 0
  · have hs := radius_sq x
    rw [h,zero_pow (by decide)] at hs
    have hx : x.1 = 0 := by unfold sq at hs; nlinarith
    have hy : x.2 = 0 := by unfold sq at hs; nlinarith
    rw [unit, if_pos h, h]
    exact Prod.ext (by simpa [scale] using hx.symm) (by simpa [scale] using hy.symm)
  · rw [unit, if_neg h]
    apply Prod.ext
    · change radius x * (1/radius x * x.1) = x.1
      field_simp [h]
    · change radius x * (1/radius x * x.2) = x.2
      field_simp [h]

theorem sq_diff_D (a b : ℝ) (x y : Pt) (hx : sq x = 1) (hy : sq y = 1) :
    sq (diff (scale a x) (scale b y)) = D a b (dot x y) := by
  have hS : sq (diff (scale a x) (scale b y)) = a^2*sq x+b^2*sq y-2*a*b*dot x y := by
    simp [sq,diff,scale,dot]
    ring
  rw [hS,hx,hy]
  simp [D]

theorem unit_dot_le_one (x y : Pt) : dot (unit x) (unit y) ≤ 1 := by
  have h := sq_nonneg (diff (unit x) (unit y))
  have hh : sq (diff (unit x) (unit y)) =
      sq (unit x)+sq (unit y)-2*dot (unit x) (unit y) := by
    simp [sq,diff,dot]
    ring
  rw [hh,unit_sq,unit_sq] at h
  linarith only [h]

/-- Saturation of real planar centers is valid with arbitrary input symmetry. -/
theorem saturated_separation (R T : ℝ) (p q : Pt)
    (hR : 2 < R) (hT : R-4/R ≤ T)
    (hp : radius p ≤ R) (hq : radius q ≤ R) (hsep : 4 ≤ sq (diff p q)) :
    4 ≤ sq (diff (push R T p) (push R T q)) := by
  rw [push,push,sq_diff_D _ _ _ _ (unit_sq p) (unit_sq q)]
  apply pushing_preserves_distance hR hT (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hp hq
    (unit_dot_le_one p q)
  have h := sq_diff_D (radius p) (radius q) (unit p) (unit q) (unit_sq p) (unit_sq q)
  rw [normalized,normalized] at h
  exact h ▸ hsep

theorem saturated_stays_inside (R T : ℝ) (p : Pt)
    (hR : 0 ≤ R) (hp : radius p ≤ R) : sq (push R T p) ≤ R^2 := by
  unfold push
  rw [sq_scale,unit_sq,mul_one]
  by_cases h : T ≤ radius p
  · simp [pushed,h]
  · rw [pushed,if_neg h]
    have hr : 0 ≤ radius p := Real.sqrt_nonneg _
    have hd := mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hR hr)
    nlinarith only [hd]

#print axioms A023393V15Saturation.pushing_preserves_distance
#print axioms A023393V15Saturation.saturated_separation
#print axioms A023393V15Saturation.saturated_stays_inside

def neg (p : Pt) : Pt := (-p.1,-p.2)

theorem sq_neg (p : Pt) : sq (neg p) = sq p := by
  simp [sq,neg]

theorem radius_neg (p : Pt) : radius (neg p) = radius p := by
  rw [radius,radius,sq_neg]

theorem scale_neg (a : ℝ) (p : Pt) : scale a (neg p) = neg (scale a p) := by
  apply Prod.ext <;> simp [scale,neg]

theorem opposite_input_radius (p : Pt) (h : 4 ≤ sq (diff p (neg p))) : 1 ≤ radius p := by
  have hs : sq (diff p (neg p)) = 4 * sq p := by
    simp [sq,diff,neg]
    ring
  rw [hs,← radius_sq] at h
  have hr : 0 ≤ radius p := Real.sqrt_nonneg _
  by_contra! hlt
  have hh := mul_pos (sub_pos.mpr hlt) (show 0 < 1+radius p by linarith only [hr])
  nlinarith only [h,hh]

theorem unit_neg (p : Pt) (h : radius p ≠ 0) : unit (neg p) = neg (unit p) := by
  unfold unit
  rw [radius_neg,if_neg h,if_neg h,scale_neg]

theorem push_neg (R T : ℝ) (p : Pt) (h : radius p ≠ 0) :
    push R T (neg p) = neg (push R T p) := by
  unfold push
  rw [radius_neg,unit_neg _ h,scale_neg]

theorem normalized_pushed_radius (R T : ℝ) (p : Pt) (hR0 : 0 ≤ R) :
    radius (push R T p) = pushed R T (radius p) := by
  change Real.sqrt (sq (scale (pushed R T (radius p)) (unit p))) = pushed R T (radius p)
  rw [sq_scale,unit_sq,mul_one,Real.sqrt_sq_eq_abs]
  apply abs_of_nonneg
  by_cases h : T ≤ radius p
  · rwa [pushed,if_pos h]
  · rw [pushed,if_neg h]
    exact Real.sqrt_nonneg (sq p)

#print axioms A023393V15Saturation.opposite_input_radius
#print axioms A023393V15Saturation.push_neg
#print axioms A023393V15Saturation.normalized_pushed_radius


theorem radius_of_sq_bound (x : Pt) {R : ℝ} (hR : 0 ≤ R) (h : sq x ≤ R^2) :
    radius x ≤ R := by
  have hn : 0 ≤ radius x := Real.sqrt_nonneg _
  have hx := radius_sq x
  by_contra! hg
  have hprod := mul_pos (sub_pos.mpr hg)
    (show 0 < radius x + R by linarith only [hR,hg])
  nlinarith only [h,hx,hprod]

theorem unit_snd_nonneg (x : Pt) (h : 0 ≤ x.2) : 0 ≤ (unit x).2 := by
  by_cases hr : radius x = 0
  · simp [unit,hr]
  · rw [unit,if_neg hr]
    have hrad : 0 ≤ radius x := Real.sqrt_nonneg _
    change 0 ≤ (1/radius x)*x.2
    exact mul_nonneg (div_nonneg (by norm_num) hrad) h

theorem unit_in_interval (u : Pt) (hu : sq u = 1) : -1 ≤ u.1 ∧ u.1 ≤ 1 := by
  have hb : u.1^2 ≤ 1 := by unfold sq at hu; nlinarith only [hu, _root_.sq_nonneg u.2]
  constructor
  · by_contra! h
    have hp := mul_pos (show 0 < -(u.1+1) by linarith only [h])
      (show 0 < 1-u.1 by linarith only [h])
    nlinarith only [hp,hb]
  · by_contra! h
    have hp := mul_pos (show 0 < u.1-1 by linarith only [h])
      (show 0 < 1+u.1 by linarith only [h])
    nlinarith only [hp,hb]

def argUpper (u : Pt) : ℝ := Real.arccos u.1

theorem upper_polar (u : Pt) (hu : sq u = 1) (hy : 0 ≤ u.2) :
    u = (Real.cos (argUpper u), Real.sin (argUpper u)) := by
  have hb := unit_in_interval u hu
  apply Prod.ext
  · exact (Real.cos_arccos hb.1 hb.2).symm
  · change u.2 = Real.sin (Real.arccos u.1)
    rw [Real.sin_arccos]
    have hs : 1-u.1^2 = u.2^2 := by unfold sq at hu; linarith only [hu]
    rw [hs,Real.sqrt_sq_eq_abs,abs_of_nonneg hy]

theorem dot_polar_eq (u v : Pt) (hu : sq u = 1) (hv : sq v = 1)
    (huy : 0 ≤ u.2) (hvy : 0 ≤ v.2) :
    dot u v = Real.cos (argUpper v - argUpper u) := by
  have eu := upper_polar u hu huy
  have ev := upper_polar v hv hvy
  have hu1 := congrArg Prod.fst eu
  have hu2 := congrArg Prod.snd eu
  have hv1 := congrArg Prod.fst ev
  have hv2 := congrArg Prod.snd ev
  simp only [dot,Real.cos_sub]
  rw [hu1,hu2,hv1,hv2]
  ring

theorem dot_neg_right (u v : Pt) : dot u (neg v) = -dot u v := by
  simp [dot,neg]
  ring

/-- Direct transformation of the H1 geometry into sorted-angle-ready projective coordinates. -/
theorem antipodal_to_polar {n : ℕ} (R T : ℝ) (p : Fin n → Bool → Pt)
    (hR : 2 < R) (hT : R-4/R ≤ T)
    (hrad : ∀ i b, sq (p i b) ≤ R^2)
    (hsep : ∀ i j b c, i ≠ j ∨ b ≠ c → 4 ≤ sq (diff (p i b) (p j c)))
    (hanti : ∀ i b, p i (!b) = neg (p i b)) :
    ∃ r θ : Fin n → ℝ,
      (∀ i, 1 ≤ r i ∧ r i ≤ R ∧ (r i < T ∨ r i = R)) ∧
      (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) ∧
      (∀ i j, i ≠ j →
        4 ≤ D (r i) (r j) (Real.cos (θ j - θ i)) ∧
        4 ≤ D (r i) (r j) (-Real.cos (θ j - θ i))) := by
  let b (i : Fin n) : Bool := if 0 ≤ (p i false).2 then false else true
  let x (i : Fin n) := p i (b i)
  let u (i : Fin n) := unit (x i)
  let r (i : Fin n) := pushed R T (radius (x i))
  let θ (i : Fin n) := argUpper (u i)
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hi (i : Fin n) : radius (x i) ≤ R := radius_of_sq_bound _ hR0 (hrad i (b i))
  have ho (i : Fin n) : 1 ≤ radius (x i) := by
    have hne : b i ≠ !b i := by cases b i <;> decide
    apply opposite_input_radius
    change 4 ≤ sq (diff (p i (b i)) (neg (p i (b i))))
    rw [← hanti i (b i)]
    exact hsep i i (b i) (!(b i)) (Or.inr hne)
  have hneg (i : Fin n) : radius (x i) ≠ 0 := by have hh := ho i; linarith only [hh]
  have hxY (i : Fin n) : 0 ≤ (x i).2 := by
    by_cases h : 0 ≤ (p i false).2
    · exact (show 0 ≤ (p i (b i)).2 by simpa only [b,if_pos h] using h)
    · change 0 ≤ (p i (b i)).2
      simp only [b, if_neg h]
      have hh : p i true = neg (p i false) := hanti i false
      rw [hh]
      exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))
  have huY (i : Fin n) : 0 ≤ (u i).2 := unit_snd_nonneg _ (hxY i)
  refine ⟨r,θ,?_,?_,?_⟩
  · intro i
    by_cases hu : T ≤ radius (x i)
    · have he : r i = R := if_pos hu
      rw [he]
      exact ⟨by linarith only [hR],le_rfl,Or.inr rfl⟩
    · have he : r i = radius (x i) := if_neg hu
      rw [he]
      exact ⟨ho i,hi i,Or.inl (lt_of_not_ge hu)⟩
  · intro i
    exact ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  · intro i j h
    have d0 := saturated_separation R T (x i) (x j) hR hT (hi i) (hi j)
      (hsep _ _ _ _ (Or.inl h))
    have hh : radius (neg (x j)) ≤ R := by rw [radius_neg]; exact hi j
    have hs : 4 ≤ sq (diff (x i) (neg (x j))) := by
      change 4 ≤ sq (diff (p i (b i)) (neg (p j (b j))))
      rw [← hanti j (b j)]
      exact hsep _ _ _ _ (Or.inl h)
    have d1 := saturated_separation R T (x i) (neg (x j)) hR hT (hi i) hh hs
    rw [push_neg _ _ _ (hneg j)] at d1
    have eDot : dot (u i) (u j) = Real.cos (θ j-θ i) :=
      dot_polar_eq _ _ (unit_sq _) (unit_sq _) (huY i) (huY j)
    refine ⟨?_,?_⟩
    · change 4 ≤ sq (diff (scale (r i) (u i)) (scale (r j) (u j))) at d0
      rwa [sq_diff_D _ _ _ _ (unit_sq _) (unit_sq _),eDot] at d0
    · change 4 ≤ sq (diff (scale (r i) (u i)) (neg (scale (r j) (u j)))) at d1
      rw [← scale_neg,sq_diff_D _ _ _ _ (unit_sq _) (by rw [sq_neg,unit_sq]),
        dot_neg_right,eDot] at d1
      exact d1

#print axioms A023393V15Saturation.antipodal_to_polar



end
end A023393V15Saturation


namespace A023393V15Seven
noncomputable section
open scoped BigOperators
open A023393V15AngleTick6 A023393V15M5

def R : ℝ := 3280/1000
def T : ℝ := 2061/1000
noncomputable def tick (k : ℕ) : ℝ := k*Real.pi/1000000
noncomputable def weight (k : ℤ) : ℝ := k*Real.pi/1000000

theorem rad_lit (a : ℕ) : rad a = (a:ℝ)/1000 := rfl
theorem tick_eq_weight (a : ℕ) : tick a = weight a := by simp [tick,weight]
theorem tick_pos {k : ℕ} (h : 0<k) : 0<tick k :=
  div_pos (mul_pos (by exact_mod_cast h) Real.pi_pos) (by norm_num)
theorem tick_le_pi {k : ℕ} (h : k≤1000000) : tick k≤Real.pi := by
  have hh : (k:ℝ)≤1000000 := by exact_mod_cast h
  have hm := mul_nonneg (sub_nonneg.mpr hh) Real.pi_pos.le
  unfold tick
  nlinarith only [hm]

theorem weighted_circle {ι : Type} [Fintype ι] (θ w : ι → ℝ)
    (hN : 2≤Fintype.card ι)
    (hg : ∀ i j, i≠j → θ i≤θ j →
      (w i+w j)/2 ≤ θ j-θ i ∧ (w i+w j)/2 ≤ Real.pi-(θ j-θ i)) :
    (∑ i, w i)≤Real.pi := by
  let n := Fintype.card ι-2
  have hn : Fintype.card ι=n+2 := by dsimp only [n]; omega
  let e : Fin (n+2) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let u (i : Fin (n+2)) := w (e i)/2
  have hd := A023393V15Assignment.circular_assignment (θ ∘ e) Real.pi u u (by
    intro i j hi hj
    have hh := hg (e i) (e j) (fun h => hi (e.injective h)) hj
    dsimp only [u,Function.comp_apply]
    constructor <;> linarith only [hh.1,hh.2])
  rw [← Finset.sum_add_distrib] at hd
  have he (i : Fin (n+2)) : u i+u i=w (e i) := by dsimp only [u]; ring
  simp only [he,Equiv.sum_comp] at hd
  exact hd

theorem weighted_set (S : Finset (Fin 7)) (θ w : Fin 7 → ℝ)
    (hN : 2≤S.card)
    (hg : ∀ i∈S, ∀ j∈S, i≠j → θ i≤θ j →
      (w i+w j)/2 ≤ θ j-θ i ∧ (w i+w j)/2 ≤ Real.pi-(θ j-θ i)) :
    (∑ i ∈ S, w i)≤Real.pi := by
  have hh := weighted_circle (fun i : S => θ i.1) (fun i : S => w i.1)
    (by simpa only [Fintype.card_coe] using hN) (by
      intro i j hne ho
      exact hg i.1 i.2 j.1 j.2 (fun h => hne (Subtype.ext h)) ho)
  rw [Finset.univ_eq_attach,Finset.sum_attach] at hh
  exact hh

def rows : TickTable :=
  .node ⟨1867,3280,184642⟩
   (.node ⟨1414,3280,106883⟩ (.node ⟨1000,2061,402059⟩ .empty .empty)
    (.node ⟨1867,2061,338759⟩ .empty .empty))
   (.node ⟨2061,3280,197255⟩ (.node ⟨2061,2061,322497⟩ .empty .empty)
    (.node ⟨3280,3280,197230⟩ .empty .empty))

theorem rows_checked : tableOK rows=true := by decide

noncomputable def gap (w x y : ℝ) : Prop :=
  w≤y-x ∧ w≤Real.pi-(y-x)

theorem gap_mono {u v x y : ℝ} (h : u≤v) (hv : gap v x y) : gap u x y :=
  ⟨h.trans hv.1,h.trans hv.2⟩

theorem getGap {A B H k : ℕ} {a b x y : ℝ}
    (hpos : 0 < k) (hA : k≤look rows A H) (hB : k≤look rows B H)
    (hav : 0<a) (hab : a≤b) (hb : b≤rad H)
    (ha : rad A≤a ∧ a≤rad B) (hx : 0≤x) (hy : y≤Real.pi) (hxy : x≤y)
    (hD : 4≤D a b (Real.cos (y-x)) ∧ 4≤D a b (-Real.cos (y-x))) :
    gap (tick k) x y := by
  have ha' := read_bound rows_checked hpos hA
  have hb' := read_bound rows_checked hpos hB
  have ht := ordered_box_gaps hav hab hb ha
    ⟨sub_nonneg.mpr hxy,by linarith only [hx,hy]⟩ ha'.1 ha'.2 hb'.2 hD
  exact ⟨ht.1,by unfold tick; linarith only [ht.2]⟩

theorem gap_of_unordered {A B H k : ℕ} {a b x y : ℝ}
    (hpos : 0<k) (hA : k≤look rows A H) (hB : k≤look rows B H)
    (ha0 : 0<a) (hb0 : 0<b) (hl : rad A≤min a b ∧ min a b≤rad B)
    (hu : max a b≤rad H) (hx : 0≤x) (hy : y≤Real.pi) (hxy : x≤y)
    (hD : 4≤D a b (Real.cos (y-x)) ∧ 4≤D a b (-Real.cos (y-x))) :
    gap (tick k) x y := by
  rcases le_total a b with h | h
  · exact getGap hpos hA hB ha0 h (by simpa only [max_eq_right h] using hu)
      (by simpa only [min_eq_left h] using hl) hx hy hxy hD
  · have hf : 4≤D b a (Real.cos (y-x)) ∧ 4≤D b a (-Real.cos (y-x)) := by
      simpa only [D_swap b a] using hD
    exact getGap hpos hA hB hb0 h (by simpa only [max_eq_left h] using hu)
      (by simpa only [min_eq_right h] using hl) hx hy hxy hf

theorem tick_lt_from_int {a b : ℕ} (h : a<b) : tick a<tick b := by
  have h' : (a:ℝ)<(b:ℝ) := by exact_mod_cast h
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h' Real.pi_pos) (by norm_num)
theorem mid_le {a b : ℤ} {k : ℕ} (h : a+b≤2*(k:ℤ)) :
    (weight a+weight b)/2≤tick k := by
  have h' : (a:ℝ)+(b:ℝ)≤2*(k:ℝ) := by exact_mod_cast h
  have hm := mul_nonneg (sub_nonneg.mpr h') Real.pi_pos.le
  unfold weight tick
  nlinarith only [hm]

theorem outside_cap (r θ : Fin 7 → ℝ) (S : Finset (Fin 7))
    (hR : ∀ i∈S, r i=R) (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤D (r i) (r j) (-Real.cos (θ j-θ i))) : S.card < 6 := by
  by_contra! hc
  have hg := weighted_set S θ (fun _ => tick 197230) (by omega) (by
    intro i hi j hj hne horder
    have hD' := hD i j hne
    rw [hR i hi,hR j hj] at hD'
    have H := getGap (A:=3280) (B:=3280) (H:=3280) (k:=197230)
      (by decide) (by decide) (by decide) (by norm_num [R])
      (by rfl : R≤R) (by norm_num [R,rad]) (by norm_num [R,rad])
      (hθ i).1 (hθ j).2 horder hD'
    simpa only [add_self_div_two,gap] using H)
  rw [Finset.sum_const,nsmul_eq_mul] at hg
  have hC : (6:ℝ)≤(S.card:ℝ) := by exact_mod_cast hc
  have ht := mul_le_mul_of_nonneg_right hC (tick_pos (k:=197230) (by decide)).le
  unfold tick at ht
  unfold tick at hg
  nlinarith only [hg,ht,Real.pi_pos]

theorem inside_cap (r θ : Fin 7 → ℝ) (S : Finset (Fin 7))
    (hR : ∀ i∈S, 1≤r i ∧ r i≤T) (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤D (r i) (r j) (-Real.cos (θ j-θ i))) : S.card < 4 := by
  by_contra! hc
  have hg := weighted_set S θ (fun _ => tick 322497) (by omega) (by
    intro i hi j hj hne horder
    have ha := hR i hi
    have hb := hR j hj
    have H := gap_of_unordered (A:=1000) (B:=2061) (H:=2061) (k:=322497)
      (by decide) (by decide) (by decide)
      ((by norm_num : (0:ℝ)<1).trans_le ha.1) ((by norm_num : (0:ℝ)<1).trans_le hb.1)
      (by rw [show rad 1000=1 by norm_num [rad]]
          exact ⟨le_min ha.1 hb.1,(min_le_left _ _).trans ha.2⟩)
      (max_le ha.2 hb.2)
      (hθ i).1 (hθ j).2 horder (hD i j hne)
    simpa only [add_self_div_two,gap] using H)
  rw [Finset.sum_const,nsmul_eq_mul] at hg
  have hC : (4:ℝ)≤(S.card:ℝ) := by exact_mod_cast hc
  have ht := mul_le_mul_of_nonneg_right hC (tick_pos (k:=322497) (by decide)).le
  unfold tick at ht
  unfold tick at hg
  nlinarith only [hg,ht,Real.pi_pos]

#print axioms A023393V15Seven.rows_checked
#print axioms A023393V15Seven.getGap
#print axioms A023393V15Seven.weighted_set
#print axioms A023393V15Seven.outside_cap
#print axioms A023393V15Seven.inside_cap
end
end A023393V15Seven


namespace A023393V15Seven
noncomputable section
open scoped BigOperators
open A023393V15AngleTick6 A023393V15M5

def AngleData (r θ : Fin 7 → ℝ) : Prop :=
  (∀ i, 1 ≤ r i) ∧ (∀ i, 0≤θ i ∧ θ i≤Real.pi) ∧
  (∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
    4≤D (r i) (r j) (-Real.cos (θ j-θ i)))

theorem dataGap {r θ : Fin 7 → ℝ} (H : AngleData r θ)
    {i j : Fin 7} (hne : i≠j) (ho : θ i≤θ j)
    {A B M k : ℕ} (hk : 0<k) (hA : k≤look rows A M) (hB : k≤look rows B M)
    (hl : rad A≤min (r i) (r j) ∧ min (r i) (r j)≤rad B)
    (hu : max (r i) (r j)≤rad M) :
    gap (tick k) (θ i) (θ j) :=
  gap_of_unordered hk hA hB
    ((by norm_num : (0:ℝ)<1).trans_le (H.1 i))
    ((by norm_num : (0:ℝ)<1).trans_le (H.1 j))
    hl hu (H.2.1 i).1 (H.2.1 j).2 ho (H.2.2 i j hne)

theorem outerGap {r θ : Fin 7 → ℝ} (H : AngleData r θ)
    {i j : Fin 7} (hne : i≠j) (ho : θ i≤θ j) (hi : r i=R) (hj : r j=R) :
    gap (tick 197230) (θ i) (θ j) := by
  apply dataGap H hne ho (A:=3280) (B:=3280) (M:=3280) (by decide) (by decide) (by decide)
  · rw [hi,hj,min_self]; norm_num [rad,R]
  · rw [hi,hj,max_self]; norm_num [rad,R]

theorem innerGap {r θ : Fin 7 → ℝ} (H : AngleData r θ)
    {i j : Fin 7} (hne : i≠j) (ho : θ i≤θ j) (hi : r i≤T) (hj : r j≤T) :
    gap (tick 322497) (θ i) (θ j) := by
  apply dataGap H hne ho (A:=1000) (B:=2061) (M:=2061) (by decide) (by decide) (by decide)
  · rw [show rad 1000=1 by norm_num [rad]]
    exact ⟨le_min (H.1 i) (H.1 j),(min_le_left _ _).trans hi⟩
  · exact max_le hi hj

theorem smallInnerGap {r θ : Fin 7 → ℝ} (H : AngleData r θ)
    {i j : Fin 7} (hne : i≠j) (ho : θ i≤θ j) (hi : r i≤T) (hj : r j≤T)
    (hsmall : r i≤rad 1867 ∨ r j≤rad 1867) :
    gap (tick 338759) (θ i) (θ j) := by
  apply dataGap H hne ho (A:=1000) (B:=1867) (M:=2061) (by decide) (by decide) (by decide)
  · constructor
    · rw [show rad 1000=1 by norm_num [rad]]
      exact le_min (H.1 i) (H.1 j)
    · exact min_le_iff.mpr hsmall
  · exact max_le hi hj

theorem crossGap {r θ : Fin 7 → ℝ} (H : AngleData r θ)
    {i j : Fin 7} (hne : i≠j) (ho : θ i≤θ j)
    {A k : ℕ} (hk : 0<k) (hA : k≤look rows A 3280) (hT : k≤look rows 2061 3280)
    (hi : (rad A≤r i ∧ r i≤T ∧ r j=R) ∨ (rad A≤r j ∧ r j≤T ∧ r i=R)) :
    gap (tick k) (θ i) (θ j) := by
  have hTR : T≤R := by norm_num [T,R]
  apply dataGap H hne ho (A:=A) (B:=2061) (M:=3280) hk hA hT
  · rcases hi with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · rw [h2,min_eq_left (h1.trans hTR)]
      exact ⟨h0,h1⟩
    · rw [h2,min_eq_right (h1.trans hTR)]
      exact ⟨h0,h1⟩
  · rcases hi with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · rw [h2,max_eq_right (h1.trans hTR)]
      exact le_rfl
    · rw [h2,max_eq_left (h1.trans hTR)]
      exact le_rfl

def firstThree : Finset (Fin 7) := {0,1,2}
def firstFour : Finset (Fin 7) := {0,1,2,3}
def outerExceptZero : Finset (Fin 7) := {1,2,3,4,5,6}
def allSeven : Finset (Fin 7) := {0,1,2,3,4,5,6}
theorem idx_firstThree : ∀ (i : Fin 7), i ∈ firstThree ↔ i.val<3 := by decide
theorem idx_firstFour : ∀ (i : Fin 7), i ∈ firstFour ↔ i≤3 := by decide
theorem idx_outerExcept : ∀ (i : Fin 7), i ∈ outerExceptZero ↔ 1 ≤ i := by decide

theorem four_outer_case {r θ : Fin 7 → ℝ} (H : AngleData r θ) (hm : Monotone r)
    (hI : ∀ i : Fin 7, i.val<3 → r i≤T)
    (hO : ∀ i : Fin 7, 3 ≤ i.val → r i=R) : False := by
  by_cases hs : r 0 ≤ rad 1867
  · let w (i : Fin 7) := if i=0 then weight 355021 else weight 322497
    have hW := weighted_set firstThree θ w (by decide) (by
      intro i hi j hj hn ho
      have hi' := hI i ((idx_firstThree i).1 hi)
      have hj' := hI j ((idx_firstThree j).1 hj)
      by_cases ha : i=0
      · have hb : j≠0 := fun h => hn (ha.trans h.symm)
        have hf := smallInnerGap H hn ho hi' hj' (Or.inl (by simpa only [ha] using hs))
        apply gap_mono _ hf
        simp only [w,if_pos ha,if_neg hb]
        exact mid_le (by decide)
      · by_cases hb : j=0
        · have hf := smallInnerGap H hn ho hi' hj' (Or.inr (by simpa only [hb] using hs))
          apply gap_mono _ hf
          simp only [w,if_neg ha,if_pos hb]
          exact mid_le (by decide)
        · have hf := innerGap H hn ho hi' hj'
          apply gap_mono _ hf
          simp only [w,if_neg ha,if_neg hb]
          exact mid_le (by decide))
    have hsum : (∑ i ∈ firstThree, w i) = weight 1000015 := by
      unfold firstThree
      rw [Finset.sum_insert (by decide : (0:Fin 7)∉({1,2} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (1:Fin 7)∉({2} : Finset (Fin 7)))]
      rw [Finset.sum_singleton]
      norm_num [w,weight,Fin.val_natCast]
      rw [if_neg (by decide : (2:Fin 7)≠0)]
      ring
    rw [hsum] at hW
    unfold weight at hW
    nlinarith only [hW,Real.pi_pos]
  · let w (i : Fin 7) := if i.val<3 then weight 172054 else weight 197230
    have big (i : Fin 7) : rad 1867 ≤ r i :=
      (le_of_not_ge hs).trans (hm (Fin.zero_le i))
    have hW := weighted_set allSeven θ w (by decide) (by
      intro i _ j _ hn ho
      by_cases ha : i.val<3 <;> by_cases hb : j.val<3
      · apply gap_mono _ (innerGap H hn ho (hI i ha) (hI j hb))
        simp only [w,if_pos ha,if_pos hb]
        exact mid_le (by decide)
      · apply gap_mono _ (crossGap H hn ho (A:=1867) (k:=184642)
          (by decide) (by decide) (by decide) (Or.inl ⟨big i,hI i ha,hO j (le_of_not_gt hb)⟩))
        simp only [w,if_pos ha,if_neg hb]
        exact mid_le (by decide)
      · apply gap_mono _ (crossGap H hn ho (A:=1867) (k:=184642)
          (by decide) (by decide) (by decide) (Or.inr ⟨big j,hI j hb,hO i (le_of_not_gt ha)⟩))
        simp only [w,if_neg ha,if_pos hb]
        exact mid_le (by decide)
      · apply gap_mono _ (outerGap H hn ho (hO i (le_of_not_gt ha)) (hO j (le_of_not_gt hb)))
        simp only [w,if_neg ha,if_neg hb]
        exact mid_le (by decide))
    have hsum : (∑ i ∈ allSeven, w i) = weight 1305082 := by
      unfold allSeven
      rw [Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (4:Fin 7)∉({5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (5:Fin 7)∉({6} : Finset (Fin 7)))]
      rw [Finset.sum_singleton]
      norm_num [w,weight,Fin.val_natCast]
      ring
    rw [hsum] at hW
    unfold weight at hW
    nlinarith only [hW,Real.pi_pos]

theorem five_outer_case {r θ : Fin 7 → ℝ} (H : AngleData r θ) (hm : Monotone r)
    (hI : r 1≤T) (hO : ∀ i : Fin 7, 2 ≤ i.val → r i=R) : False := by
  by_cases hbig : rad 1414 ≤ r 1
  · let w (i : Fin 7) := if i=1 then weight 16536 else weight 197230
    have aux (i : Fin 7) (hi : i∈outerExceptZero) (hne : i≠1) : r i=R := by
      apply hO
      have hval : (1:ℕ) ≤ i.val := (idx_outerExcept i).1 hi
      have hg : i.val≠1 := fun h => hne (Fin.ext h)
      omega
    have hW := weighted_set outerExceptZero θ w (by decide) (by
      intro i hi j hj hn ho
      by_cases ha : i=1
      · have hb : j≠1 := fun h => hn (ha.trans h.symm)
        apply gap_mono _ (crossGap H hn ho (A:=1414) (k:=106883)
          (by decide) (by decide) (by decide)
          (Or.inl ⟨by simpa only [ha] using hbig,by simpa only [ha] using hI,aux j hj hb⟩))
        simp only [w,if_pos ha,if_neg hb]
        exact mid_le (by decide)
      · by_cases hb : j=1
        · apply gap_mono _ (crossGap H hn ho (A:=1414) (k:=106883)
            (by decide) (by decide) (by decide)
            (Or.inr ⟨by simpa only [hb] using hbig,by simpa only [hb] using hI,aux i hi ha⟩))
          simp only [w,if_neg ha,if_pos hb]
          exact mid_le (by decide)
        · apply gap_mono _ (outerGap H hn ho (aux i hi ha) (aux j hj hb))
          simp only [w,if_neg ha,if_neg hb]
          exact mid_le (by decide))
    have hsum : (∑ i ∈ outerExceptZero, w i) = weight 1002686 := by
      unfold outerExceptZero
      rw [Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (4:Fin 7)∉({5,6} : Finset (Fin 7)))]
      rw [Finset.sum_insert (by decide : (5:Fin 7)∉({6} : Finset (Fin 7)))]
      rw [Finset.sum_singleton]
      norm_num [w,weight,Fin.val_natCast]
      rw [if_neg (by decide : (2:Fin 7)≠1),if_neg (by decide : (3:Fin 7)≠1),
        if_neg (by decide : (4:Fin 7)≠1),if_neg (by decide : (5:Fin 7)≠1),if_neg (by decide : (6:Fin 7)≠1)]
      ring
    rw [hsum] at hW
    unfold weight at hW
    nlinarith only [hW,Real.pi_pos]
  · have h0 : r 0 < rad 1414 := (hm (by decide : (0:Fin 7)≤1)).trans_lt (lt_of_not_ge hbig)
    have hd := H.2.2 0 1 (by decide)
    have ht := add_le_add hd.1 hd.2
    have h1 : r 1 < rad 1414 := lt_of_not_ge hbig
    have h2 : 0 < (rad 1414-r 0)*(rad 1414+r 0) :=
      mul_pos (sub_pos.mpr h0) (add_pos (by norm_num [rad]) ((by norm_num : (0:ℝ)<1).trans_le (H.1 0)))
    have h3 : 0 < (rad 1414-r 1)*(rad 1414+r 1) :=
      mul_pos (sub_pos.mpr h1) (add_pos (by norm_num [rad]) ((by norm_num : (0:ℝ)<1).trans_le (H.1 1)))
    norm_num [rad,D] at ht h2 h3
    nlinarith only [ht,h2,h3]

theorem seven_polar_sorted {r θ : Fin 7 → ℝ} (H : AngleData r θ) (hm : Monotone r)
    (hr : ∀ i, r i≤R ∧ (r i<T ∨ r i=R)) : False := by
  have h1 : r 1<T := by
    rcases (hr 1).2 with h | h
    · exact h
    · have hh : ∀ i∈outerExceptZero, r i=R := by
        intro i hi
        exact le_antisymm (hr i).1 (h.symm.trans_le (hm ((idx_outerExcept i).1 hi)))
      have hc := outside_cap r θ outerExceptZero hh H.2.1 H.2.2
      exact ((not_lt_of_ge (by decide : 6 ≤ outerExceptZero.card)) hc).elim
  have h3 : r 3=R := by
    rcases (hr 3).2 with h | h
    · have hh : ∀ i∈firstFour, 1 ≤ r i ∧ r i≤T := by
        intro i hi
        exact ⟨H.1 i,(hm ((idx_firstFour i).1 hi)).trans h.le⟩
      have hc := inside_cap r θ firstFour hh H.2.1 H.2.2
      exact ((not_lt_of_ge (by decide : 4 ≤ firstFour.card)) hc).elim
    · exact h
  by_cases h2 : r 2=R
  · apply five_outer_case H hm h1.le
    intro i hi
    exact le_antisymm (hr i).1 (h2.symm.trans_le (hm (show (2:Fin 7) ≤ i from hi)))
  · have h2' := ((hr 2).2.resolve_right h2).le
    apply four_outer_case H hm
    · intro i hi
      have hi' : i ≤ 2 := by
        change i.val ≤ (2 : Fin 7).val
        rw [show (2 : Fin 7).val = 2 by decide]
        omega
      exact (hm hi').trans h2'
    · intro i hi
      exact le_antisymm (hr i).1 (h3.symm.trans_le (hm (show (3:Fin 7) ≤ i from hi)))

theorem seven_polar {r θ : Fin 7 → ℝ} (H : AngleData r θ)
    (hr : ∀ i, r i≤R ∧ (r i<T ∨ r i=R)) : False := by
  obtain ⟨e,he⟩ := A023393V15Assignment.sorted_enumeration r 7 (Fintype.card_fin _)
  apply seven_polar_sorted (r:=r ∘ e) (θ:=θ ∘ e) _ he (fun i => hr (e i))
  refine ⟨fun i => H.1 (e i),fun i => H.2.1 (e i),?_⟩
  intro i j h
  exact H.2.2 (e i) (e j) (fun hn => h (e.injective hn))

#print axioms A023393V15Seven.four_outer_case
#print axioms A023393V15Seven.five_outer_case
#print axioms A023393V15Seven.seven_polar
end
end A023393V15Seven


namespace A023393V15Seven
open A023393V15AngleTick6
theorem seven_antipodal_at_3280 (p : Fin 7 → Bool → A023393V15Saturation.Pt)
    (hrad : ∀ i b, A023393V15Saturation.sq (p i b) ≤ R^2)
    (hsep : ∀ i j b c, i≠j ∨ b≠c →
      4≤A023393V15Saturation.sq (A023393V15Saturation.diff (p i b) (p j c)))
    (hanti : ∀ i b, p i (!b) = A023393V15Saturation.neg (p i b)) : False := by
  obtain ⟨r,θ,hr,hθ,hD⟩ := A023393V15Saturation.antipodal_to_polar R T p
    (by norm_num [R]) (by norm_num [R,T]) hrad hsep hanti
  exact seven_polar ⟨fun i => (hr i).1,hθ,hD⟩ (fun i => (hr i).2)
#print axioms A023393V15Seven.seven_antipodal_at_3280
end A023393V15Seven


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace A023393Gap
noncomputable section
open scoped BigOperators

def step {n : ℕ} (j : ℕ) : Fin (n+1) ≃ Fin (n+1) :=
  finCycle ⟨j%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def window {n : ℕ} (g : Fin (n+1) → ℝ) (q : ℕ) (i : Fin (n+1)) : ℝ :=
  ∑ j ∈ Finset.range q, g (step j i)

theorem sum_windows {n : ℕ} (g : Fin (n+1) → ℝ) (q : ℕ) :
    (∑ i, window g q i) = (q:ℝ)*(∑ i, g i) := by
  unfold window
  rw [Finset.sum_comm]
  have h (j : ℕ) : (∑ i, g (step j i)) = ∑ i, g i := Equiv.sum_comp (step j) g
  simp only [h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem window_allotted {n : ℕ} {s : Fin (n+1) → ℝ} (hs : ∀ i, 0≤s i)
    {q : ℕ} (hq : q≤n+1) (i : Fin (n+1)) :
    window s q i ≤ ∑ j, s j := by
  let f (a : Fin q) : Fin (n+1) := step a.val i
  have hf : Function.Injective f := by
    intro a b h
    apply Fin.ext
    have hq' (u : Fin q) : u.val< n+1 := u.isLt.trans_le hq
    have hh : i+⟨a.val, hq' a⟩ = i+⟨b.val, hq' b⟩ := by
      simpa only [f,step,finCycle_apply,Nat.mod_eq_of_lt (hq' a),Nat.mod_eq_of_lt (hq' b)] using h
    have he : (⟨a.val,hq' a⟩ : Fin (n+1))=⟨b.val,hq' b⟩ := add_left_cancel hh
    exact congrArg (fun x : Fin (n+1) => x.val) he
  have hx : (∑ a : Fin q, s (f a))≤∑ a, s a := by
    let e : Fin q ↪ Fin (n+1) := ⟨f,hf⟩
    change (∑ a : Fin q, s (e a))≤_
    rw [← Finset.sum_map (Finset.univ : Finset (Fin q)) e s]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hs _)
  have hg : (∑ a : Fin q, s (f a)) = window s q i :=
    Fin.sum_univ_eq_sum_range (fun j => s (step j i)) q
  rwa [hg] at hx

theorem excess_window_sound {n : ℕ} (real baseline : Fin (n+1) → ℝ) (C : ℝ)
    (hR : ∑ i, real i=C) (_hBase : ∀ i, baseline i≤real i)
    (q : ℕ) (E : Fin (n+1) → ℝ) (hE : ∀ i, E i≤window real q i-window baseline q i) :
    (∑ i, E i) ≤ (q:ℝ)*(C-∑ i, baseline i) := by
  have h : (∑ i, E i) ≤ ∑ i, (window real q i-window baseline q i) :=
    Finset.sum_le_sum (fun i _ => hE i)
  rw [Finset.sum_sub_distrib,sum_windows,sum_windows,hR] at h
  rw [mul_sub]
  exact h

theorem individual_excess_sound {n : ℕ} (real baseline : Fin (n+1) → ℝ) (C : ℝ)
    (hR : ∑ i, real i=C) (hBase : ∀ i, baseline i≤real i)
    (q : ℕ) (hq : q≤n+1) (i : Fin (n+1)) {E : ℝ}
    (hE : E≤window real q i-window baseline q i) :
    E≤C-(∑ i, baseline i) := by
  let s (i : Fin (n+1)) := real i-baseline i
  have hs : ∀ i, 0≤s i := fun i => sub_nonneg.mpr (hBase i)
  have ht := window_allotted hs hq i
  unfold window at ht hE
  simp only [s,Finset.sum_sub_distrib,hR] at ht
  exact hE.trans ht

def increasingPath {N : ℕ} (start : Fin N) : List (Fin N) → Prop
  | [] => True
  | a::tail => start< a ∧ increasingPath a tail

def pathSum {N : ℕ} (w : Fin N → Fin N → ℝ) (start : Fin N) : List (Fin N) → ℝ
  | [] => 0
  | a::tail => w start a+pathSum w a tail

def pathLast {N : ℕ} (start : Fin N) : List (Fin N) → Fin N
  | [] => start
  | a::tail => pathLast a tail

theorem forward_path {N : ℕ} (w : Fin N → Fin N → ℝ) (θ : Fin N → ℝ)
    (f : ∀ i j, i< j → w i j≤θ j-θ i) (i : Fin N) (L : List (Fin N))
    (hL : increasingPath i L) :
    pathSum w i L≤ θ (pathLast i L)-θ i := by
  induction L generalizing i with
  | nil => simp [pathSum,pathLast]
  | cons a t ih =>
    have hh := ih a hL.2
    have hd := f i a hL.1
    simp only [pathSum,pathLast]
    linarith only [hh,hd]

theorem split_gap_count (outer : ℕ) (tail : List ℕ) :
    (tail.splitOn outer).length=tail.count outer+1 := by
  induction tail with
  | nil => simp
  | cons a l ih =>
    rw [List.splitOn_cons_eq_if_modifyHead,List.count_cons]
    by_cases ha : a=outer
    · subst a
      simp [ih]
    · have h : (a==outer)=false := beq_eq_false_iff_ne.mpr ha
      obtain ⟨hd,tl,hLt⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil outer l)
      rw [hLt] at ih
      simp [h,hLt]
      simp only [List.length_cons] at ih
      omega

theorem split_gap_flatten (outer : ℕ) (tail : List ℕ) :
    (tail.splitOn outer).flatten=tail.filter (fun x => x != outer) := by
  induction tail with
  | nil => simp
  | cons a l ih =>
    rw [List.splitOn_cons_eq_if_modifyHead]
    by_cases ha : a=outer
    · subst a
      simp [ih]
    · have h : (a==outer)=false := beq_eq_false_iff_ne.mpr ha
      have hf : (a != outer)=true := by simp [bne,h]
      obtain ⟨hd,tl,hLt⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil outer l)
      rw [hLt] at ih
      change hd ++ tl.flatten = _ at ih
      rw [List.filter_cons_of_pos (p:=fun x : ℕ => x != outer) (a:=a) (l:=l) hf]
      simp [h,hLt]
      exact ih

theorem split_gap_views (outer : ℕ) (tail : List ℕ) :
    ∃ G : List (List ℕ), outer::([outer].intercalate G)=outer::tail ∧
      G.length=tail.count outer+1 ∧
      G.flatten=tail.filter (fun x => x != outer) := by
  refine ⟨tail.splitOn outer,?_,split_gap_count outer tail,split_gap_flatten outer tail⟩
  exact congrArg (List.cons outer) (List.intercalate_splitOn outer)


theorem majority_must_touch {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h : 2*S.card>n) : ∃ i, i∈S ∧ p i∈S := by
  classical
  by_contra! hh
  have hsub : S.map p.toEmbedding ⊆ Sᶜ := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_compl.mpr (hh j hj)
  have H := Finset.card_le_card hsub
  rw [Finset.card_map,Finset.card_compl,Fintype.card_fin] at H
  omega

theorem majority_forbids_budget {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h : 2*S.card>n) (hFix : ∀ i, i≠p i) (E : Fin n → Fin n → ℝ) (slack : ℝ)
    (hE : ∀ i∈S, ∀ j∈S, i≠j → slack < E i j)
    (hComp : ∀ i, E i (p i)≤slack) : False := by
  obtain ⟨i,hi,hj⟩ := majority_must_touch p S h
  exact (not_lt_of_ge (hComp i)) (hE i hi (p i) hj (hFix i))

#print axioms A023393Gap.majority_forbids_budget

#print axioms A023393Gap.excess_window_sound
#print axioms A023393Gap.individual_excess_sound
#print axioms A023393Gap.forward_path
#print axioms A023393Gap.split_gap_views
end
end A023393Gap

namespace A023393InnerRange
noncomputable section
open scoped BigOperators
open A023393AngleTick6 A023393Weight A023393M5

theorem reference_tick : tick*(116457:ℝ)≤g (rad 3796) := by
  have hD : D (rad 3796) R (gamma 116457)≤4 :=
    row_to_chord (a:=3796) (b:=5013) (k:=116457) (by decide)
  have h0 : 0<rad 3796 := by norm_num [rad]
  have h1 : rad 3796≤R := by norm_num [rad,R]
  have h := A023393Monge.angle_table_endpoint h0 h1 le_rfl ⟨le_rfl,le_rfl⟩ (by decide) hD hD
  unfold tick g
  linarith only [h]

theorem charge_reference {x : ℝ} (hLo : rad 3796≤x) (hHi : x≤J) :
    tick*(105064:ℝ)≤weight x := by
  have hr : 0<rad 3796 := by norm_num [rad]
  have hn : tick*((116457:ℤ):ℝ)≤g (rad 3796) := by exact reference_tick
  have h := int_charge_from_lower hr hLo hHi hn
  have he : intCharge 116457 = 105064 := by decide
  rwa [he] at h

theorem seven_boundary_interior_lt {m : ℕ} (r θ : Fin m → ℝ) (i : Fin m)
    (hr : ∀ j, 1≤r j) (hCut : ∀ j, r j=R ∨ r j≤J)
    (hθ : ∀ j, 0≤θ j ∧ θ j≤Real.pi)
    (hD : ∀ j l, j≠l → 4≤D (r j) (r l) (Real.cos (θ l-θ j)) ∧
       4≤D (r j) (r l) (-Real.cos (θ l-θ j)))
    (hc : (Finset.univ.filter (fun j => r j=R)).card=7)
    (hi : r i≤J) :
    r i<rad 3796 := by
  classical
  by_contra! hlo
  have hRi : r i≠R := (hi.trans_lt (by norm_num [J,R])).ne
  let z (j : Fin m) : ℤ :=
    (if r j=R then 127850 else 0) + (if j=i then 105064 else 0)
  have hz (j : Fin m) : tick*(z j:ℝ)≤weight (r j) := by
    by_cases hji : j=i
    · subst j
      have hz0 : z i=105064 := by
        unfold z
        rw [if_neg hRi,if_pos rfl,zero_add]
      rw [hz0,Int.cast_ofNat]
      exact charge_reference hlo hi
    · by_cases hRj : r j=R
      · have h0 : weight R=d := if_pos rfl
        have hz0 : z j=127850 := by
          unfold z
          rw [if_pos hRj,if_neg hji,add_zero]
        rw [hz0,Int.cast_ofNat,hRj,h0]
        exact tick_d.le
      · simpa only [z,if_neg hRj,if_neg hji,add_zero,Int.cast_zero,mul_zero,weight,if_neg hRj] using inner_nonnegative (r j)
  have hb := checked_integer_budget r θ z hr hCut hθ hD hz
  have h1 : (∑ j : Fin m, if r j=R then (127850:ℤ) else 0)=7*127850 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hc]
    norm_num
  have h2 : (∑ j : Fin m, if j=i then (105064:ℤ) else 0)=105064 := by simp
  unfold z at hb
  rw [Finset.sum_add_distrib,h1,h2] at hb
  norm_num at hb

#print axioms A023393InnerRange.seven_boundary_interior_lt
end
end A023393InnerRange

namespace A023393InnerLower
noncomputable section
open A023393V15AngleTick6 A023393V15Saturation A023393V15Seven

theorem seven_no_if_all_small {r θ : Fin 7 → ℝ}
    (hr : ∀ i, 1≤r i) (hR : ∀ i, r i≤A023393V15Seven.R)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4≤A023393V15AngleTick6.D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤A023393V15AngleTick6.D (r i) (r j) (-Real.cos (θ j-θ i))) : False := by
  let rr (i : Fin 7) := pushed A023393V15Seven.R A023393V15Seven.T (r i)
  have hRt : 2<A023393V15Seven.R := by norm_num [A023393V15Seven.R]
  have hT : A023393V15Seven.R-4/A023393V15Seven.R≤A023393V15Seven.T := by
    norm_num [A023393V15Seven.R,A023393V15Seven.T]
  have hL (i : Fin 7) : 0≤r i := (by norm_num : (0:ℝ)≤1).trans (hr i)
  have hro (i : Fin 7) : 1≤rr i ∧ rr i≤A023393V15Seven.R ∧
      (rr i<A023393V15Seven.T ∨ rr i=A023393V15Seven.R) := by
    by_cases hi : A023393V15Seven.T≤r i
    · simp only [rr,pushed,if_pos hi,le_rfl,or_true,and_true]
      linarith only [hRt]
    · simp only [rr,pushed,if_neg hi]
      exact ⟨hr i,hR i,Or.inl (lt_of_not_ge hi)⟩
  apply seven_polar (r:=rr) (θ:=θ) _ (fun i => (hro i).2)
  refine ⟨fun i => (hro i).1,hθ,?_⟩
  intro i j hij
  rcases hD i j hij with ⟨hf,hb⟩
  have hp {z : ℝ} (hz : z≤1) (h : 4≤A023393V15AngleTick6.D (r i) (r j) z) :
      4≤A023393V15AngleTick6.D (rr i) (rr j) z :=
    pushing_preserves_distance hRt hT (hL i) (hL j) (hR i) (hR j) hz h
  exact ⟨hp (Real.cos_le_one _) hf,hp (by linarith only [Real.neg_one_le_cos (θ j-θ i)]) hb⟩

#print axioms A023393InnerLower.seven_no_if_all_small
end
end A023393InnerLower

namespace A023393InnerRange
noncomputable section
open A023393AngleTick6 A023393M5 A023393Weight

theorem seven_prefix_max_gt (r θ : Fin 14 → ℝ) (hm : Monotone r)
    (hr : ∀ i, 1≤r i)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
       4≤D (r i) (r j) (-Real.cos (θ j-θ i))) :
    rad 3280 < r 6 := by
  by_contra! h
  let e (j : Fin 7) : Fin 14 := Fin.castLE (by decide) j
  have he (j : Fin 7) : e j≤6 := by
    apply Fin.mk_le_mk.mpr
    change j.val≤6
    omega
  have hInj : Function.Injective e := Fin.castLE_injective _
  exact A023393InnerLower.seven_no_if_all_small (r:=r ∘ e) (θ:=θ ∘ e)
    (fun i => hr _) (fun i => (hm (he i)).trans h) (fun i => hθ _)
    (fun i j hi => hD _ _ (fun hd => hi (hInj hd)))

theorem seven_inner_range (r θ : Fin 14 → ℝ) (hm : Monotone r)
    (hr : ∀ i, 1≤r i) (hCut : ∀ j, r j=R ∨ r j≤J) (hi : r 6≤J)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
       4≤D (r i) (r j) (-Real.cos (θ j-θ i)))
    (h7 : (Finset.univ.filter (fun j => r j=R)).card=7) :
    rad 3280 < r 6 ∧ r 6 < rad 3796 :=
  ⟨seven_prefix_max_gt r θ hm hr hθ hD,
    seven_boundary_interior_lt r θ 6 hr hCut hθ hD h7 hi⟩

#print axioms A023393InnerRange.seven_inner_range
end
end A023393InnerRange
