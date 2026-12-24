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

namespace A023393Cycle
noncomputable section
open scoped BigOperators

def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0
def both {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) : ℕ :=
  ∑ x, bit (s < x.val ∧ t < (p x).val)
def either {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) : ℕ :=
  ∑ x, bit (s < x.val ∨ t < (p x).val)
def high (n s : ℕ) : ℕ := ∑ x : Fin n, bit (s < x.val)

theorem bit_add {P Q : Prop} [Decidable P] [Decidable Q] :
    bit (P∧Q)+bit (P∨Q)=bit P+bit Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [bit,p,q]

theorem both_either {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) :
    both p s t+either p s t = high n s+high n t := by
  unfold both either high
  rw [← Finset.sum_add_distrib]
  have h := Equiv.sum_comp p (fun x : Fin n => bit (t < x.val))
  rw [← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact bit_add

theorem either_le {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) :
    either p s t≤n := by
  unfold either
  calc
    _ ≤ ∑ _x : Fin n, (1:ℕ) := Finset.sum_le_sum (fun _ _ => by unfold bit; split <;> omega)
    _ = n := by simp

theorem reverse_less_both {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) :
    both (Fin.revPerm : Equiv.Perm (Fin n)) s t≤both p s t := by
  by_cases h : s+t+2≤n
  · have he : either (Fin.revPerm : Equiv.Perm (Fin n)) s t=n := by
      unfold either
      calc
        _ = ∑ _x : Fin n, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro x _
          have hd : s < x.val ∨ t < (Fin.revPerm x).val := by
            change s < x.val ∨ t < (Fin.rev x).val
            rw [Fin.val_rev]
            omega
          simp only [bit,if_pos hd]
        _ = n := by simp
    have h0 := both_either (Fin.revPerm : Equiv.Perm (Fin n)) s t
    have h1 := both_either p s t
    have h2 := either_le p s t
    omega
  · have he : both (Fin.revPerm : Equiv.Perm (Fin n)) s t=0 := by
      unfold both
      apply Finset.sum_eq_zero
      intro x _
      have hd : ¬(s < x.val ∧ t < (Fin.revPerm x).val) := by
        change ¬(s < x.val ∧ t < (Fin.rev x).val)
        rw [Fin.val_rev]
        omega
      simp only [bit,if_neg hd]
    rw [he]
    exact Nat.zero_le _

def delta (A : ℕ → ℕ → ℝ) (s t : ℕ) : ℝ :=
  A (s+1) (t+1)+A s t-A (s+1) t-A s (t+1)

theorem telescope_col (A : ℕ → ℕ → ℝ) (s y : ℕ) :
    ∑ t ∈ Finset.range y, delta A s t =
    A (s+1) y-A s y-A (s+1) 0+A s 0 := by
  induction y with
  | zero => simp
  | succ y ih => rw [Finset.sum_range_succ,ih]; unfold delta; ring

theorem telescope_both (A : ℕ → ℕ → ℝ) (x y : ℕ) :
    ∑ s ∈ Finset.range x, ∑ t ∈ Finset.range y, delta A s t =
      A x y-A x 0-A 0 y+A 0 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ,ih,telescope_col]
    ring

theorem sum_bound_filter (n x : ℕ) (hx : x≤n) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, if i < x then f i else 0) =
      ∑ i ∈ Finset.range x, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem raw_rectangle (A : ℕ → ℕ → ℝ) {n x y : ℕ} (hx : x≤n) (hy : y≤n) :
    (∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n,
      if s<x ∧ t<y then delta A s t else 0) =
      A x y-A x 0-A 0 y+A 0 0 := by
  rw [← telescope_both]
  rw [← sum_bound_filter n x hx (fun s => ∑ t ∈ Finset.range y, delta A s t)]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s<x
  · simp only [hs,true_and,if_true]
    exact sum_bound_filter n y hy (delta A s)
  · simp only [hs,false_and,if_false,Finset.sum_const_zero]

def mixed (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, (both p s t : ℝ)*delta A s t
def corner (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ x : Fin n, A x.val 0) + (∑ x : Fin n, A 0 x.val) -
    ∑ _x : Fin n, A 0 0
def cost (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x, A x.val (p x).val

theorem weighted_count (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n))
    (s t : ℕ) :
    (∑ x, if s < x.val ∧ t < (p x).val then delta A s t else 0) =
      (both p s t : ℝ)*delta A s t := by
  unfold both
  rw [Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : s < i.val ∧ t < (p i).val <;> simp [bit,h]

theorem expansion (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n)) :
    cost A p=corner A n+mixed A p := by
  have hh : (∑ x, (A x.val (p x).val-A x.val 0-A 0 (p x).val+A 0 0))=mixed A p := by
    calc
      _ = ∑ x, ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n,
          if s < x.val ∧ t < (p x).val then delta A s t else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact (raw_rectangle A x.isLt.le (p x).isLt.le).symm
      _ = ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, ∑ x,
          if s < x.val ∧ t < (p x).val then delta A s t else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_comm]
      _ = mixed A p := by
        unfold mixed
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        exact weighted_count A p s t
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hh
  rw [Equiv.sum_comp p (fun x : Fin n => A 0 x.val)] at hh
  unfold cost corner
  linarith only [hh]

#print axioms A023393Cycle.reverse_less_both
#print axioms A023393Cycle.expansion
end
end A023393Cycle

namespace A023393Cycle
noncomputable section
open scoped BigOperators

def lo (n s : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => x.val≤s
def up (n t : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => t < x.val

@[simp] theorem mem_lo {n s : ℕ} {x : Fin n} : x∈lo n s ↔ x.val≤s := by simp [lo]
@[simp] theorem mem_up {n t : ℕ} {x : Fin n} : x∈up n t ↔ t < x.val := by simp [up]

def Traverses {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → (∀ i∈S, p i∈S) → ∀ i, i∈S

theorem conjugate_rotate_traverses {n : ℕ} (e : Fin (n+2) ≃ Fin (n+2)) :
    Traverses (e.symm.trans ((finRotate (n+2)).trans e)) := by
  intro S hS hC y
  obtain ⟨x,hx⟩ := hS
  let k : Fin (n+2) := e.symm y - e.symm x
  have hreach : ((finRotate (n+2))^[k.val]) (e.symm x)=e.symm y := by
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply]
    dsimp only [k]
    exact (add_comm (e.symm x) (e.symm y - e.symm x)).trans (sub_add_cancel _ _)
  have hiter (m : ℕ) :
      e (((finRotate (n+2))^[m]) (e.symm x))∈S := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have h := hC _ ih
      simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using h
  have h := hiter k.val
  rwa [hreach,Equiv.apply_symm_apply] at h

theorem both_zero_forbids {n : ℕ} {p : Equiv.Perm (Fin n)} {s t : ℕ}
    (h : both p s t=0) (x : Fin n) :
    ¬ (s < x.val ∧ t < (p x).val) := by
  intro hx
  have hc : bit (s < x.val ∧ t < (p x).val) ≤ both p s t := by
    unfold both
    exact Finset.single_le_sum (f:=fun y : Fin n => bit (s < y.val ∧ t < (p y).val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  simp only [bit,if_pos hx,h] at hc
  omega

theorem lo_rev_map_up {n s t : ℕ} (hst : s+t+2=n) :
    (lo n s).map (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding = up n t := by
  ext x
  simp only [Finset.mem_map_equiv,mem_lo,mem_up]
  change (Fin.rev x).val≤s ↔ t < x.val
  rw [Fin.val_rev]
  omega

theorem anti_diagonal_reverse_zero {n s t : ℕ} (hst : n≤s+t+2) :
    both (Fin.revPerm : Equiv.Perm (Fin n)) s t=0 := by
  unfold both
  apply Finset.sum_eq_zero
  intro x _
  change bit (s < x.val ∧ t < (Fin.rev x).val)=0
  rw [Fin.val_rev]
  have h : ¬ (s < x.val ∧ t < n-(x.val+1)) := by omega
  simp only [bit,if_neg h]

theorem anti_diagonal_extra {n : ℕ} (p : Equiv.Perm (Fin n)) (ht : Traverses p)
    {s t : ℕ} (hn : s+t+2=n) (hsmall : s<t) :
    1≤both p s t+both p t s := by
  by_contra! h
  have h1 : both p s t=0 := by omega
  have h2 : both p t s=0 := by omega
  have hcard : (lo n s).card = (up n t).card := by
    rw [← lo_rev_map_up hn,Finset.card_map]
  have hA : (up n t).map p.toEmbedding ⊆ lo n s := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x,hx,rfl⟩
    have h := both_zero_forbids h2 x
    have hx' := mem_up.mp hx
    apply mem_lo.mpr
    change (p x).val≤s
    omega
  have hB : (up n t).map p.symm.toEmbedding ⊆ lo n s := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x,hx,rfl⟩
    have h := both_zero_forbids h1 (p.symm x)
    rw [Equiv.apply_symm_apply] at h
    have hx' := mem_up.mp hx
    apply mem_lo.mpr
    change (p.symm x).val≤s
    omega
  have heA := Finset.eq_of_subset_of_card_le hA (by rw [Finset.card_map,hcard])
  have heB := Finset.eq_of_subset_of_card_le hB (by rw [Finset.card_map,hcard])
  have hcl (i : Fin n) (hi : i∈lo n s ∪ up n t) : p i∈lo n s ∪ up n t := by
    rcases Finset.mem_union.mp hi with hi|hi
    · apply Finset.mem_union_right
      rw [← heB,Finset.mem_map_equiv] at hi
      exact hi
    · apply Finset.mem_union_left
      rw [← heA,Finset.mem_map_equiv]
      simpa only [Equiv.symm_apply_apply] using hi
  let xm : Fin n := ⟨s+1, by omega⟩
  have hnm : xm∉lo n s ∪ up n t := by
    simp only [Finset.mem_union,mem_lo,mem_up,xm]
    omega
  let x0 : Fin n := ⟨0, by omega⟩
  have hx : x0∈lo n s ∪ up n t := Finset.mem_union_left _ (mem_lo.mpr (Nat.zero_le s))
  exact hnm (ht _ ⟨x0,hx⟩ hcl xm)

#print axioms A023393Cycle.conjugate_rotate_traverses
#print axioms A023393Cycle.anti_diagonal_extra
end
end A023393Cycle

namespace A023393Cycle
noncomputable section
open scoped BigOperators

def outerCuts (n : ℕ) : Finset ℕ := (Finset.range n).filter fun s => 2*s+2<n
def flip (n s : ℕ) : ℕ := n-2-s
def keyA (n : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun s => (s,flip n s),fun _ _ h => congrArg Prod.fst h⟩
def keyB (n : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun s => (flip n s,s),fun _ _ h => congrArg Prod.snd h⟩
def bonus (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ outerCuts n, delta A s (flip n s)
def gain (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) : ℝ :=
  ((both p s t : ℝ)-(both (Fin.revPerm : Equiv.Perm (Fin n)) s t : ℝ))*delta A s t

theorem outer_properties {n s : ℕ} (h : s∈outerCuts n) :
    s<n ∧ flip n s<n ∧ s<flip n s ∧ s+flip n s+2=n := by
  simp only [outerCuts,Finset.mem_filter,Finset.mem_range] at h
  unfold flip
  omega

theorem gain_nonneg {A : ℕ → ℕ → ℝ} {n : ℕ} (p : Equiv.Perm (Fin n))
    {s t : ℕ} (hD : 0≤delta A s t) : 0≤gain A p s t := by
  unfold gain
  apply mul_nonneg _ hD
  apply sub_nonneg.mpr
  exact_mod_cast reverse_less_both p s t

theorem cut_gain {A : ℕ → ℕ → ℝ} {n : ℕ} (p : Equiv.Perm (Fin n))
    (hp : Traverses p) (hS : ∀ a b, A a b=A b a) {s t : ℕ}
    (hn : s+t+2=n) (hs : s<t) (hD : 0≤delta A s t) :
    delta A s t≤gain A p s t+gain A p t s := by
  have h := anti_diagonal_extra p hp hn hs
  have hST : (1:ℝ)≤(both p s t : ℝ)+(both p t s : ℝ) := by exact_mod_cast h
  have hz1 := anti_diagonal_reverse_zero (n:=n) hn.ge
  have hz2 : both (Fin.revPerm : Equiv.Perm (Fin n)) t s=0 :=
    anti_diagonal_reverse_zero (by omega)
  have hd : delta A t s=delta A s t := by
    unfold delta
    rw [hS (t+1) (s+1),hS t s,hS (t+1) s,hS t (s+1)]
    ring
  simp only [gain,hz1,hz2,Nat.cast_zero,sub_zero,hd,← add_mul]
  exact (one_mul (delta A s t)).symm.trans_le (mul_le_mul_of_nonneg_right hST hD)

theorem pair_maps_disjoint (n : ℕ) :
    Disjoint ((outerCuts n).map (keyA n)) ((outerCuts n).map (keyB n)) := by
  apply Finset.disjoint_left.mpr
  intro z ha hb
  rcases Finset.mem_map.mp ha with ⟨i,hi,rfl⟩
  rcases Finset.mem_map.mp hb with ⟨j,hj,he⟩
  have h1 := (outer_properties hi).2.2.1
  have h2 := (outer_properties hj).2.2.1
  change (flip n j,j)=(i,flip n i) at he
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  omega

theorem pair_maps_subset (n : ℕ) :
    ((outerCuts n).map (keyA n) ∪ (outerCuts n).map (keyB n)) ⊆
      (Finset.range n) ×ˢ (Finset.range n) := by
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · rcases Finset.mem_map.mp h with ⟨i,hi,rfl⟩
    have hh := outer_properties hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh.1,Finset.mem_range.mpr hh.2.1⟩
  · rcases Finset.mem_map.mp h with ⟨i,hi,rfl⟩
    have hh := outer_properties hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh.2.1,Finset.mem_range.mpr hh.1⟩

theorem strengthened_cycle {n : ℕ} (A : ℕ → ℕ → ℝ) (p : Equiv.Perm (Fin n))
    (hp : Traverses p) (hS : ∀ a b, A a b=A b a)
    (hD : ∀ s t, s<n → t<n → 0≤delta A s t) :
    cost A (Fin.revPerm : Equiv.Perm (Fin n)) + bonus A n≤cost A p := by
  have hl : bonus A n ≤ ∑ s ∈ outerCuts n, (gain A p s (flip n s)+gain A p (flip n s) s) := by
    apply Finset.sum_le_sum
    intro s hs
    have h := outer_properties hs
    exact cut_gain p hp hS h.2.2.2 h.2.2.1 (hD s (flip n s) h.1 h.2.1)
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ×ℕ => gain A p z.1 z.2)
    (pair_maps_subset n) (fun z hz _ => gain_nonneg p
      (hD _ _ (Finset.mem_range.mp (Finset.mem_product.mp hz).1)
        (Finset.mem_range.mp (Finset.mem_product.mp hz).2)))
  rw [Finset.sum_union (pair_maps_disjoint n),Finset.sum_map,Finset.sum_map,← Finset.sum_add_distrib] at hu
  rw [Finset.sum_product] at hu
  have hc := hl.trans hu
  simp only [gain,sub_mul,Finset.sum_sub_distrib] at hc
  change bonus A n≤mixed A p - mixed A (Fin.revPerm : Equiv.Perm (Fin n)) at hc
  rw [expansion A p, expansion A (Fin.revPerm : Equiv.Perm (Fin n))]
  linarith only [hc]

#print axioms A023393Cycle.cut_gain
#print axioms A023393Cycle.strengthened_cycle
end
end A023393Cycle

namespace A023393Cycle
noncomputable section
open scoped BigOperators
open A023393AngleTick6 A023393Monge A023393Joint

theorem physical_tour {n : ℕ} (A : ℕ → ℕ → ℝ) (θ : Fin (n+2) → ℝ)
    (hD : ∀ i j, i≠j → θ i≤θ j →
      A i.val j.val ≤ θ j-θ i ∧ A j.val i.val ≤ Real.pi-(θ j-θ i)) :
    ∃ p : Equiv.Perm (Fin (n+2)), Traverses p ∧ cost A p≤Real.pi := by
  classical
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration θ (n+2) (Fintype.card_fin _)
  let rot := finRotate (n+2)
  let p := e.symm.trans (rot.trans e)
  refine ⟨p,conjugate_rotate_traverses e,?_⟩
  let wrap (i : Fin (n+2)) := if i=Fin.last (n+1) then Real.pi else 0
  have hb (i : Fin (n+2)) :
      A (e i).val (e (rot i)).val ≤ θ (e (rot i)) - θ (e i) + wrap i := by
    by_cases hi : i=Fin.last (n+1)
    · have hz : rot i=0 := by rw [hi]; exact finRotate_last
      have ht : (0:Fin (n+2))< i := by
        rw [hi]
        apply Fin.mk_lt_mk.mpr
        change 0< n+1
        omega
      have h := (hD (e 0) (e i) (fun x => ht.ne (e.injective x)) (he ht.le)).2
      rw [hz]
      simp only [wrap,if_pos hi]
      linarith only [h]
    · have hn : i.val< n+1 := by
        by_contra! h
        apply hi
        apply Fin.ext
        have h' := i.isLt
        change i.val=n+1
        omega
      have hz : rot i=⟨i.val+1,by omega⟩ := finRotate_of_lt hn
      have ht : i< rot i := by rw [hz]; exact Fin.mk_lt_mk.mpr (by omega)
      have h := (hD (e i) (e (rot i)) (fun x => ht.ne (e.injective x)) (he ht.le)).1
      simpa only [wrap,if_neg hi,add_zero] using h
  have hs : (∑ i, A (e i).val (e (rot i)).val) ≤
      ∑ i, (θ (e (rot i)) - θ (e i) + wrap i) :=
    Finset.sum_le_sum (fun i _ => hb i)
  have hsum := Equiv.sum_comp rot (fun i => θ (e i))
  have hw : (∑ i, wrap i)=Real.pi := by simp [wrap]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum,sub_self,hw,zero_add] at hs
  unfold cost
  rw [← Equiv.sum_comp e (fun i : Fin (n+2) => A i.val (p i).val)]
  simpa only [p,Equiv.trans_apply,Equiv.symm_apply_apply] using hs

def radiusCost {n : ℕ} (r : Fin (n+2) → ℝ) (i j : ℕ) : ℝ :=
  angle (r (ruler (n+1) i)) (r (ruler (n+1) j))

theorem cost_symm {n : ℕ} (r : Fin (n+2) → ℝ) (i j : ℕ) :
    radiusCost r i j=radiusCost r j i := angle_swap _ _

theorem cost_mixed_nonneg {n : ℕ} (r : Fin (n+2) → ℝ)
    (hr : ∀ i, 1≤r i) (hm : Monotone r) (hs : ∀ i j, r i-r j<2) (s t : ℕ) :
    0≤delta (radiusCost r) s t := by
  have hMono : Monotone (ruler (n+1)) := by
    intro i j hij
    exact Fin.mk_le_mk.mpr (min_le_min hij le_rfl)
  have h := angle_monge (hr (ruler (n+1) s)) (hr (ruler (n+1) t))
    (hm (hMono (Nat.le_succ s))) (hm (hMono (Nat.le_succ t)))
    (hs (ruler (n+1) (s+1)) (ruler (n+1) t))
    (hs (ruler (n+1) (t+1)) (ruler (n+1) s))
  unfold delta radiusCost
  linarith only [h]

theorem physical_cycle_lower_bound {n : ℕ} (r θ : Fin (n+2) → ℝ)
    (hr : ∀ i, 1≤r i) (hm : Monotone r) (hSpread : ∀ i j, r i-r j<2)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤D (r i) (r j) (-Real.cos (θ j-θ i))) :
    cost (radiusCost r) (Fin.revPerm : Equiv.Perm (Fin (n+2))) +
      bonus (radiusCost r) (n+2)≤Real.pi := by
  have hG (i j : Fin (n+2)) (hij : i≠j) (hord : θ i≤θ j) :
      radiusCost r i.val j.val ≤ θ j-θ i ∧
      radiusCost r j.val i.val ≤ Real.pi-(θ j-θ i) := by
    have h := arccos_gap (by linarith only [hr i]) (by linarith only [hr j])
      (hθ i).1 (hθ j).2 hord (hD i j hij)
    simpa only [radiusCost,ruler_at_fin,angle_swap (r j) (r i)] using h
  obtain ⟨p,hp,hpC⟩ := physical_tour (radiusCost r) θ hG
  have hp' := strengthened_cycle (radiusCost r) p hp (cost_symm r)
    (fun s t _ _ => cost_mixed_nonneg r hr hm hSpread s t)
  exact hp'.trans hpC

#print axioms A023393Cycle.physical_tour
#print axioms A023393Cycle.cost_mixed_nonneg
#print axioms A023393Cycle.physical_cycle_lower_bound
end
end A023393Cycle

namespace A023393Cycle
noncomputable section
open scoped BigOperators

def diag (A : ℕ → ℕ → ℝ) (n s : ℕ) : ℝ := A s (n-1-s)
def crossed (A : ℕ → ℕ → ℝ) (n s : ℕ) : ℝ := A s (flip n s)+A (s+1) (n-1-s)
def crossings (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := ∑ s∈outerCuts n, crossed A n s

theorem cuts_eq_range (n : ℕ) : outerCuts n=Finset.range ((n-1)/2) := by
  ext x
  simp only [outerCuts,Finset.mem_filter,Finset.mem_range]
  omega

theorem diag_reflect {A : ℕ → ℕ → ℝ} {n s : ℕ}
    (hS : ∀ a b, A a b=A b a) (h : s< n) : diag A n (n-1-s)=diag A n s := by
  unfold diag
  rw [show n-1-(n-1-s)=s by omega,hS (n-1-s) s]

theorem cost_rev_range (A : ℕ → ℕ → ℝ) (n : ℕ) :
    cost A (Fin.revPerm : Equiv.Perm (Fin n)) = ∑ i ∈ Finset.range n, diag A n i := by
  unfold cost
  calc
    _ = ∑ x : Fin n, diag A n x.val := by
      apply Finset.sum_congr rfl
      intro x _
      change A x.val (Fin.rev x).val = diag A n x.val
      unfold diag
      rw [Fin.val_rev]
      congr 1
      omega
    _ = _ := Fin.sum_univ_eq_sum_range _ n

theorem reflect_upper {A : ℕ → ℕ → ℝ} {m n a : ℕ} (he : a+m=n)
    (hS : ∀ i j, A i j=A j i) :
    (∑ j ∈ Finset.range m, diag A n (a+j)) = ∑ j ∈ Finset.range m, diag A n j := by
  calc
    _ = ∑ j ∈ Finset.range m, diag A n (m-1-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hh : n-1-(a+j)=m-1-j := by omega
      rw [← hh]
      exact (diag_reflect hS (by omega)).symm
    _ = _ := Finset.sum_range_reflect (diag A n) m

theorem reverse_even {A : ℕ → ℕ → ℝ} (m : ℕ) (hS : ∀ a b, A a b=A b a) :
    cost A (Fin.revPerm : Equiv.Perm (Fin (m+m))) =
      2*∑ s ∈ Finset.range m, diag A (m+m) s := by
  rw [cost_rev_range,Finset.sum_range_add,reflect_upper rfl hS]
  ring

theorem reverse_odd {A : ℕ → ℕ → ℝ} (m : ℕ) (hS : ∀ a b, A a b=A b a) :
    cost A (Fin.revPerm : Equiv.Perm (Fin ((m+1)+m))) =
      2*(∑ s ∈ Finset.range m, diag A ((m+1)+m) s)+diag A ((m+1)+m) m := by
  rw [cost_rev_range,Finset.sum_range_add,reflect_upper rfl hS,Finset.sum_range_succ]
  ring

theorem shift_sum (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f (i+1))=(∑ i ∈ Finset.range (k+1), f i)-f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun x => f (x+1)) k,ih,
      Finset.sum_range_succ f (k+1)]
    ring

theorem bonus_closed (A : ℕ → ℕ → ℝ) (n : ℕ) :
    bonus A n = crossings A n - (∑ i ∈ Finset.range ((n-1)/2), diag A n i)
      - (∑ i ∈ Finset.range (((n-1)/2)+1), diag A n i) + diag A n 0 := by
  have hh (s : ℕ) (hs : s∈outerCuts n) :
      delta A s (flip n s)=crossed A n s-diag A n s-diag A n (s+1) := by
    have h := outer_properties hs
    have h0 : flip n s+1=n-1-s := by omega
    have h1 : n-1-(s+1)=flip n s := by unfold flip; omega
    unfold delta crossed diag
    rw [h0,h1]
    ring
  unfold bonus crossings
  rw [Finset.sum_congr rfl hh,Finset.sum_sub_distrib,Finset.sum_sub_distrib,cuts_eq_range,shift_sum]
  ring

theorem even_positive_formula {A : ℕ → ℕ → ℝ} (m : ℕ)
    (hS : ∀ a b, A a b=A b a) :
    cost A (Fin.revPerm : Equiv.Perm (Fin ((m+1)+(m+1)))) + bonus A ((m+1)+(m+1)) =
    diag A ((m+1)+(m+1)) 0 + diag A ((m+1)+(m+1)) m + crossings A ((m+1)+(m+1)) := by
  rw [reverse_even (m+1) hS,bonus_closed]
  have h : ((m+1+(m+1)-1)/2)=m := by omega
  rw [h,Finset.sum_range_succ (diag A ((m+1)+(m+1))) m]
  ring

theorem odd_positive_formula {A : ℕ → ℕ → ℝ} (m : ℕ)
    (hS : ∀ a b, A a b=A b a) :
    cost A (Fin.revPerm : Equiv.Perm (Fin ((m+1)+m))) + bonus A ((m+1)+m) =
    diag A ((m+1)+m) 0 + crossings A ((m+1)+m) := by
  rw [reverse_odd m hS,bonus_closed]
  have h : ((m+1+m-1)/2)=m := by omega
  rw [h,Finset.sum_range_succ (diag A ((m+1)+m)) m]
  ring

#print axioms A023393Cycle.even_positive_formula
#print axioms A023393Cycle.odd_positive_formula
end
end A023393Cycle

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

namespace A023393M6
noncomputable section
open scoped BigOperators
open A023393AngleTick6 A023393M5 A023393Joint A023393Monge A023393Cycle
open A023393Weight

def scale : ℕ →+ ℝ where
  toFun x := A023393Weight.tick*(x:ℝ)
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem scale_apply (x : ℕ) : scale x=A023393Weight.tick*(x:ℝ) := rfl

theorem scale_order {x y : ℕ} (h : x<y) : scale x<scale y := by
  simp only [scale_apply]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast h) tick_pos

theorem scale_turn : scale 1000000=Real.pi := by
  unfold scale A023393Weight.tick
  change Real.pi/1000000*1000000=Real.pi
  ring

theorem swap_w (T : TickTable) (B : Box) (i j : Fin 14) :
    w T B i j=w T B j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [w,if_pos h.le,if_neg (not_le.mpr h)]
  · rw [h]
  · simp only [w,if_pos h.le,if_neg (not_le.mpr h)]

theorem angle_lower {T : TickTable} {B : Box} {r : Fin 14 → ℝ} (hT : tableOK T=true)
    (hB : B.Holds r) (hr : ∀ i, 1≤r i) (hm : Monotone r)
    (i j : Fin 14) : scale (w T B i j)≤angle (r i) (r j) := by
  have hh (a b : Fin 14) (hab : a≤b) : scale (w T B a b)≤angle (r a) (r b) := by
    let k := w T B a b
    by_cases hk : k=0
    · rw [show w T B a b=0 from hk, map_zero]
      exact Real.arccos_nonneg _
    · have hk1 : 0<k := Nat.pos_of_ne_zero hk
      have hka : k≤look T (B.L a) (B.H b) := by
        change w T B a b≤look T (B.L a) (B.H b)
        rw [w,if_pos hab,rawW]
        exact min_le_left _ _
      have hkb : k≤look T (min (B.H a) (B.H b)) (B.H b) := by
        change w T B a b≤look T (min (B.H a) (B.H b)) (B.H b)
        rw [w,if_pos hab,rawW]
        exact min_le_right _ _
      have h1 := read_bound hT hk1 hka
      have h2 := read_bound hT hk1 hkb
      have hb := (hB b).2
      have ha := (hB a).1
      have hba := hm hab
      have hu : r a≤rad (min (B.H a) (B.H b)) := by
        rw [rad_min]
        exact le_min (hB a).2 (hba.trans hb)
      have hPos : 0<r a := by linarith only [hr a]
      have hAng := angle_table_endpoint hPos hba hb ⟨ha,hu⟩ h1.1 h1.2 h2.2
      change scale k ≤ _
      rw [scale_apply, A023393Weight.tick, mul_comm]
      exact (mul_div_assoc (k:ℝ) Real.pi 1000000).symm.le.trans hAng
  rcases le_total i j with h|h
  · exact hh i j h
  · rw [swap_w T B i j,angle_swap (r i) (r j)]
    exact hh j i h

def Pos (B : Box) : Prop := ∀ i, 0<B.L i

theorem positive_left {B : Box} (h : Pos B) (i : Fin 14) (p : ℕ) : Pos (goLeft B i p) := h

theorem positive_right {B : Box} (h : Pos B) (i : Fin 14) (p : ℕ) : Pos (goRight B i p) := by
  intro j
  change 0 < (if i≤j then max (B.L j) p else B.L j)
  by_cases hij : i≤j
  · simp only [if_pos hij]
    exact (h j).trans_le (le_max_left _ _)
  · simpa only [if_neg hij] using h j

structure Fits (r θ : Fin 14 → ℝ) : Prop where
  lower : ∀ i, 1≤r i
  mono : Monotone r
  domain : ∀ i, r i=R ∨ r i≤J
  arc : ∀ i, 0≤θ i ∧ θ i≤Real.pi
  chord : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
       4≤D (r i) (r j) (-Real.cos (θ j-θ i))

def cellCharge (T : TickTable) (B : Box) (i : Fin 14) : ℤ :=
  if B.L i=5013 then 127850 else intCharge (look T (B.L i) 5013 : ℤ)

theorem boundary_tick_lower {T : TickTable} {l : ℕ} (hT : tableOK T=true)
    (hl : 0<rad l) (hR : rad l≤R) :
    A023393Weight.tick*((look T l 5013:ℤ):ℝ)≤g (rad l) := by
  let k := look T l 5013
  by_cases hk : k=0
  · change A023393Weight.tick * ((k:ℤ):ℝ)≤_
    rw [hk]
    simp only [Nat.cast_zero,Int.cast_zero,mul_zero]
    exact Real.arccos_nonneg _
  · have h1 := read_bound hT (Nat.pos_of_ne_zero hk) (show k≤look T l 5013 from le_rfl)
    have hD : D (rad l) R (gamma k)≤4 := h1.2
    have h2 := angle_table_endpoint hl hR le_rfl ⟨le_rfl,le_rfl⟩ h1.1 hD hD
    change A023393Weight.tick * ((k:ℤ):ℝ)≤_
    rw [Int.cast_natCast,A023393Weight.tick,mul_comm]
    unfold g
    exact (mul_div_assoc (k:ℝ) Real.pi 1000000).symm.le.trans h2

theorem outer_rad_eq : rad 5013=R := by norm_num [rad,R]
theorem inner_rad_eq : rad 4216=J := by norm_num [rad,J]
theorem outer_weight_eq : weight R=d := if_pos rfl

theorem cell_charge_le {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T=true) (hP : Fits r θ) (hB : B.Holds r) (hPos : Pos B)
    (i : Fin 14) : A023393Weight.tick*(cellCharge T B i : ℝ)≤weight (r i) := by
  have hJR : J<R := by norm_num [J,R]
  have hl : 0<rad (B.L i) := div_pos (by exact_mod_cast hPos i) (by norm_num)
  have hCap : r i≤R := (hP.domain i).elim (fun he => he.le) (fun he => he.trans hJR.le)
  have hh := boundary_tick_lower hT hl ((hB i).1.trans hCap)
  by_cases h : B.L i=5013
  · have hL : R≤r i := by simpa only [h,outer_rad_eq] using (hB i).1
    have he : r i=R := le_antisymm hCap hL
    simpa only [cellCharge,if_pos h,he,outer_weight_eq,Int.cast_ofNat] using tick_d.le
  · simp only [cellCharge,if_neg h]
    rcases hP.domain i with he | he
    · have hs := (int_charge_le_inner hh).trans (inner_at_most (rad (B.L i)))
      simpa only [he,outer_weight_eq] using hs
    · exact int_charge_from_lower hl (hB i).1 he hh

theorem weight_drops {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T=true) (hP : Fits r θ) (hB : B.Holds r) (hPos : Pos B)
    (hh : 1000000<(∑ i,cellCharge T B i)) : False := by
  have h := checked_integer_budget r θ (cellCharge T B) hP.lower hP.domain hP.arc
    hP.chord (cell_charge_le hT hP hB hPos)
  exact (not_lt_of_ge h) hh

def subR {s n : ℕ} (h : s+n+2≤14) (r : Fin 14 → ℝ) (i : Fin (n+2)) : ℝ :=
  r (insideIndex s h i)

theorem subMono {s n : ℕ} {h : s+n+2≤14} {r : Fin 14 → ℝ} (hm : Monotone r) :
    Monotone (subR h r) := by
  intro i j hij
  apply hm
  exact Fin.mk_le_mk.mpr (Nat.add_le_add_left hij s)

def revLow (T : TickTable) (B : Box) {s n : ℕ} (h : s+n+2≤14) : ℕ :=
  ∑ i : Fin (n+2), w T B (insideIndex s h i) (insideIndex s h (Fin.rev i))

theorem revLow_bound {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T=true) (hP : Fits r θ) (hB : B.Holds r)
    {s n : ℕ} (h : s+n+2≤14) : scale (revLow T B h)≤Real.pi := by
  have hc := reverse_gap_any (subR h r) (subR h θ) (subMono hP.mono)
    (fun i => hP.lower _) (fun i => hP.arc _)
    (fun i j hn => hP.chord _ _ (fun he => hn (insideIndex_inj h he)))
  unfold revLow
  rw [map_sum]
  exact (Finset.sum_le_sum (fun _ _ => angle_lower hT hB hP.lower hP.mono _ _)).trans hc

def plusTour {α : Type} [AddCommMonoid α] (A : ℕ → ℕ → α) (k : ℕ) : α :=
  A 0 (k-1) + (if k%2=0 then A (k/2-1) (k/2) else 0) +
    ∑ i∈outerCuts k, (A i (flip k i)+A (i+1) (k-1-i))

theorem map_plus {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (f : α →+ β)
    (A : ℕ → ℕ → α) (k : ℕ) :
    f (plusTour A k)=plusTour (fun i j => f (A i j)) k := by
  unfold plusTour
  rw [map_add,map_add,map_sum]
  congr 1
  · split <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_add]

theorem plus_mono (A B : ℕ → ℕ → ℝ) (h : ∀ i j, A i j≤B i j) (k : ℕ) :
    plusTour A k≤plusTour B k := by
  unfold plusTour
  refine add_le_add (add_le_add (h _ _) ?_) ?_
  · split <;> first | exact h _ _ | exact le_rfl
  · exact Finset.sum_le_sum (fun _ _ => add_le_add (h _ _) (h _ _))

theorem plus_eq (A : ℕ → ℕ → ℝ) (k : ℕ) (hk : 2≤k) (h : ∀ i j, A i j=A j i) :
    plusTour A k = cost A (Fin.revPerm : Equiv.Perm (Fin k)) + bonus A k := by
  by_cases he : k%2=0
  · let m := k/2-1
    have hm : k=(m+1)+(m+1) := by dsimp [m]; omega
    rw [hm,even_positive_formula m h]
    have hm0 : ((m+1)+(m+1))%2=0 := by omega
    have hm1 : ((m+1)+(m+1))/2=m+1 := by omega
    have hm2 : m+1-1=m := by omega
    have hm3 : (m+1)+(m+1)-1-m=m+1 := by omega
    simp only [plusTour,hm0,if_true,hm1,hm2,hm3,diag,crossings,crossed,Nat.sub_zero]
  · let m := k/2
    have hm : k=(m+1)+m := by dsimp [m]; omega
    rw [hm,odd_positive_formula m h]
    have hm0 : ((m+1)+m)%2≠0 := by omega
    simp only [plusTour,hm0,if_false,add_zero,diag,crossings,crossed,Nat.sub_zero]

def cutEdge (T : TickTable) (B : Box) {s n : ℕ} (h : s+n+2≤14) (i j : ℕ) : ℕ :=
  w T B (insideIndex s h (ruler (n+1) i)) (insideIndex s h (ruler (n+1) j))

def cycLow (T : TickTable) (B : Box) {s n : ℕ} (h : s+n+2≤14) : ℕ :=
  plusTour (cutEdge T B h) (n+2)

def BlockNarrow (B : Box) {s n : ℕ} (h : s+n+2≤14) : Prop :=
  B.H (insideIndex s h (Fin.last (n+1))) < B.L (insideIndex s h 0)+2000

instance {s n : ℕ} (B : Box) (h : s+n+2≤14) : Decidable (BlockNarrow B h) := inferInstanceAs (Decidable (_<_))

theorem cycLow_bound {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T=true) (hP : Fits r θ) (hB : B.Holds r)
    {s n : ℕ} (h : s+n+2≤14) (hW : BlockNarrow B h) : scale (cycLow T B h)≤Real.pi := by
  let rr := subR h r
  let tt := subR h θ
  have hm : Monotone rr := subMono hP.mono
  have hU : rr (Fin.last (n+1)) - rr 0 < 2 := by
    have h1 := (hB (insideIndex s h (Fin.last (n+1)))).2
    have h2 := (hB (insideIndex s h 0)).1
    have hl : (B.H (insideIndex s h (Fin.last (n+1))):ℝ) <
        (B.L (insideIndex s h 0):ℝ)+2000 := by exact_mod_cast hW
    dsimp only [rr,subR]
    unfold rad at h1 h2
    linarith only [h1,h2,hl]
  have hs (i j : Fin (n+2)) : rr i-rr j<2 :=
    (sub_le_sub (hm (Fin.le_last i)) (hm (Fin.zero_le j))).trans_lt hU
  have hc := physical_cycle_lower_bound rr tt (fun i => hP.lower (insideIndex s h i)) hm
    hs (fun i => hP.arc (insideIndex s h i))
    (fun i j hn => hP.chord _ _ (fun he => hn (insideIndex_inj h he)))
  rw [← plus_eq (radiusCost rr) (n+2) (by omega) (cost_symm rr)] at hc
  unfold cycLow
  rw [map_plus]
  exact (plus_mono _ _ (fun i j => angle_lower hT hB hP.lower hP.mono _ _) _).trans hc

#print axioms A023393M6.angle_lower
#print axioms A023393M6.weight_drops
#print axioms A023393M6.revLow_bound
#print axioms A023393M6.cycLow_bound
end
end A023393M6

namespace A023393M6
noncomputable section
open scoped BigOperators
open A023393AngleTick6 A023393M5 A023393Weight

inductive FiniteTree where
  | radial
  | charged
  | reversed (start n : ℕ)
  | cycled (start n : ℕ)
  | split (i : Fin 14) (p : ℕ) (lt rt : FiniteTree)

def check6 (T : TickTable) (B : Box) : FiniteTree → Bool
  | .radial => decide ((B.H 0)^2+(B.H 1)^2<4000000)
  | .charged => decide ((1000000:ℤ)<∑ i, cellCharge T B i)
  | .reversed s n =>
    if h : s+n+2≤14 then decide (1000000<revLow T B h) else false
  | .cycled s n =>
    if h : s+n+2≤14 then
      decide (BlockNarrow B h) && decide (1000000<cycLow T B h)
    else false
  | .split i p l r => check6 T (goLeft B i p) l && check6 T (goRight B i p) r

def NoBox (B : Box) : Prop := ∀ r θ : Fin 14 → ℝ, Fits r θ → B.Holds r → Pos B → False

theorem glue (B : Box) (i : Fin 14) (p : ℕ) (hl : NoBox (goLeft B i p))
    (hr : NoBox (goRight B i p)) : NoBox B := by
  intro r θ hP hB hPos
  rcases le_total (r i) (rad p) with h | h
  · exact hl r θ hP (left_holds hB hP.mono i p h) (positive_left hPos i p)
  · exact hr r θ hP (right_holds hB hP.mono i p h) (positive_right hPos i p)

theorem check6_sound (T : TickTable) (tr : FiniteTree) (hT : tableOK T=true) :
    ∀ B, check6 T B tr=true → NoBox B := by
  induction tr with
  | radial =>
    intro B hc r θ hP hB _
    exact opposite_radial_no hB hP.lower hP.chord (of_decide_eq_true hc)
  | charged =>
    intro B hc r θ hP hB hPos
    exact weight_drops hT hP hB hPos (of_decide_eq_true hc)
  | reversed s n =>
    intro B hc r θ hP hB _
    by_cases h : s+n+2≤14
    · rw [check6,dif_pos h,decide_eq_true_eq] at hc
      have hh := scale_order hc
      rw [scale_turn] at hh
      exact (not_lt_of_ge (revLow_bound hT hP hB h)) hh
    · simp only [check6,dif_neg h,Bool.false_eq_true] at hc
  | cycled s n =>
    intro B hc r θ hP hB _
    by_cases h : s+n+2≤14
    · simp only [check6,dif_pos h,Bool.and_eq_true,decide_eq_true_eq] at hc
      have hh := scale_order hc.2
      rw [scale_turn] at hh
      exact (not_lt_of_ge (cycLow_bound hT hP hB h hc.1)) hh
    · simp only [check6,dif_neg h,Bool.false_eq_true] at hc
  | split i p l r hl hr =>
    intro B hc
    rw [check6,Bool.and_eq_true] at hc
    exact glue B i p (hl _ hc.1) (hr _ hc.2)

theorem box_congr (A B : Box) (hL : ∀ i, A.L i=B.L i) (hH : ∀ i, A.H i=B.H i) : A=B := by
  cases A
  cases B
  simp only [Box.mk.injEq]
  exact ⟨funext hL,funext hH⟩

def initialBox6 : Box :=
  ⟨fun i => if i.val<8 then 1000 else 5013,fun i => if i.val<8 then 4216 else 5013⟩

theorem initial_pos : Pos initialBox6 := by
  intro i
  by_cases hi : i.val<8 <;> simp [initialBox6,hi]

theorem initial_domain {r : Fin 14 → ℝ} (h : initialBox6.Holds r) (i : Fin 14) :
    r i=R ∨ r i≤J := by
  by_cases hi : i.val<8
  · exact Or.inr (by simpa only [initialBox6,if_pos hi,inner_rad_eq] using (h i).2)
  · have h0 := h i
    simp only [initialBox6,if_neg hi,outer_rad_eq] at h0
    exact Or.inl (le_antisymm h0.2 h0.1)

theorem sorted_from_closed (hRoot : NoBox initialBox6) (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1≤r i) (hm : Monotone r) (hb : initialBox6.Holds r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤D (r i) (r j) (-Real.cos (θ j-θ i))) : False :=
  hRoot r θ ⟨hr,hm,initial_domain hb,hθ,hD⟩ hb initial_pos

#print axioms A023393M6.check6_sound
end
end A023393M6
