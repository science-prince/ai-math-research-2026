import Mathlib.Tactic.FieldSimp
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
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.FinRange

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


set_option autoImplicit false
namespace A023393Cycles

variable {ι : Type}

/-- Integer lower bounds on all directed angle-coordinate differences. -/
def Admits (W : ι → ι → ℤ) (t : ι → ℝ) : Prop :=
  ∀ i j, (W i j : ℝ) ≤ t j - t i

def Via (W : ι → ι → ℤ) (k : ι) (i j : ι) : ℤ :=
  max (W i j) (W i k + W k j)

theorem via_sound {W : ι → ι → ℤ} {t : ι → ℝ} (h : Admits W t) (k : ι) :
    Admits (Via W k) t := by
  intro i j
  have hi := h i k
  have hj := h k j
  have hsum : ((W i k + W k j : ℤ) : ℝ) ≤ t j-t i := by
    rw [Int.cast_add]
    linarith only [hi,hj]
  unfold Via
  rcases le_total (W i k + W k j) (W i j) with hl | hl
  · rw [max_eq_left hl]
    exact h i j
  · rw [max_eq_right hl]
    exact hsum

/-- Apply guarded Floyd long-path updates. The output need not be assumed closed. -/
def turn (W : ι → ι → ℤ) : List ι → (ι → ι → ℤ)
  | [] => W
  | k :: ks => turn (Via W k) ks

theorem turn_sound {W : ι → ι → ℤ} (ks : List ι) {t : ι → ℝ} (h : Admits W t) :
    Admits (turn W ks) t := by
  induction ks generalizing W with
  | nil => exact h
  | cons k ks ih => exact ih (via_sound h k)

theorem reject_if_diagonal_pos (W : ι → ι → ℤ) (ks : List ι) (i : ι)
    (hc : 0 < turn W ks i i) : ¬ ∃ t, Admits W t := by
  rintro ⟨t,h⟩
  have h0 := turn_sound ks h i i
  rw [sub_self] at h0
  have hp : (0:ℝ) < (turn W ks i i : ℝ) := by exact_mod_cast hc
  exact not_le_of_gt hp h0

def walkCost (W : ι → ι → ℤ) : ι → List ι → ℤ
  | _, [] => 0
  | a, b :: ws => W a b + walkCost W b ws

def endpoint : ι → List ι → ι
  | a, [] => a
  | _, b :: ws => endpoint b ws

theorem walk_sound {W : ι → ι → ℤ} {t : ι → ℝ} (a : ι) (ws : List ι)
    (h : Admits W t) : (walkCost W a ws : ℝ) ≤ t (endpoint a ws)-t a := by
  induction ws generalizing a with
  | nil => simp [walkCost,endpoint]
  | cons b ws ih =>
    have hd := h a b
    have he := ih b
    simp only [walkCost,endpoint,Int.cast_add]
    linarith only [hd,he]

/-- A single explicit positive closed walk suffices as a certificate. -/
theorem reject_if_walk_pos (W : ι → ι → ℤ) (a : ι) (ws : List ι)
    (hc : endpoint a ws = a) (hp : 0 < walkCost W a ws) :
    ¬ ∃ t, Admits W t := by
  rintro ⟨t,h⟩
  have h0 := walk_sound a ws h
  rw [hc,sub_self] at h0
  have hg : (0:ℝ) < (walkCost W a ws : ℝ) := by exact_mod_cast hp
  exact not_le_of_gt hg h0

/-- Certify a maximum-closure step in which a new vertex is connected to all old vertices. -/
theorem insertion_rejects {t : ι → ℝ} (x : ℝ) {W : ι → ι → ℤ}
    {left right : ι → ℤ} (hi : Admits W t)
    (hl : ∀ i, (left i : ℝ) ≤ x-t i) (hr : ∀ i, (right i : ℝ) ≤ t i-x)
    {i j : ι} (hbad : 0 < right i + W i j + left j) : False := by
  have h1 := hr i
  have h2 := hi i j
  have h3 := hl j
  have h4 : (0:ℝ) < ((right i + W i j + left j : ℤ) : ℝ) := by exact_mod_cast hbad
  push_cast at h4
  linarith only [h1,h2,h3,h4]

#print axioms A023393Cycles.turn_sound
#print axioms A023393Cycles.reject_if_diagonal_pos
#print axioms A023393Cycles.reject_if_walk_pos
#print axioms A023393Cycles.insertion_rejects

end A023393Cycles


set_option autoImplicit false
namespace A023393Orders

/-- Exhaustive order search with an arbitrary sound pre-rejection oracle. -/
def exhaustive {ι : Type} [BEq ι] (reject : List ι → Bool) : ℕ → List ι → List ι → Bool
  | 0, pre, _ => reject pre
  | fuel+1, pre, candidates =>
    if reject pre then true
    else if candidates.isEmpty then false
    else candidates.eraseDups.all (fun x => exhaustive reject fuel (pre ++ [x]) (candidates.erase x))

theorem exhaustive_sound {ι : Type} [BEq ι] [LawfulBEq ι] (reject : List ι → Bool)
    (Good : List ι → Prop)
    (hprefix : ∀ x y, Good (x++y) → Good x)
    (hcut : ∀ p, reject p = true → ¬ Good p)
    (fuel : ℕ) (p s u : List ι) (hperm : s.Perm u) (hf : s.length ≤ fuel)
    (hc : exhaustive reject fuel p u = true) : ¬ Good (p++s) := by
  induction fuel generalizing p s u with
  | zero =>
    intro hg
    exact (hcut p hc) (hprefix p s hg)
  | succ fuel ih =>
    intro hg
    have hb : reject p = false := by
      cases h : reject p
      · rfl
      · exact ((hcut p h) (hprefix p s hg)).elim
    cases s with
    | nil =>
      have hu : u = [] := by
        cases u with
        | nil => rfl
        | cons x xs =>
          have hh := hperm.length_eq
          simp at hh
      subst u
      simp [exhaustive,hb] at hc
    | cons x xs =>
      have hx : x ∈ u := hperm.mem_iff.mp (by simp)
      have hu : u.isEmpty = false := by
        cases u with
        | nil => simp at hx
        | cons y ys => rfl
      have hrec : exhaustive reject fuel (p ++ [x]) (u.erase x) = true := by
        have hh : (u.eraseDups.all fun y => exhaustive reject fuel (p ++ [y]) (u.erase y)) = true := by
          simpa only [exhaustive,hb,hu,Bool.false_eq_true,if_false] using hc
        exact (List.all_eq_true.mp hh) x (List.mem_eraseDups.mpr hx)
      have hxs : xs.Perm (u.erase x) := by simpa only [List.erase_cons_head] using hperm.erase x
      have hxf : xs.length ≤ fuel := Nat.succ_le_succ_iff.mp hf
      have hg' : Good ((p ++ [x]) ++ xs) := by simpa only [List.append_assoc,List.singleton_append] using hg
      exact (ih _ _ _ hxs hxf hrec) hg'

#print axioms A023393Orders.exhaustive_sound
end A023393Orders


namespace A023393Orders
open A023393Cycles

variable {ι : Type}

def orderedW (W : ι → ι → ℤ) (C : ℤ) (l : List ι) (i j : Fin l.length) : ℤ :=
  if i.val = j.val then 0 else W (l.get i) (l.get j) - if j.val < i.val then C else 0

def Good (W : ι → ι → ℤ) (C : ℤ) (l : List ι) : Prop :=
  ∃ t, Admits (orderedW W C l) t

theorem good_pre (W : ι → ι → ℤ) (C : ℤ) (p s : List ι) :
    Good W C (p ++ s) → Good W C p := by
  rintro ⟨t,ht⟩
  have h : p.length ≤ (p++s).length := by simp
  let e (i : Fin p.length) := Fin.castLE h i
  refine ⟨fun i => t (e i),?_⟩
  intro i j
  have hget (v : Fin p.length) : (p++s).get (e v) = p.get v := by
    change (p++s)[v.val]'_ = p[v.val]'_
    exact List.getElem_append_left v.isLt
  have hw : orderedW W C (p++s) (e i) (e j) = orderedW W C p i j := by
    simp only [orderedW,hget,e,Fin.val_castLE]
  rw [← hw]
  exact ht (e i) (e j)

theorem ordered_real_gaps_admit {W : ι → ι → ℤ} {C : ℤ}
    (θ : ι → ℝ) (l : List ι) (hnd : l.Nodup)
    (hθ : l.Pairwise (fun i j => θ i≤θ j))
    (hW : ∀ i j : ι, i≠j → θ i≤θ j →
      (W i j : ℝ)≤θ j-θ i ∧ (W j i : ℝ)≤(C:ℝ)-(θ j-θ i)) : Good W C l := by
  refine ⟨fun i => θ (l.get i),?_⟩
  intro i j
  unfold orderedW
  by_cases h : i.val = j.val
  · have h' : i=j := Fin.ext h
    subst j
    simp
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with h' | h'
    · have hinj := List.nodup_iff_injective_get.mp hnd
      have hne : l.get i ≠ l.get j := fun hEq => h (congrArg Fin.val (hinj hEq))
      have ho := hθ.rel_get_of_lt (show i < j from h')
      have hW' := (hW _ _ hne ho).1
      simpa only [if_neg (not_lt_of_gt h'),sub_zero] using hW'
    · rw [if_pos h']
      have hinj := List.nodup_iff_injective_get.mp hnd
      have hne : l.get j ≠ l.get i := fun hEq => h (congrArg Fin.val (hinj hEq).symm)
      have ho := hθ.rel_get_of_lt (show j < i from h')
      have hW' := (hW _ _ hne ho).2
      rw [Int.cast_sub]
      linarith only [hW']

def closedReject (W : ι → ι → ℤ) (C : ℤ) (l : List ι) : Bool :=
  let D := turn (orderedW W C l) (List.finRange l.length)
  (List.finRange l.length).any (fun i => decide (0 < D i i))

theorem closedReject_sound {W : ι → ι → ℤ} {C : ℤ} {l : List ι}
    (h : closedReject W C l = true) : ¬ Good W C l := by
  rw [closedReject,List.any_eq_true] at h
  obtain ⟨i,_,hi⟩ := h
  exact reject_if_diagonal_pos _ _ _ (of_decide_eq_true hi)

theorem no_order_if_reject {ι : Type} [BEq ι] [LawfulBEq ι] (W : ι → ι → ℤ) (C : ℤ)
    (l : List ι) (h : exhaustive (closedReject W C) l.length [] l = true)
    (s : List ι) (hs : s.Perm l) :
    ¬ Good W C s := by
  have hg := exhaustive_sound (closedReject W C) (Good W C) (good_pre W C)
    (fun _ => closedReject_sound) l.length [] s l hs hs.length_eq.le h
  simpa only [List.nil_append] using hg

#print axioms A023393Orders.good_pre
#print axioms A023393Orders.ordered_real_gaps_admit
#print axioms A023393Orders.closedReject_sound
#print axioms A023393Orders.no_order_if_reject

end A023393Orders


namespace A023393Orders
open A023393Cycles

variable {ι : Type}

theorem exists_insert_sublist [BEq ι] [LawfulBEq ι] {p l : List ι}
    (hp : p.Sublist l) (x : ι) (hc : p.count x < l.count x) :
    ∃ i, i≤p.length ∧ (p.insertIdx i x).Sublist l := by
  induction hp with
  | slnil => simp at hc
  | @cons l₁ l₂ a hs ih =>
    by_cases h : a=x
    · subst a
      exact ⟨0,Nat.zero_le _,by simpa only [List.insertIdx_zero] using hs.cons_cons x⟩
    · rw [List.count_cons_of_ne h] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i,hI,hi.cons a⟩
  | @cons_cons l₁ l₂ a hs ih =>
    by_cases h : a=x
    · subst a
      simp only [List.count_cons_self,Nat.add_lt_add_iff_right] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i+1,Nat.succ_le_succ hI,by
        simpa only [List.insertIdx_succ_cons] using hi.cons_cons x⟩
    · simp only [List.count_cons_of_ne h] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i+1,Nat.succ_le_succ hI,by
        simpa only [List.insertIdx_succ_cons] using hi.cons_cons a⟩

theorem sublist_embedding {p l : List ι} (h : p.Sublist l) :
    ∃ e : Fin p.length → Fin l.length, StrictMono e ∧ ∀ i, l.get (e i) = p.get i := by
  induction h with
  | slnil =>
    exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | @cons l₁ l₂ a h ih =>
    obtain ⟨e,hs,hg⟩ := ih
    refine ⟨fun i => (e i).succ,?_ ,?_⟩
    · intro i j h
      exact Fin.succ_lt_succ_iff.mpr (hs h)
    · intro i
      exact hg i
  | @cons_cons l₁ l₂ a h ih =>
    obtain ⟨e,hs,hg⟩ := ih
    refine ⟨Fin.cases 0 (fun i => (e i).succ),?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact (not_lt_of_ge le_rfl h).elim
        · intro _; exact Fin.succ_pos _
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact (not_lt_of_ge (Fin.zero_le _) h).elim
        · intro h; exact Fin.succ_lt_succ_iff.mpr (hs (Fin.succ_lt_succ_iff.mp h))
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · exact hg k

theorem good_sublist (W : ι → ι → ℤ) (C : ℤ) {p l : List ι} (h : p.Sublist l) :
    Good W C l → Good W C p := by
  rintro ⟨t,ht⟩
  obtain ⟨e,hs,hg⟩ := sublist_embedding h
  refine ⟨t ∘ e,?_⟩
  intro i j
  have hEq : (e i).val = (e j).val ↔ i.val = j.val := by
    constructor
    · intro h
      exact congrArg Fin.val (hs.injective (Fin.ext h))
    · intro h
      exact congrArg (fun v => (e v).val) (Fin.ext h)
  have hLt : (e j).val < (e i).val ↔ j.val < i.val := hs.lt_iff_lt
  have hh : orderedW W C l (e i) (e j) = orderedW W C p i j := by
    simp only [orderedW,hEq,hLt,hg]
  rw [← hh]
  exact ht (e i) (e j)

/-- Place labels in a fixed priority order, trying each distinct insertion order. -/
def insertSearch {ι : Type} [BEq ι] (reject : List ι → Bool) :
    List ι → List ι → Bool
  | [], p => reject p
  | x :: xs, p =>
    if reject p then true else
    ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups.all
      (fun q => insertSearch reject xs q)

theorem insertSearch_sound {ι : Type} [BEq ι] [LawfulBEq ι]
    (reject : List ι → Bool) (Good : List ι → Prop)
    (hsub : ∀ {p l}, p.Sublist l → Good l → Good p)
    (hcut : ∀ p, reject p = true → ¬ Good p)
    (todo p l : List ι) (hp : p.Sublist l) (hP : (p++todo).Perm l)
    (hc : insertSearch reject todo p = true) : ¬ Good l := by
  induction todo generalizing p l with
  | nil =>
    intro hl
    exact (hcut p hc) (hsub hp hl)
  | cons x todo ih =>
    intro hl
    have hb : reject p = false := by
      cases h : reject p
      · rfl
      · exact ((hcut p h) (hsub hp hl)).elim
    have hr : p.count x < l.count x := by
      rw [← hP.count_eq x,List.count_append,List.count_cons_self]
      omega
    obtain ⟨idx,hik,his⟩ := exists_insert_sublist hp x hr
    let q := p.insertIdx idx x
    have hqp : (q++todo).Perm l := by
      have h := (List.perm_insertIdx x p hik).append_right todo
      exact h.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans hP)
    have hq : q ∈ ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨idx,List.mem_range.mpr (Nat.lt_succ_of_le hik),rfl⟩)
    have hh : (((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups.all
        (fun q => insertSearch reject todo q)) = true := by
      simpa only [insertSearch,hb,Bool.false_eq_true,if_false] using hc
    exact (ih q l his hqp (List.all_eq_true.mp hh q hq)) hl

theorem no_order_if_insert_reject {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (todo : List ι)
    (h : insertSearch (closedReject W C) todo [] = true)
    (s : List ι) (hs : todo.Perm s) : ¬ Good W C s := by
  exact insertSearch_sound (closedReject W C) (Good W C) (good_sublist W C)
    (fun _ => closedReject_sound) todo [] s (List.nil_sublist _) hs h

#print axioms A023393Orders.exists_insert_sublist
#print axioms A023393Orders.good_sublist
#print axioms A023393Orders.insertSearch_sound
#print axioms A023393Orders.no_order_if_insert_reject

end A023393Orders


set_option autoImplicit false




namespace A023393Orders
open A023393Cycles
variable {ι : Type}

theorem ordered_index_gaps_admit {W : ι → ι → ℤ} {C : ℤ}
    (l : List ι) (θ : Fin l.length → ℝ)
    (hW : ∀ i j : Fin l.length, i < j →
      (W (l.get i) (l.get j) : ℝ)≤θ j-θ i ∧
      (W (l.get j) (l.get i) : ℝ)≤(C:ℝ)-(θ j-θ i)) : Good W C l := by
  refine ⟨θ,?_⟩
  intro i j
  unfold orderedW
  by_cases h : i.val=j.val
  · have h' : i=j := Fin.ext h
    subst j
    simp
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with h' | h'
    · have hW' := (hW i j h').1
      simpa only [if_neg (not_lt_of_gt h'),sub_zero] using hW'
    · rw [if_pos h',Int.cast_sub]
      have hW' := (hW j i h').2
      linarith only [hW']

theorem ordered_angle_multiset_no {ι : Type} [BEq ι] [LawfulBEq ι] {n : ℕ}
    (W : ι → ι → ℤ) (C : ℤ) (labels : Fin n → ι)
    (todo : List ι) (htodo : (todo.Perm (List.ofFn labels)))
    (hc : insertSearch (closedReject W C) todo [] = true)
    (t : Fin n → ℝ)
    (hW : ∀ i j : Fin n, i≠j → t i≤t j →
      (W (labels i) (labels j):ℝ) ≤ t j-t i ∧
      (W (labels j) (labels i):ℝ) ≤ (C:ℝ)-(t j-t i)) : False := by
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration t n (Fintype.card_fin _)
  let l := List.ofFn (labels ∘ e)
  have hl : l.length = n := List.length_ofFn
  let f (i : Fin l.length) := e (Fin.cast hl i)
  let θ (i : Fin l.length) := t (f i)
  have hlabel (i : Fin l.length) : l.get i = labels (f i) := by
    change (List.ofFn (labels ∘ e))[i.val]'_ = labels (e ⟨i.val,by simpa only [hl] using i.isLt⟩)
    simp only [List.getElem_ofFn,Function.comp_apply]
  have hm : Monotone θ := fun _ _ h => he h
  have ht : Good W C l := ordered_index_gaps_admit l θ (by
    intro i j hij
    have hf : Function.Injective f := e.injective.comp (Fin.cast_injective hl)
    have hne : f i ≠ f j := fun hy => (ne_of_lt hij) (hf hy)
    rw [hlabel,hlabel]
    exact hW _ _ hne (hm hij.le))
  have hperm : l.Perm (List.ofFn labels) := Equiv.Perm.ofFn_comp_perm e labels
  exact no_order_if_insert_reject W C todo hc l (htodo.trans hperm.symm) ht

#print axioms A023393Orders.ordered_angle_multiset_no
end A023393Orders




namespace A023393Fast
open A023393Cycles A023393Orders

abbrev Mat (n : ℕ) := Vector (Vector ℤ n) n

def mkMat {n : ℕ} (W : Fin n → Fin n → ℤ) : Mat n :=
  Vector.ofFn (fun i => Vector.ofFn (W i))

def get {n : ℕ} (M : Mat n) (i j : Fin n) : ℤ := (M[i.val])[j.val]

@[simp] theorem get_mkMat {n : ℕ} (W : Fin n → Fin n → ℤ) (i j : Fin n) :
    get (mkMat W) i j = W i j := by
  simp [get,mkMat]

def step {n : ℕ} (M : Mat n) (k : Fin n) : Mat n :=
  mkMat (Via (get M) k)

def turn {n : ℕ} (M : Mat n) : List (Fin n) → Mat n
  | [] => M
  | k::ks => turn (step M k) ks

theorem turn_sound {n : ℕ} (ks : List (Fin n)) (M : Mat n) (t : Fin n → ℝ)
    (h : Admits (get M) t) : Admits (get (turn M ks)) t := by
  induction ks generalizing M with
  | nil => exact h
  | cons k ks ih =>
    apply ih
    intro i j
    rw [step,get_mkMat]
    exact via_sound h k i j

def reject {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (l : List ι) : Bool :=
  let ins := List.finRange l.length
  let X := turn (mkMat (orderedW W C l)) ins
  ins.any (fun i => decide (0 < get X i i))

theorem reject_sound {ι : Type} {W : ι → ι → ℤ} {C : ℤ} {l : List ι}
    (h : reject W C l = true) : ¬ Good W C l := by
  rintro ⟨t,ht⟩
  unfold reject at h
  simp only [List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,_,hi⟩ := h
  have ha := turn_sound (List.finRange l.length) (mkMat (orderedW W C l)) t (by
    intro a b
    simpa only [get_mkMat] using ht a b) i i
  have hg : (0:ℝ) < (get (turn (mkMat (orderedW W C l)) (List.finRange l.length)) i i : ℝ) :=
    by exact_mod_cast hi
  rw [sub_self] at ha
  exact (not_le_of_gt hg) ha

theorem no_order_if_insert_reject {ι : Type} [BEq ι] [LawfulBEq ι] (W : ι → ι → ℤ) (C : ℤ)
    (todo : List ι) (h : insertSearch (reject W C) todo [] = true)
    (s : List ι) (hs : todo.Perm s) : ¬ Good W C s := by
  exact insertSearch_sound (reject W C) (Good W C) (good_sublist W C)
    (fun _ => reject_sound) todo [] s (List.nil_sublist _) hs h

#print axioms A023393Fast.reject_sound
theorem ordered_angle_multiset_no {ι : Type} [BEq ι] [LawfulBEq ι] {n : ℕ}
    (W : ι → ι → ℤ) (C : ℤ) (labels : Fin n → ι)
    (todo : List ι) (htodo : (todo.Perm (List.ofFn labels)))
    (hc : insertSearch (reject W C) todo [] = true)
    (t : Fin n → ℝ)
    (hW : ∀ i j : Fin n, i≠j → t i≤t j →
      (W (labels i) (labels j):ℝ) ≤ t j-t i ∧
      (W (labels j) (labels i):ℝ) ≤ (C:ℝ)-(t j-t i)) : False := by
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration t n (Fintype.card_fin _)
  let l := List.ofFn (labels ∘ e)
  have hl : l.length = n := List.length_ofFn
  let f (i : Fin l.length) := e (Fin.cast hl i)
  let θ (i : Fin l.length) := t (f i)
  have hlabel (i : Fin l.length) : l.get i = labels (f i) := by
    change (List.ofFn (labels ∘ e))[i.val]'_ = labels (e ⟨i.val,by simpa only [hl] using i.isLt⟩)
    simp only [List.getElem_ofFn,Function.comp_apply]
  have hm : Monotone θ := fun _ _ h => he h
  have ht : Good W C l := ordered_index_gaps_admit l θ (by
    intro i j hij
    have hf : Function.Injective f := e.injective.comp (Fin.cast_injective hl)
    have hne : f i ≠ f j := fun hy => (ne_of_lt hij) (hf hy)
    rw [hlabel,hlabel]
    exact hW _ _ hne (hm hij.le))
  have hperm : l.Perm (List.ofFn labels) := Equiv.Perm.ofFn_comp_perm e labels
  exact no_order_if_insert_reject W C todo hc l (htodo.trans hperm.symm) ht


#print axioms A023393Fast.ordered_angle_multiset_no
end A023393Fast

namespace A023393M5
noncomputable section
open A023393AngleTick6
open A023393Orders

def sampleBox : Box :=
  ⟨fun i => ([1287,1663,2656,3180,3180,3180,3795,4215,5013,5013,5013,5013,5013,5013] : List ℕ)[i.val]?.getD 0,
   fun i => ([1288,1664,2657,3181,3181,3181,3796,4216,5013,5013,5013,5013,5013,5013] : List ℕ)[i.val]?.getD 0⟩

def sampleGroup (i : Fin 14) : Fin 7 :=
  ([0,1,2,3,3,3,4,5,6,6,6,6,6,6] : List (Fin 7))[i.val]?.getD 0

def sampleW (i j : Fin 7) : ℤ :=
  ((([[0,468006,257799,101500,0,0,0],
     [468006,0,270904,182713,0,0,0],
     [257799,270904,0,215415,166630,119756,0],
     [101500,182713,215415,203583,176579,150108,63890],
     [0,0,166630,176579,0,157177,116415],
     [0,0,119756,150108,157177,0,127849],
     [0,0,0,63890,116415,127849,127850]] : List (List ℤ))[i.val]?.getD [])[j.val]?).getD 0

def sampleTable : TickTable := .node ⟨2657,4216,119853⟩ (.node ⟨1664,1664,410369⟩ (.node ⟨1288,1664,468006⟩ (.node ⟨1287,3181,101500⟩ (.node ⟨1287,2657,257799⟩ (.node ⟨1287,1664,468173⟩ (.empty) (.empty)) (.empty)) (.node ⟨1288,1288,565141⟩ (.empty) (.empty))) (.node ⟨1663,2657,270904⟩ (.node ⟨1288,3181,101928⟩ (.node ⟨1288,2657,257869⟩ (.empty) (.empty)) (.empty)) (.node ⟨1663,3181,182713⟩ (.empty) (.empty)))) (.node ⟨2656,4216,119756⟩ (.node ⟨2656,3181,215426⟩ (.node ⟨1664,3181,182824⟩ (.node ⟨1664,2657,270912⟩ (.empty) (.empty)) (.empty)) (.node ⟨2656,3796,166630⟩ (.empty) (.empty))) (.node ⟨2657,3181,215415⟩ (.node ⟨2657,2657,245650⟩ (.empty) (.empty)) (.node ⟨2657,3796,166670⟩ (.empty) (.empty))))) (.node ⟨3795,4216,157181⟩ (.node ⟨3181,3181,203583⟩ (.node ⟨3180,4216,150108⟩ (.node ⟨3180,3796,176579⟩ (.node ⟨3180,3181,203616⟩ (.empty) (.empty)) (.empty)) (.node ⟨3180,5013,63890⟩ (.empty) (.empty))) (.node ⟨3181,4216,150138⟩ (.node ⟨3181,3796,176582⟩ (.empty) (.empty)) (.node ⟨3181,5013,64063⟩ (.empty) (.empty)))) (.node ⟨4215,5013,127849⟩ (.node ⟨3796,4216,157177⟩ (.node ⟨3796,3796,169710⟩ (.node ⟨3795,5013,116415⟩ (.empty) (.empty)) (.empty)) (.node ⟨3796,5013,116457⟩ (.empty) (.empty))) (.node ⟨4216,5013,127864⟩ (.node ⟨4216,4216,152452⟩ (.empty) (.empty)) (.node ⟨5013,5013,127850⟩ (.empty) (.empty)))))
def samplePriority : List (Fin 7) := [0,1,2,3,3,3,4,5,6,6,6,6,6,6]

theorem sampleTable_checked : tableOK sampleTable = true := by decide
theorem sampleW_symmetric : ∀ i j, sampleW i j = sampleW j i := by decide
theorem samplePriority_perm : samplePriority.Perm (List.ofFn sampleGroup) := by decide
theorem sampleW_matches : ∀ i j, i≠j →
    sampleW (sampleGroup i) (sampleGroup j) = (w sampleTable sampleBox i j : ℤ) := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sampleOrder_checked : insertSearch (A023393Fast.reject sampleW 1000000) samplePriority [] = true := by decide

theorem six_saturated_example_empty (r θ : Fin 14 → ℝ)
    (hB : sampleBox.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    False := by
  let K : ℝ := 1000000/Real.pi
  let t (i : Fin 14) := θ i * K
  have hK : 0 < K := div_pos (by norm_num) Real.pi_pos
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have cancel (z : ℝ) : z * Real.pi / 1000000 * K = z := by
    dsimp [K]
    field_simp [hp]
  have scalePi : Real.pi * K = (1000000:ℝ) := by
    dsimp [K]
    field_simp [hp]
  apply A023393Fast.ordered_angle_multiset_no sampleW 1000000 sampleGroup samplePriority
    samplePriority_perm sampleOrder_checked t
  intro i j hij ht
  have hijθ : θ i≤θ j := by
    by_contra h
    exact (not_lt_of_ge ht) (mul_lt_mul_of_pos_right (lt_of_not_ge h) hK)
  have hh := w_valid sampleTable_checked hB hR hm hθ hD i j hij hijθ
  have hW : (sampleW (sampleGroup i) (sampleGroup j):ℝ) = (w sampleTable sampleBox i j:ℝ) := by
    exact_mod_cast sampleW_matches i j hij
  rw [← hW] at hh
  have hL := mul_le_mul_of_nonneg_right hh.1 hK.le
  rw [cancel,sub_mul] at hL
  have hU : (sampleW (sampleGroup i) (sampleGroup j):ℝ)*Real.pi/1000000 ≤
      Real.pi-(θ j-θ i) := by linarith only [hh.2]
  have hU' := mul_le_mul_of_nonneg_right hU hK.le
  rw [cancel,sub_mul,sub_mul,scalePi] at hU'
  have hU'' : (sampleW (sampleGroup j) (sampleGroup i):ℝ) ≤ (1000000:ℝ) - (t j-t i) := by
    rw [sampleW_symmetric (sampleGroup j) (sampleGroup i)]
    exact hU'
  exact ⟨hL,hU''⟩

#print axioms A023393M5.sampleOrder_checked
#print axioms A023393M5.six_saturated_example_empty
end
end A023393M5
