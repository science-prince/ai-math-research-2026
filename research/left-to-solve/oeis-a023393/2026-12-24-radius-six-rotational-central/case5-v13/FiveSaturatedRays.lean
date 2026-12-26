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


/-- Only the upper triangle is needed; nonpositive costs need no table access. -/
def triangleOK (T : TickTable) (B : Box) {start n : ℕ}
    (h : start+n+2≤14) (u v : List ℤ) : Bool :=
  (List.finRange (n+2)).all fun i =>
    (List.finRange (n+2)).all fun j =>
      if i < j then
        let m := max (uVal u i+uVal v j) (uVal u j+uVal v i)
        if m ≤ 0 then true
        else decide (m ≤ (w T B (insideIndex start h i) (insideIndex start h j):ℤ))
      else true

theorem symmetricW (T : TickTable) (B : Box) (i j : Fin 14) :
    w T B j i = w T B i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [w,if_pos h.le,if_neg (not_le.mpr h)]
  · rw [h]
  · simp only [w,if_pos h.le,if_neg (not_le.mpr h)]

theorem triangle_sound {T : TickTable} {B : Box} {start n : ℕ} {h : start+n+2≤14}
    {u v : List ℤ} (hc : triangleOK T B h u v = true) :
    ∀ i j : Fin (n+2),
      i≠j → uVal u i+uVal v j ≤ (w T B (insideIndex start h i) (insideIndex start h j):ℤ) := by
  have get (i j : Fin (n+2)) (hij : i < j) :
      max (uVal u i+uVal v j) (uVal u j+uVal v i) ≤
        (w T B (insideIndex start h i) (insideIndex start h j):ℤ) := by
    let m := max (uVal u i+uVal v j) (uVal u j+uVal v i)
    have hcast : (0:ℤ) ≤ (w T B (insideIndex start h i) (insideIndex start h j):ℤ) :=
      Int.natCast_nonneg _
    by_cases hn : m ≤ 0
    · exact hn.trans hcast
    · have hi : i ∈ List.finRange (n+2) := List.mem_finRange i
      have hj : j ∈ List.finRange (n+2) := List.mem_finRange j
      have H := List.all_eq_true.mp (List.all_eq_true.mp hc i hi) j hj
      dsimp only [m] at hn
      simp only [if_pos hij,if_neg hn,decide_eq_true_eq] at H
      exact H
  intro i j hne
  rcases lt_or_gt_of_ne hne with hj | hj
  · exact (le_max_left _ _).trans (get i j hj)
  · rw [← symmetricW T B _ _]
    exact (le_max_right _ _).trans (get j i hj)

theorem box_congr (A B : Box) (hL : ∀ i, A.L i = B.L i) (hH : ∀ i, A.H i = B.H i) :
    A = B := by
  cases A
  cases B
  simp only [Box.mk.injEq]
  exact ⟨funext hL,funext hH⟩

inductive Tree where
  | radial
  | assign (start n : ℕ) (u v : List ℤ)
  | split (index : Fin 14) (pivot : ℕ) (left right : Tree)

def check (T : TickTable) (B : Box) : Tree → Bool
  | .radial => decide ((B.H 0)^2+(B.H 1)^2 < 4000000)
  | .assign start n u v =>
    if h : start+n+2 ≤ 14 then
      triangleOK T B h u v &&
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
        (triangle_sound hC.1) (of_decide_eq_true hC.2)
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


namespace A023393M5
noncomputable section
open A023393AngleTick6

set_option maxRecDepth 50000 in
def table5 : TickTable := .node ⟨2409,3333,202659⟩ (.node ⟨1815,2772,256067⟩ (.node ⟨1419,2970,199009⟩ (.node ⟨1221,2772,223002⟩ (.node ⟨1122,2607,256195⟩ (.node ⟨1000,2607,240390⟩ (.node ⟨1000,2112,387576⟩ (.node ⟨1000,1716,504825⟩ (.node ⟨1000,1617,537505⟩ (.node ⟨1000,1419,611499⟩ (.empty) (.empty)) (.empty)) (.node ⟨1000,2013,415766⟩ (.node ⟨1000,1815,473984⟩ (.empty) (.empty)) (.empty))) (.node ⟨1000,2409,302328⟩ (.node ⟨1000,2310,331240⟩ (.node ⟨1000,2211,359521⟩ (.empty) (.empty)) (.empty)) (.node ⟨1000,2541,261898⟩ (.node ⟨1000,2508,272280⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1122,1716,482950⟩ (.node ⟨1000,2805,165570⟩ (.node ⟨1000,2739,192938⟩ (.node ⟨1000,2640,229176⟩ (.empty) (.empty)) (.empty)) (.node ⟨1000,2904,114974⟩ (.node ⟨1000,2838,150382⟩ (.empty) (.empty)) (.empty))) (.node ⟨1122,2409,308305⟩ (.node ⟨1122,2013,406208⟩ (.node ⟨1122,1815,456499⟩ (.empty) (.empty)) (.empty)) (.node ⟨1122,2541,274084⟩ (.node ⟨1122,2508,282807⟩ (.empty) (.empty)) (.empty))))) (.node ⟨1221,2013,398318⟩ (.node ⟨1221,1419,545110⟩ (.node ⟨1122,2772,207665⟩ (.node ⟨1122,2706,227894⟩ (.node ⟨1122,2640,246984⟩ (.empty) (.empty)) (.empty)) (.node ⟨1122,3003,118530⟩ (.node ⟨1122,2805,197001⟩ (.empty) (.empty)) (.empty))) (.node ⟨1221,1815,443208⟩ (.node ⟨1221,1716,466694⟩ (.node ⟨1221,1617,491244⟩ (.empty) (.empty)) (.empty)) (.node ⟨1221,1947,413056⟩ (.node ⟨1221,1914,420497⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1221,2343,325578⟩ (.node ⟨1221,2211,354715⟩ (.node ⟨1221,2112,376456⟩ (.node ⟨1221,2046,391005⟩ (.empty) (.empty)) (.empty)) (.node ⟨1221,2310,332901⟩ (.node ⟨1221,2244,347462⟩ (.empty) (.empty)) (.empty))) (.node ⟨1221,2607,264815⟩ (.node ⟨1221,2508,288206⟩ (.node ⟨1221,2409,310808⟩ (.empty) (.empty)) (.empty)) (.node ⟨1221,2739,231739⟩ (.node ⟨1221,2706,240265⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨1419,1419,497582⟩ (.node ⟨1320,2112,370681⟩ (.node ⟨1221,3036,140016⟩ (.node ⟨1221,2904,185254⟩ (.node ⟨1221,2838,204772⟩ (.node ⟨1221,2805,214026⟩ (.empty) (.empty)) (.empty)) (.node ⟨1221,3003,152389⟩ (.node ⟨1221,2970,163952⟩ (.empty) (.empty)) (.empty))) (.node ⟨1320,1617,473158⟩ (.node ⟨1320,1419,520358⟩ (.node ⟨1221,3102,111723⟩ (.empty) (.empty)) (.empty)) (.node ⟨1320,1815,430498⟩ (.node ⟨1320,1716,451410⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1320,2904,201881⟩ (.node ⟨1320,2508,291553⟩ (.node ⟨1320,2211,351145⟩ (.node ⟨1320,2145,364166⟩ (.empty) (.empty)) (.empty)) (.node ⟨1320,2805,226354⟩ (.node ⟨1320,2607,270774⟩ (.empty) (.empty)) (.empty))) (.node ⟨1320,3201,105720⟩ (.node ⟨1320,3102,144059⟩ (.node ⟨1320,3003,174941⟩ (.empty) (.empty)) (.empty)) (.node ⟨1353,2508,292298⟩ (.node ⟨1353,1815,426363⟩ (.empty) (.empty)) (.empty))))) (.node ⟨1419,2244,341063⟩ (.node ⟨1419,1947,394069⟩ (.node ⟨1419,1716,436859⟩ (.node ⟨1419,1617,456146⟩ (.node ⟨1419,1518,476297⟩ (.empty) (.empty)) (.empty)) (.node ⟨1419,1914,400047⟩ (.node ⟨1419,1815,418218⟩ (.empty) (.empty)) (.empty))) (.node ⟨1419,2112,364534⟩ (.node ⟨1419,2046,376295⟩ (.node ⟨1419,2013,382197⟩ (.empty) (.empty)) (.empty)) (.node ⟨1419,2211,346936⟩ (.node ⟨1419,2145,358667⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1419,2706,255479⟩ (.node ⟨1419,2409,311452⟩ (.node ⟨1419,2343,323365⟩ (.node ⟨1419,2310,329282⟩ (.empty) (.empty)) (.empty)) (.node ⟨1419,2607,274716⟩ (.node ⟨1419,2508,293313⟩ (.empty) (.empty)) (.empty))) (.node ⟨1419,2805,235373⟩ (.node ⟨1419,2772,242189⟩ (.node ⟨1419,2739,248887⟩ (.empty) (.empty)) (.empty)) (.node ⟨1419,2904,214081⟩ (.node ⟨1419,2838,228427⟩ (.empty) (.empty)) (.empty))))))) (.node ⟨1617,3234,165695⟩ (.node ⟨1617,1815,394517⟩ (.node ⟨1518,2211,342197⟩ (.node ⟨1419,3234,125643⟩ (.node ⟨1419,3102,165800⟩ (.node ⟨1419,3036,183011⟩ (.node ⟨1419,3003,191141⟩ (.empty) (.empty)) (.empty)) (.node ⟨1419,3201,136660⟩ (.node ⟨1419,3135,156611⟩ (.empty) (.empty)) (.empty))) (.node ⟨1518,1518,457696⟩ (.node ⟨1419,3300,100379⟩ (.node ⟨1419,3267,113665⟩ (.empty) (.empty)) (.empty)) (.node ⟨1518,2112,358068⟩ (.node ⟨1518,2013,373968⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1518,3003,203158⟩ (.node ⟨1518,2607,277080⟩ (.node ⟨1518,2409,310166⟩ (.node ⟨1518,2310,326261⟩ (.empty) (.empty)) (.empty)) (.node ⟨1518,2904,223136⟩ (.node ⟨1518,2805,241932⟩ (.empty) (.empty)) (.empty))) (.node ⟨1518,3399,95590⟩ (.node ⟨1518,3300,130037⟩ (.node ⟨1518,3201,157632⟩ (.empty) (.empty)) (.empty)) (.node ⟨1617,1716,409278⟩ (.node ⟨1617,1617,424381⟩ (.empty) (.empty)) (.empty))))) (.node ⟨1617,2706,262656⟩ (.node ⟨1617,2310,322613⟩ (.node ⟨1617,2013,365623⟩ (.node ⟨1617,1947,375193⟩ (.node ⟨1617,1914,379996⟩ (.empty) (.empty)) (.empty)) (.node ⟨1617,2211,337006⟩ (.node ⟨1617,2112,351319⟩ (.empty) (.empty)) (.empty))) (.node ⟨1617,2541,288288⟩ (.node ⟨1617,2508,293282⟩ (.node ⟨1617,2409,308064⟩ (.empty) (.empty)) (.empty)) (.node ⟨1617,2640,273057⟩ (.node ⟨1617,2607,278179⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1617,3003,212184⟩ (.node ⟨1617,2805,246591⟩ (.node ⟨1617,2772,252015⟩ (.node ⟨1617,2739,257368⟩ (.empty) (.empty)) (.empty)) (.node ⟨1617,2970,218182⟩ (.node ⟨1617,2904,229834⟩ (.empty) (.empty)) (.empty))) (.node ⟨1617,3135,186763⟩ (.node ⟨1617,3102,193363⟩ (.node ⟨1617,3036,206058⟩ (.empty) (.empty)) (.empty)) (.node ⟨1617,3201,172956⟩ (.node ⟨1617,3168,179969⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨1716,3036,213518⟩ (.node ⟨1716,1716,396000⟩ (.node ⟨1617,3597,37257⟩ (.node ⟨1617,3333,142030⟩ (.node ⟨1617,3300,150281⟩ (.node ⟨1617,3267,158151⟩ (.empty) (.empty)) (.empty)) (.node ⟨1617,3498,91267⟩ (.node ⟨1617,3399,124067⟩ (.empty) (.empty)) (.empty))) (.node ⟨1650,3201,177166⟩ (.node ⟨1650,2310,321274⟩ (.node ⟨1650,1914,376668⟩ (.empty) (.empty)) (.empty)) (.node ⟨1650,3597,59846⟩ (.node ⟨1650,3399,131313⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1716,2409,305276⟩ (.node ⟨1716,2013,357157⟩ (.node ⟨1716,1914,370011⟩ (.node ⟨1716,1815,382936⟩ (.empty) (.empty)) (.empty)) (.node ⟨1716,2310,318430⟩ (.node ⟨1716,2211,331423⟩ (.empty) (.empty)) (.empty))) (.node ⟨1716,2706,264216⟩ (.node ⟨1716,2607,278241⟩ (.node ⟨1716,2508,291902⟩ (.empty) (.empty)) (.empty)) (.node ⟨1716,3003,218953⟩ (.node ⟨1716,2805,249739⟩ (.empty) (.empty)) (.empty))))) (.node ⟨1815,2013,348562⟩ (.node ⟨1716,3399,143626⟩ (.node ⟨1716,3201,184522⟩ (.node ⟨1716,3135,196529⟩ (.node ⟨1716,3102,202316⟩ (.empty) (.empty)) (.empty)) (.node ⟨1716,3300,165175⟩ (.node ⟨1716,3234,178271⟩ (.empty) (.empty)) (.empty))) (.node ⟨1815,1815,371450⟩ (.node ⟨1716,3597,87342⟩ (.node ⟨1716,3498,118654⟩ (.empty) (.empty)) (.empty)) (.node ⟨1815,1947,356195⟩ (.node ⟨1815,1914,360008⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1815,2508,289802⟩ (.node ⟨1815,2310,313781⟩ (.node ⟨1815,2211,325490⟩ (.node ⟨1815,2112,337070⟩ (.empty) (.empty)) (.empty)) (.node ⟨1815,2409,301900⟩ (.node ⟨1815,2343,309842⟩ (.empty) (.empty)) (.empty))) (.node ⟨1815,2640,273244⟩ (.node ⟨1815,2607,277435⟩ (.node ⟨1815,2541,285712⟩ (.empty) (.empty)) (.empty)) (.node ⟨1815,2739,260428⟩ (.node ⟨1815,2706,264743⟩ (.empty) (.empty)) (.empty)))))))) (.node ⟨2112,2970,234902⟩ (.node ⟨1947,3399,172277⟩ (.node ⟨1914,2343,305174⟩ (.node ⟨1815,3267,182267⟩ (.node ⟨1815,3036,219093⟩ (.node ⟨1815,2904,238095⟩ (.node ⟨1815,2838,247194⟩ (.node ⟨1815,2805,251657⟩ (.empty) (.empty)) (.empty)) (.node ⟨1815,3003,223956⟩ (.node ⟨1815,2970,228741⟩ (.empty) (.empty)) (.empty))) (.node ⟨1815,3168,198729⟩ (.node ⟨1815,3135,203971⟩ (.node ⟨1815,3102,209108⟩ (.empty) (.empty)) (.empty)) (.node ⟨1815,3234,187888⟩ (.node ⟨1815,3201,193371⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1815,3597,113720⟩ (.node ⟨1815,3399,158102⟩ (.node ⟨1815,3333,170557⟩ (.node ⟨1815,3300,176496⟩ (.empty) (.empty)) (.empty)) (.node ⟨1815,3531,130071⟩ (.node ⟨1815,3498,137567⟩ (.empty) (.empty)) (.empty))) (.node ⟨1815,3795,34234⟩ (.node ⟨1815,3696,83760⟩ (.node ⟨1815,3630,104651⟩ (.empty) (.empty)) (.empty)) (.node ⟨1914,2310,308721⟩ (.node ⟨1914,2211,319240⟩ (.empty) (.empty)) (.empty))))) (.node ⟨1914,3399,169172⟩ (.node ⟨1914,3135,209602⟩ (.node ⟨1914,2970,231848⟩ (.node ⟨1914,2805,252552⟩ (.node ⟨1914,2409,298013⟩ (.empty) (.empty)) (.empty)) (.node ⟨1914,3102,214199⟩ (.node ⟨1914,3003,227538⟩ (.empty) (.empty)) (.empty))) (.node ⟨1914,3267,190308⟩ (.node ⟨1914,3234,195282⟩ (.node ⟨1914,3201,200150⟩ (.empty) (.empty)) (.empty)) (.node ⟨1914,3333,180011⟩ (.node ⟨1914,3300,185221⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1947,2343,303527⟩ (.node ⟨1914,3795,80476⟩ (.node ⟨1914,3696,109201⟩ (.node ⟨1914,3597,132024⟩ (.empty) (.empty)) (.empty)) (.node ⟨1947,2310,306949⟩ (.node ⟨1947,2112,327060⟩ (.empty) (.empty)) (.empty))) (.node ⟨1947,3102,215577⟩ (.node ⟨1947,2904,240790⟩ (.node ⟨1947,2409,296613⟩ (.empty) (.empty)) (.empty)) (.node ⟨1947,3300,187665⟩ (.node ⟨1947,3201,202029⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨2013,3267,196493⟩ (.node ⟨2013,2772,256198⟩ (.node ⟨2013,2211,312694⟩ (.node ⟨1947,3894,52933⟩ (.node ⟨1947,3795,89854⟩ (.node ⟨1947,3597,137003⟩ (.empty) (.empty)) (.empty)) (.node ⟨2013,2112,321909⟩ (.node ⟨2013,2013,330949⟩ (.empty) (.empty)) (.empty))) (.node ⟨2013,2409,293671⟩ (.node ⟨2013,2343,300107⟩ (.node ⟨2013,2310,303288⟩ (.empty) (.empty)) (.empty)) (.node ⟨2013,2607,273712⟩ (.node ⟨2013,2508,283821⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2013,3036,225996⟩ (.node ⟨2013,2904,241480⟩ (.node ⟨2013,2838,248926⟩ (.node ⟨2013,2805,252583⟩ (.empty) (.empty)) (.empty)) (.node ⟨2013,3003,229948⟩ (.node ⟨2013,2970,233844⟩ (.empty) (.empty)) (.empty))) (.node ⟨2013,3168,209572⟩ (.node ⟨2013,3135,213778⟩ (.node ⟨2013,3102,217915⟩ (.empty) (.empty)) (.empty)) (.node ⟨2013,3234,200934⟩ (.node ⟨2013,3201,205292⟩ (.empty) (.empty)) (.empty))))) (.node ⟨2046,2310,301399⟩ (.node ⟨2013,3597,145708⟩ (.node ⟨2013,3399,177760⟩ (.node ⟨2013,3333,187334⟩ (.node ⟨2013,3300,191961⟩ (.empty) (.empty)) (.empty)) (.node ⟨2013,3531,157058⟩ (.node ⟨2013,3498,162459⟩ (.empty) (.empty)) (.empty))) (.node ⟨2013,3795,105046⟩ (.node ⟨2013,3696,126931⟩ (.node ⟨2013,3630,139713⟩ (.empty) (.empty)) (.empty)) (.node ⟨2046,2244,307456⟩ (.node ⟨2013,3894,77453⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2112,2244,303109⟩ (.node ⟨2046,3894,86510⟩ (.node ⟨2046,3300,193842⟩ (.node ⟨2046,3201,206698⟩ (.empty) (.empty)) (.empty)) (.node ⟨2112,2211,305869⟩ (.node ⟨2112,2112,313999⟩ (.empty) (.empty)) (.empty))) (.node ⟨2112,2409,288920⟩ (.node ⟨2112,2343,294675⟩ (.node ⟨2112,2310,297512⟩ (.empty) (.empty)) (.empty)) (.node ⟨2112,2904,241817⟩ (.node ⟨2112,2772,255144⟩ (.empty) (.empty)) (.empty))))))) (.node ⟨2244,3300,202049⟩ (.node ⟨2211,2904,241418⟩ (.node ⟨2145,2211,303534⟩ (.node ⟨2112,3399,184443⟩ (.node ⟨2112,3201,209104⟩ (.node ⟨2112,3102,220492⟩ (.node ⟨2112,3003,231375⟩ (.empty) (.empty)) (.empty)) (.node ⟨2112,3333,192983⟩ (.node ⟨2112,3300,197125⟩ (.empty) (.empty)) (.empty))) (.node ⟨2112,3795,122235⟩ (.node ⟨2112,3696,140243⟩ (.node ⟨2112,3597,156280⟩ (.empty) (.empty)) (.empty)) (.node ⟨2112,3993,74660⟩ (.node ⟨2112,3894,101209⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2211,2310,291416⟩ (.node ⟨2145,3894,107346⟩ (.node ⟨2145,3300,198549⟩ (.node ⟨2145,3201,210120⟩ (.empty) (.empty)) (.empty)) (.node ⟨2211,2211,298775⟩ (.node ⟨2145,4092,49188⟩ (.empty) (.empty)) (.empty))) (.node ⟨2211,2772,253470⟩ (.node ⟨2211,2607,267735⟩ (.node ⟨2211,2409,283794⟩ (.empty) (.empty)) (.empty)) (.node ⟨2211,2838,247519⟩ (.node ⟨2211,2805,250513⟩ (.empty) (.empty)) (.empty))))) (.node ⟨2211,3399,189607⟩ (.node ⟨2211,3168,215297⟩ (.node ⟨2211,3036,228725⟩ (.node ⟨2211,3003,231963⟩ (.node ⟨2211,2970,235157⟩ (.empty) (.empty)) (.empty)) (.node ⟨2211,3135,218729⟩ (.node ⟨2211,3102,222110⟩ (.empty) (.empty)) (.empty))) (.node ⟨2211,3267,204667⟩ (.node ⟨2211,3234,208269⟩ (.node ⟨2211,3201,211811⟩ (.empty) (.empty)) (.empty)) (.node ⟨2211,3333,197275⟩ (.node ⟨2211,3300,201004⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2211,3795,135190⟩ (.node ⟨2211,3597,164573⟩ (.node ⟨2211,3531,173302⟩ (.node ⟨2211,3498,177513⟩ (.empty) (.empty)) (.empty)) (.node ⟨2211,3696,150573⟩ (.node ⟨2211,3630,160037⟩ (.empty) (.empty)) (.empty))) (.node ⟨2211,3993,97655⟩ (.node ⟨2211,3894,117887⟩ (.node ⟨2211,3828,129672⟩ (.empty) (.empty)) (.empty)) (.node ⟨2244,3201,212498⟩ (.node ⟨2211,4092,72070⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨2343,3399,194595⟩ (.node ⟨2310,3696,158712⟩ (.node ⟨2310,3234,210378⟩ (.node ⟨2310,3003,231825⟩ (.node ⟨2310,2970,234715⟩ (.node ⟨2310,2904,240375⟩ (.empty) (.empty)) (.empty)) (.node ⟨2310,3201,213583⟩ (.node ⟨2310,3102,222906⟩ (.empty) (.empty)) (.empty))) (.node ⟨2310,3333,200442⟩ (.node ⟨2310,3300,203810⟩ (.node ⟨2310,3267,207121⟩ (.empty) (.empty)) (.empty)) (.node ⟨2310,3597,171102⟩ (.node ⟨2310,3399,193528⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2343,2904,239897⟩ (.node ⟨2310,3993,113851⟩ (.node ⟨2310,3894,130502⟩ (.node ⟨2310,3795,145283⟩ (.empty) (.empty)) (.empty)) (.node ⟨2310,4216,61901⟩ (.node ⟨2310,4092,94352⟩ (.empty) (.empty)) (.empty))) (.node ⟨2343,3135,220047⟩ (.node ⟨2343,3102,223008⟩ (.node ⟨2343,3003,231634⟩ (.empty) (.empty)) (.empty)) (.node ⟨2343,3300,204536⟩ (.node ⟨2343,3201,213989⟩ (.empty) (.empty)) (.empty))))) (.node ⟨2409,2838,243716⟩ (.node ⟨2343,4216,71176⟩ (.node ⟨2343,3894,134052⟩ (.node ⟨2343,3795,148152⟩ (.node ⟨2343,3696,161029⟩ (.empty) (.empty)) (.empty)) (.node ⟨2343,4092,100133⟩ (.node ⟨2343,3993,118302⟩ (.empty) (.empty)) (.empty))) (.node ⟨2409,2739,250881⟩ (.node ⟨2409,2607,259947⟩ (.node ⟨2409,2409,272510⟩ (.empty) (.empty)) (.empty)) (.node ⟨2409,2805,246140⟩ (.node ⟨2409,2772,248528⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2409,3135,220219⟩ (.node ⟨2409,3003,231050⟩ (.node ⟨2409,2970,233658⟩ (.node ⟨2409,2904,238761⟩ (.empty) (.empty)) (.empty)) (.node ⟨2409,3102,222988⟩ (.node ⟨2409,3036,228402⟩ (.empty) (.empty)) (.empty))) (.node ⟨2409,3267,208701⟩ (.node ⟨2409,3234,211649⟩ (.node ⟨2409,3201,214551⟩ (.empty) (.empty)) (.empty)) (.node ⟨2409,3300,205705⟩ (.empty) (.empty))))))))) (.node ⟨3036,3894,169234⟩ (.node ⟨2739,3597,185836⟩ (.node ⟨2607,2640,248925⟩ (.node ⟨2508,3300,206816⟩ (.node ⟨2409,4158,97947⟩ (.node ⟨2409,3696,165154⟩ (.node ⟨2409,3531,183212⟩ (.node ⟨2409,3498,186605⟩ (.node ⟨2409,3399,196409⟩ (.empty) (.empty)) (.empty)) (.node ⟨2409,3630,172613⟩ (.node ⟨2409,3597,176220⟩ (.empty) (.empty)) (.empty))) (.node ⟨2409,3894,140365⟩ (.node ⟨2409,3828,149093⟩ (.node ⟨2409,3795,153269⟩ (.empty) (.empty)) (.empty)) (.node ⟨2409,4092,110092⟩ (.node ⟨2409,3993,126140⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2508,3036,227323⟩ (.node ⟨2508,2805,243233⟩ (.node ⟨2508,2706,249509⟩ (.node ⟨2409,4216,85874⟩ (.empty) (.empty)) (.empty)) (.node ⟨2508,3003,229707⟩ (.node ⟨2508,2904,236634⟩ (.empty) (.empty)) (.empty))) (.node ⟨2508,3201,214818⟩ (.node ⟨2508,3135,219940⟩ (.node ⟨2508,3102,222440⟩ (.empty) (.empty)) (.empty)) (.node ⟨2508,3267,209527⟩ (.node ⟨2508,3234,212194⟩ (.empty) (.empty)) (.empty))))) (.node ⟨2541,2640,252025⟩ (.node ⟨2508,3795,159618⟩ (.node ⟨2508,3498,189542⟩ (.node ⟨2508,3399,198404⟩ (.node ⟨2508,3333,204059⟩ (.empty) (.empty)) (.empty)) (.node ⟨2508,3696,170232⟩ (.node ⟨2508,3597,180175⟩ (.empty) (.empty)) (.empty))) (.node ⟨2508,4092,122070⟩ (.node ⟨2508,3993,135780⟩ (.node ⟨2508,3894,148198⟩ (.empty) (.empty)) (.empty)) (.node ⟨2508,4216,102297⟩ (.node ⟨2508,4158,111985⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2541,3597,181268⟩ (.node ⟨2541,3201,214765⟩ (.node ⟨2541,2805,242168⟩ (.node ⟨2541,2706,248190⟩ (.empty) (.empty)) (.empty)) (.node ⟨2541,3399,198894⟩ (.node ⟨2541,3300,207029⟩ (.empty) (.empty)) (.empty))) (.node ⟨2541,4158,115898⟩ (.node ⟨2541,3795,161429⟩ (.node ⟨2541,3696,171665⟩ (.empty) (.empty)) (.empty)) (.node ⟨2607,2607,250618⟩ (.node ⟨2541,4216,106783⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨2607,4158,122837⟩ (.node ⟨2607,3234,212098⟩ (.node ⟨2607,2970,229954⟩ (.node ⟨2607,2805,239899⟩ (.node ⟨2607,2739,243621⟩ (.node ⟨2607,2706,245426⟩ (.empty) (.empty)) (.empty)) (.node ⟨2607,2904,234042⟩ (.node ⟨2607,2838,237983⟩ (.empty) (.empty)) (.empty))) (.node ⟨2607,3102,221332⟩ (.node ⟨2607,3036,225718⟩ (.node ⟨2607,3003,227854⟩ (.empty) (.empty)) (.empty)) (.node ⟨2607,3201,214465⟩ (.node ⟨2607,3135,219082⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2607,3597,183151⟩ (.node ⟨2607,3333,204748⟩ (.node ⟨2607,3300,207240⟩ (.node ⟨2607,3267,209690⟩ (.empty) (.empty)) (.empty)) (.node ⟨2607,3498,191617⟩ (.node ⟨2607,3399,199633⟩ (.empty) (.empty)) (.empty))) (.node ⟨2607,3894,154451⟩ (.node ⟨2607,3795,164649⟩ (.node ⟨2607,3696,174185⟩ (.empty) (.empty)) (.empty)) (.node ⟨2607,4092,131494⟩ (.node ⟨2607,3993,143461⟩ (.empty) (.empty)) (.empty))))) (.node ⟨2706,3399,200191⟩ (.node ⟨2640,4216,118160⟩ (.node ⟨2640,3300,207243⟩ (.node ⟨2640,3201,214222⟩ (.node ⟨2607,4216,114672⟩ (.empty) (.empty)) (.empty)) (.node ⟨2640,4158,125924⟩ (.node ⟨2640,3795,166075⟩ (.empty) (.empty)) (.empty))) (.node ⟨2706,3201,213560⟩ (.node ⟨2706,3102,219717⟩ (.node ⟨2706,3003,225536⟩ (.empty) (.empty)) (.empty)) (.node ⟨2706,3300,207056⟩ (.node ⟨2706,3234,211431⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2706,4158,131448⟩ (.node ⟨2706,3795,168590⟩ (.node ⟨2706,3696,177188⟩ (.node ⟨2706,3597,185290⟩ (.empty) (.empty)) (.empty)) (.node ⟨2706,4092,139027⟩ (.node ⟨2706,3993,149617⟩ (.empty) (.empty)) (.empty))) (.node ⟨2739,3036,222840⟩ (.node ⟨2739,2739,237927⟩ (.node ⟨2706,4216,124380⟩ (.empty) (.empty)) (.empty)) (.node ⟨2739,3498,193238⟩ (.node ⟨2739,3201,213145⟩ (.empty) (.empty)) (.empty))))))) (.node ⟨2904,3498,193704⟩ (.node ⟨2805,3795,171610⟩ (.node ⟨2805,3003,222790⟩ (.node ⟨2772,3597,186305⟩ (.node ⟨2739,4216,127158⟩ (.node ⟨2739,4158,133922⟩ (.node ⟨2739,4092,141194⟩ (.empty) (.empty)) (.empty)) (.node ⟨2772,3333,204534⟩ (.node ⟨2772,3201,212676⟩ (.empty) (.empty)) (.empty))) (.node ⟨2772,4092,143210⟩ (.node ⟨2772,3993,153022⟩ (.node ⟨2772,3795,170697⟩ (.empty) (.empty)) (.empty)) (.node ⟨2805,2904,227599⟩ (.node ⟨2805,2805,232063⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2805,3300,206327⟩ (.node ⟨2805,3201,212154⟩ (.node ⟨2805,3135,215850⟩ (.node ⟨2805,3102,217641⟩ (.empty) (.empty)) (.empty)) (.node ⟨2805,3267,208308⟩ (.node ⟨2805,3234,210250⟩ (.empty) (.empty)) (.empty))) (.node ⟨2805,3498,193617⟩ (.node ⟨2805,3399,200153⟩ (.node ⟨2805,3333,204308⟩ (.empty) (.empty)) (.empty)) (.node ⟨2805,3696,179377⟩ (.node ⟨2805,3597,186700⟩ (.empty) (.empty)) (.empty))))) (.node ⟨2838,3795,172435⟩ (.node ⟨2838,2838,229241⟩ (.node ⟨2805,4092,145085⟩ (.node ⟨2805,3993,154540⟩ (.node ⟨2805,3894,163353⟩ (.empty) (.empty)) (.empty)) (.node ⟨2805,4216,132145⟩ (.node ⟨2805,4158,138366⟩ (.empty) (.empty)) (.empty))) (.node ⟨2838,3498,193707⟩ (.node ⟨2838,3102,216853⟩ (.node ⟨2838,2970,223353⟩ (.empty) (.empty)) (.empty)) (.node ⟨2838,3696,179944⟩ (.node ⟨2838,3597,187024⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2904,3102,215138⟩ (.node ⟨2838,4216,134383⟩ (.node ⟨2838,4092,146827⟩ (.node ⟨2838,3993,155945⟩ (.empty) (.empty)) (.empty)) (.node ⟨2904,3036,218180⟩ (.node ⟨2904,2904,223802⟩ (.empty) (.empty)) (.empty))) (.node ⟨2904,3300,205105⟩ (.node ⟨2904,3234,208600⟩ (.node ⟨2904,3201,210291⟩ (.empty) (.empty)) (.empty)) (.node ⟨2904,3399,199579⟩ (.node ⟨2904,3333,203301⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨3003,3135,210864⟩ (.node ⟨2970,3333,202370⟩ (.node ⟨2904,3993,158438⟩ (.node ⟨2904,3729,178562⟩ (.node ⟨2904,3696,180855⟩ (.node ⟨2904,3597,187469⟩ (.empty) (.empty)) (.empty)) (.node ⟨2904,3894,166380⟩ (.node ⟨2904,3795,173837⟩ (.empty) (.empty)) (.empty))) (.node ⟨2904,4216,138409⟩ (.node ⟨2904,4158,143943⟩ (.node ⟨2904,4092,149948⟩ (.empty) (.empty)) (.empty)) (.node ⟨2970,3201,208812⟩ (.node ⟨2970,2970,218620⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2970,3828,172657⟩ (.node ⟨2970,3597,187660⟩ (.node ⟨2970,3531,191571⟩ (.node ⟨2970,3498,193467⟩ (.empty) (.empty)) (.empty)) (.node ⟨2970,3795,174932⟩ (.node ⟨2970,3696,181488⟩ (.empty) (.empty)) (.empty))) (.node ⟨2970,4216,141899⟩ (.node ⟨2970,4092,152627⟩ (.node ⟨2970,3993,160545⟩ (.empty) (.empty)) (.empty)) (.node ⟨3003,3102,212237⟩ (.node ⟨3003,3003,216121⟩ (.empty) (.empty)) (.empty))))) (.node ⟨3003,3894,168636⟩ (.node ⟨3003,3399,198518⟩ (.node ⟨3003,3267,204993⟩ (.node ⟨3003,3234,206518⟩ (.node ⟨3003,3201,208004⟩ (.empty) (.empty)) (.empty)) (.node ⟨3003,3333,201831⟩ (.node ⟨3003,3300,203431⟩ (.empty) (.empty)) (.empty))) (.node ⟨3003,3630,185720⟩ (.node ⟨3003,3597,187666⟩ (.node ⟨3003,3498,193265⟩ (.empty) (.empty)) (.empty)) (.node ⟨3003,3795,175372⟩ (.node ⟨3003,3696,181707⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3036,3201,207153⟩ (.node ⟨3003,4158,148421⟩ (.node ⟨3003,4092,153816⟩ (.node ⟨3003,3993,161466⟩ (.empty) (.empty)) (.empty)) (.node ⟨3036,3102,211185⟩ (.node ⟨3003,4216,143464⟩ (.empty) (.empty)) (.empty))) (.node ⟨3036,3597,187614⟩ (.node ⟨3036,3498,193011⟩ (.node ⟨3036,3399,198064⟩ (.empty) (.empty)) (.empty)) (.node ⟨3036,3795,175744⟩ (.empty) (.empty)))))))) (.node ⟨3300,4092,160783⟩ (.node ⟨3201,3300,198852⟩ (.node ⟨3135,3234,203118⟩ (.node ⟨3102,3597,187347⟩ (.node ⟨3102,3201,205322⟩ (.node ⟨3036,4158,149702⟩ (.node ⟨3036,4092,154912⟩ (.node ⟨3036,3993,162304⟩ (.empty) (.empty)) (.empty)) (.node ⟨3102,3102,208959⟩ (.node ⟨3036,4216,144918⟩ (.empty) (.empty)) (.empty))) (.node ⟨3102,3399,197012⟩ (.node ⟨3102,3300,201337⟩ (.node ⟨3102,3267,202704⟩ (.empty) (.empty)) (.empty)) (.node ⟨3102,3531,190719⟩ (.node ⟨3102,3498,192349⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3102,4092,156840⟩ (.node ⟨3102,3828,174312⟩ (.node ⟨3102,3795,176295⟩ (.node ⟨3102,3696,181999⟩ (.empty) (.empty)) (.empty)) (.node ⟨3102,3993,163744⟩ (.node ⟨3102,3894,170218⟩ (.empty) (.empty)) (.empty))) (.node ⟨3102,5013,47666⟩ (.node ⟨3102,4216,147518⟩ (.node ⟨3102,4158,151977⟩ (.empty) (.empty)) (.empty)) (.node ⟨3135,3201,204344⟩ (.node ⟨3135,3135,206679⟩ (.empty) (.empty)) (.empty))))) (.node ⟨3135,4092,157680⟩ (.node ⟨3135,3597,187134⟩ (.node ⟨3135,3333,199211⟩ (.node ⟨3135,3300,200551⟩ (.node ⟨3135,3267,201854⟩ (.empty) (.empty)) (.empty)) (.node ⟨3135,3531,190378⟩ (.node ⟨3135,3399,196416⟩ (.empty) (.empty)) (.empty))) (.node ⟨3135,3828,174564⟩ (.node ⟨3135,3795,176478⟩ (.node ⟨3135,3696,181982⟩ (.empty) (.empty)) (.empty)) (.node ⟨3135,3993,164353⟩ (.node ⟨3135,3894,170609⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3168,3795,176603⟩ (.node ⟨3135,5013,55297⟩ (.node ⟨3135,4216,148674⟩ (.node ⟨3135,4158,152982⟩ (.empty) (.empty)) (.empty)) (.node ⟨3168,3597,186870⟩ (.node ⟨3168,3333,198445⟩ (.empty) (.empty)) (.empty))) (.node ⟨3201,3201,202266⟩ (.node ⟨3168,5013,61758⟩ (.node ⟨3168,4216,149741⟩ (.empty) (.empty)) (.empty)) (.node ⟨3201,3267,200029⟩ (.node ⟨3201,3234,201167⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨3234,3894,171408⟩ (.node ⟨3201,3993,165364⟩ (.node ⟨3201,3630,185005⟩ (.node ⟨3201,3498,190993⟩ (.node ⟨3201,3399,195092⟩ (.node ⟨3201,3333,197636⟩ (.empty) (.empty)) (.empty)) (.node ⟨3201,3597,186558⟩ (.node ⟨3201,3531,189552⟩ (.empty) (.empty)) (.empty))) (.node ⟨3201,3795,176671⟩ (.node ⟨3201,3729,180119⟩ (.node ⟨3201,3696,181786⟩ (.empty) (.empty)) (.empty)) (.node ⟨3201,3894,171202⟩ (.node ⟨3201,3828,174888⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3234,3300,197940⟩ (.node ⟨3201,4216,150723⟩ (.node ⟨3201,4158,154744⟩ (.node ⟨3201,4092,159132⟩ (.empty) (.empty)) (.empty)) (.node ⟨3234,3234,200131⟩ (.node ⟨3201,5013,67393⟩ (.empty) (.empty)) (.empty))) (.node ⟨3234,3630,184705⟩ (.node ⟨3234,3597,186197⟩ (.node ⟨3234,3399,194364⟩ (.empty) (.empty)) (.empty)) (.node ⟨3234,3795,176683⟩ (.node ⟨3234,3696,181610⟩ (.empty) (.empty)) (.empty))))) (.node ⟨3267,3993,166115⟩ (.node ⟨3267,3267,198041⟩ (.node ⟨3234,4158,155509⟩ (.node ⟨3234,4092,159750⟩ (.node ⟨3234,3993,165771⟩ (.empty) (.empty)) (.empty)) (.node ⟨3234,5013,72401⟩ (.node ⟨3234,4216,151624⟩ (.empty) (.empty)) (.empty))) (.node ⟨3267,3696,181384⟩ (.node ⟨3267,3597,185789⟩ (.node ⟨3267,3300,196988⟩ (.empty) (.empty)) (.empty)) (.node ⟨3267,3894,171557⟩ (.node ⟨3267,3795,176643⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3300,3597,185336⟩ (.node ⟨3300,3300,195995⟩ (.node ⟨3267,5013,76909⟩ (.node ⟨3267,4216,152447⟩ (.empty) (.empty)) (.empty)) (.node ⟨3300,3498,189228⟩ (.node ⟨3300,3399,192783⟩ (.empty) (.empty)) (.empty))) (.node ⟨3300,3795,176550⟩ (.node ⟨3300,3696,181110⟩ (.node ⟨3300,3630,183964⟩ (.empty) (.empty)) (.empty)) (.node ⟨3300,3993,166400⟩ (.node ⟨3300,3894,171650⟩ (.empty) (.empty)) (.empty))))))) (.node ⟨3597,4158,159673⟩ (.node ⟨3399,4216,155027⟩ (.node ⟨3333,5013,84754⟩ (.node ⟨3333,3597,184838⟩ (.node ⟨3300,5013,81005⟩ (.node ⟨3300,4216,153196⟩ (.node ⟨3300,4158,156824⟩ (.empty) (.empty)) (.empty)) (.node ⟨3333,3498,188553⟩ (.node ⟨3333,3333,193992⟩ (.empty) (.empty)) (.empty))) (.node ⟨3333,3993,166626⟩ (.node ⟨3333,3795,176408⟩ (.node ⟨3333,3696,180789⟩ (.empty) (.empty)) (.empty)) (.node ⟨3333,4216,153873⟩ (.node ⟨3333,4092,161203⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3399,3795,175977⟩ (.node ⟨3399,3531,185995⟩ (.node ⟨3399,3498,187080⟩ (.node ⟨3399,3399,190108⟩ (.empty) (.empty)) (.empty)) (.node ⟨3399,3696,180010⟩ (.node ⟨3399,3597,183712⟩ (.empty) (.empty)) (.empty))) (.node ⟨3399,3993,166911⟩ (.node ⟨3399,3894,171613⟩ (.node ⟨3399,3828,174559⟩ (.empty) (.empty)) (.empty)) (.node ⟨3399,4158,158298⟩ (.node ⟨3399,4092,161863⟩ (.empty) (.empty)) (.empty))))) (.node ⟨3531,3894,170877⟩ (.node ⟨3498,4092,162431⟩ (.node ⟨3498,3597,181709⟩ (.node ⟨3498,3498,184569⟩ (.node ⟨3399,5013,91390⟩ (.empty) (.empty)) (.empty)) (.node ⟨3498,3993,166947⟩ (.node ⟨3498,3795,174985⟩ (.empty) (.empty)) (.empty))) (.node ⟨3498,5013,99654⟩ (.node ⟨3498,4216,156288⟩ (.node ⟨3498,4158,159230⟩ (.empty) (.empty)) (.empty)) (.node ⟨3531,3828,173373⟩ (.node ⟨3531,3531,182794⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3597,3729,175666⟩ (.node ⟨3531,5013,102044⟩ (.node ⟨3531,4216,156592⟩ (.node ⟨3531,3993,166861⟩ (.empty) (.empty)) (.empty)) (.node ⟨3597,3696,176642⟩ (.node ⟨3597,3597,179348⟩ (.empty) (.empty)) (.empty))) (.node ⟨3597,3894,170237⟩ (.node ⟨3597,3828,172517⟩ (.node ⟨3597,3795,173603⟩ (.empty) (.empty)) (.empty)) (.node ⟨3597,4092,162532⟩ (.node ⟨3597,3993,166547⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨3828,4216,157045⟩ (.node ⟨3696,4216,157322⟩ (.node ⟨3696,3696,174418⟩ (.node ⟨3630,4092,162469⟩ (.node ⟨3597,5013,106368⟩ (.node ⟨3597,4216,157038⟩ (.empty) (.empty)) (.empty)) (.node ⟨3630,5013,108326⟩ (.node ⟨3630,4216,157182⟩ (.empty) (.empty)) (.empty))) (.node ⟨3696,3993,165743⟩ (.node ⟨3696,3894,168960⟩ (.node ⟨3696,3795,171854⟩ (.empty) (.empty)) (.empty)) (.node ⟨3696,4158,159670⟩ (.node ⟨3696,4092,162206⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3795,3894,167321⟩ (.node ⟨3729,3993,165390⟩ (.node ⟨3729,3729,172835⟩ (.node ⟨3696,5013,111879⟩ (.empty) (.empty)) (.empty)) (.node ⟨3795,3795,169755⟩ (.node ⟨3729,5013,113491⟩ (.empty) (.empty)) (.empty))) (.node ⟨3795,4158,159255⟩ (.node ⟨3795,4092,161483⟩ (.node ⟨3795,3993,164562⟩ (.empty) (.empty)) (.empty)) (.node ⟨3795,5013,116415⟩ (.node ⟨3795,4216,157181⟩ (.empty) (.empty)) (.empty))))) (.node ⟨3993,5013,123162⟩ (.node ⟨3894,4216,156645⟩ (.node ⟨3894,3993,163024⟩ (.node ⟨3894,3894,165338⟩ (.node ⟨3828,5013,117739⟩ (.empty) (.empty)) (.empty)) (.node ⟨3894,4158,158457⟩ (.node ⟨3894,4092,160389⟩ (.empty) (.empty)) (.empty))) (.node ⟨3993,4092,158945⟩ (.node ⟨3993,3993,161148⟩ (.node ⟨3894,5013,120136⟩ (.empty) (.empty)) (.empty)) (.node ⟨3993,4216,155740⟩ (.node ⟨3993,4158,157300⟩ (.empty) (.empty)) (.empty)))) (.node ⟨4158,4216,153467⟩ (.node ⟨4092,4216,154487⟩ (.node ⟨4092,4158,155802⟩ (.node ⟨4092,4092,157167⟩ (.empty) (.empty)) (.empty)) (.node ⟨4158,4158,154621⟩ (.node ⟨4092,5013,125581⟩ (.empty) (.empty)) (.empty))) (.node ⟨4216,5013,127864⟩ (.node ⟨4216,4216,152452⟩ (.node ⟨4158,5013,126893⟩ (.empty) (.empty)) (.empty)) (.node ⟨5013,5013,127850⟩ (.empty) (.empty)))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem table5_verified : tableOK table5 = true := by decide

def initialBox5 : Box :=
  ⟨fun i => if i.val < 9 then 1000 else 5013,
   fun i => if i.val < 9 then 4216 else 5013⟩

def aB : Box := initialBox5

def aBl : Box := ⟨fun i => (#[1000,1000,1000,1000,1000,1000,1000,1000,1000,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBl_edge : goLeft aB 0 2607 = aBl :=
  box_congr _ _ (by decide) (by decide)

def aBll : Box := ⟨fun i => (#[1000,1000,1000,1000,1000,1000,1000,1000,1000,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,2607,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBll_edge : goLeft aBl 8 2607 = aBll :=
  box_congr _ _ (by decide) (by decide)

def uBll : Tree := .assign 0 7 [240390,240390,240390,240390,240390,240390,240390,240390,240390] [0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBll_ok : check table5 aBll uBll = true := by decide

def aBlr : Box := ⟨fun i => (#[1000,1000,1000,1000,1000,1000,1000,1000,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlr_edge : goRight aBl 8 2607 = aBlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrl : Box := ⟨fun i => (#[1000,1000,1000,1000,1000,1000,1000,1000,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,2607,2607,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrl_edge : goLeft aBlr 4 2607 = aBlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrl : Tree := .assign 0 3 [240390,240390,240390,240390,240390] [0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrl_ok : check table5 aBlrl uBlrl = true := by decide

def aBlrr : Box := ⟨fun i => (#[1000,1000,1000,1000,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrr_edge : goRight aBlr 4 2607 = aBlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrl : Box := ⟨fun i => (#[1000,1000,1000,1000,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrl_edge : goLeft aBlrr 3 2607 = aBlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrll : Box := ⟨fun i => (#[1000,1000,1000,1000,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrll_edge : goLeft aBlrrl 0 1815 = aBlrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrlll : Box := ⟨fun i => (#[1000,1000,1000,1000,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,2607,3399,3399,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrlll_edge : goLeft aBlrrll 8 3399 = aBlrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrlll : Tree := .split 2 1815 (.assign 0 2 [371450,371450,371450,240390] [0,0,0,-131060]) (.assign 2 5 [158102,158102,190108,190108,190108,190108,190108] [-32006,-32006,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrlll_ok : check table5 aBlrrlll uBlrrlll = true := by decide

def aBlrrllr : Box := ⟨fun i => (#[1000,1000,1000,1000,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllr_edge : goRight aBlrrll 8 3399 = aBlrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrllrl : Box := ⟨fun i => (#[1000,1000,1000,1000,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,1815,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrl_edge : goLeft aBlrrllr 2 1815 = aBlrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrl : Tree := .assign 0 2 [371450,371450,371450,240390] [0,0,0,-131060]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrl_ok : check table5 aBlrrllrl uBlrrllrl = true := by decide

def aBlrrllrr : Box := ⟨fun i => (#[1000,1000,1815,1815,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrr_edge : goRight aBlrrllr 2 1815 = aBlrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrllrrl : Box := ⟨fun i => (#[1000,1000,1815,1815,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,2607,3399,3399,3399,3399,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrl_edge : goLeft aBlrrllrr 7 3399 = aBlrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrrl : Tree := .assign 2 4 [158102,158102,190108,190108,190108,190108] [-32006,-32006,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrrl_ok : check table5 aBlrrllrrl uBlrrllrrl = true := by decide

def aBlrrllrrr : Box := ⟨fun i => (#[1000,1000,1815,1815,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrr_edge : goRight aBlrrllrr 7 3399 = aBlrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrllrrrl : Box := ⟨fun i => (#[1000,1000,1815,1815,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrl_edge : goLeft aBlrrllrrr 0 1419 = aBlrrllrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrllrrrll : Box := ⟨fun i => (#[1000,1000,1815,1815,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrll_edge : goLeft aBlrrllrrrl 6 3399 = aBlrrllrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrrrll : Tree := .split 2 2211 (.assign 0 2 [298775,298775,298775,240390] [0,0,0,-58385]) (.split 1 1815 (.split 1 1419 (.split 8 3795 (.assign 2 5 [160649,160649,190108,190108,190108,135691,135691] [-501,-501,0,0,0,-25459,-25459]) (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197]))) (.assign 0 2 [264488,298814,274716,274716] [-34326,0,-24098,-24098])) (.assign 1 4 [158102,189607,189607,189607,189607,189607] [-31505,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrrrll_ok : check table5 aBlrrllrrrll uBlrrllrrrll = true := by decide

def aBlrrllrrrlr : Box := ⟨fun i => (#[1000,1000,1815,1815,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlr_edge : goRight aBlrrllrrrl 6 3399 = aBlrrllrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrllrrrlrl : Box := ⟨fun i => (#[1000,1000,1815,1815,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlrl_edge : goLeft aBlrrllrrrlr 2 2211 = aBlrrllrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrrrlrl : Tree := .assign 0 2 [298775,298775,298775,240390] [0,0,0,-58385]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrrrlrl_ok : check table5 aBlrrllrrrlrl uBlrrllrrrlrl = true := by decide

def aBlrrllrrrlrr : Box := ⟨fun i => (#[1000,1000,2211,2211,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlrr_edge : goRight aBlrrllrrrlr 2 2211 = aBlrrllrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrllrrrlrrl : Box := ⟨fun i => (#[1000,1000,2211,2211,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlrrl_edge : goLeft aBlrrllrrrlrr 5 3399 = aBlrrllrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrrrlrrl : Tree := .split 8 3795 (.assign 2 5 [160649,160649,190108,190108,164649,164649,164649] [-29459,-29459,0,0,-25459,-25459,-25459]) (.split 1 1815 (.split 1 1419 (.split 7 3795 (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197])) (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197]))) (.assign 0 2 [264488,298814,274716,274716] [-34326,0,-24098,-24098])) (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.assign 1 3 [250618,250618,250618,189607,189607] [0,0,0,-61011,-61011])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrrrlrrl_ok : check table5 aBlrrllrrrlrrl uBlrrllrrrlrrl = true := by decide

def aBlrrllrrrlrrr : Box := ⟨fun i => (#[1000,1000,2211,2211,2607,3399,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlrrr_edge : goRight aBlrrllrrrlrr 5 3399 = aBlrrllrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrllrrrlrrrl : Box := ⟨fun i => (#[1000,1000,2211,2211,2607,3399,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,3795,3795,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlrrrl_edge : goLeft aBlrrllrrrlrrr 5 3795 = aBlrrllrrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrllrrrlrrrll : Box := ⟨fun i => (#[1000,1000,2211,2211,2607,3399,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,2607,3795,3795,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlrrrll_edge : goLeft aBlrrllrrrlrrrl 1 1815 = aBlrrllrrrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrrrlrrrll : Tree := .split 1 1419 (.split 4 3201 (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197])) (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197]))) (.assign 0 2 [264488,298814,274716,274716] [-34326,0,-24098,-24098])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrrrlrrrll_ok : check table5 aBlrrllrrrlrrrll uBlrrllrrrlrrrll = true := by decide

def aBlrrllrrrlrrrlr : Box := ⟨fun i => (#[1000,1815,2211,2211,2607,3399,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,3795,3795,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlrrrlr_edge : goRight aBlrrllrrrlrrrl 1 1815 = aBlrrllrrrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrrrlrrrlr : Tree := .split 6 3795 (.split 4 3201 (.split 8 3795 (.assign 2 5 [135190,135190,164649,169755,169755,169755,169755] [-34565,-34565,-5106,0,0,0,0]) (.split 7 3795 (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.assign 1 5 [211811,211811,211811,241270,164649,164649,164649] [-29459,-29459,-29459,0,-76621,-76621,-76621])) (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.split 4 2904 (.assign 1 4 [234042,234042,234042,234042,135190,135190] [0,0,0,0,-98852,-98852]) (.split 1 2409 (.assign 0 2 [249719,269276,259947,259947] [-19557,0,-9329,-9329]) (.assign 1 5 [214465,214465,214465,235033,173837,173837,106442] [-20568,-20568,-20568,0,-61196,-61196,-128591])))))) (.split 8 3795 (.assign 2 5 [135190,135190,169755,169755,169755,169755,169755] [-34565,-34565,0,0,0,0,0]) (.split 7 3795 (.split 2 2409 (.assign 0 2 [252953,272510,272510,240390] [0,0,0,-12563]) (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.assign 1 5 [135190,153269,153269,169755,169755,169755,169755] [-34565,-16486,-16486,0,0,0,0]))) (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.split 4 3498 (.split 1 2409 (.assign 0 2 [249719,269276,259947,259947] [-19557,0,-9329,-9329]) (.assign 1 6 [158499,158499,158499,180215,174985,174985,107590,107590] [-21716,-21716,-21716,0,-5230,-5230,-72625,-72625])) (.assign 4 8 [99654,99654,99654,116415,116415,116415,116415,116415,116415,116415] [-16761,-16761,-16761,0,0,0,0,0,0,0])))))) (.assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrrrlrrrlr_ok : check table5 aBlrrllrrrlrrrlr uBlrrllrrrlrrrlr = true := by decide

def uBlrrllrrrlrrrl : Tree := .split 1 1815 uBlrrllrrrlrrrll uBlrrllrrrlrrrlr

theorem uBlrrllrrrlrrrl_ok : check table5 aBlrrllrrrlrrrl uBlrrllrrrlrrrl = true := by
  rw [uBlrrllrrrlrrrl,check,Bool.and_eq_true,aBlrrllrrrlrrrll_edge,aBlrrllrrrlrrrlr_edge]
  exact ⟨uBlrrllrrrlrrrll_ok,uBlrrllrrrlrrrlr_ok⟩

def aBlrrllrrrlrrrr : Box := ⟨fun i => (#[1000,1000,2211,2211,2607,3795,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrlrrrr_edge : goRight aBlrrllrrrlrrr 5 3795 = aBlrrllrrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrrrlrrrr : Tree := .assign 5 7 [116415,116415,116415,116415,127850,127850,127850,127850,127850] [-11435,-11435,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrrrlrrrr_ok : check table5 aBlrrllrrrlrrrr uBlrrllrrrlrrrr = true := by decide

def uBlrrllrrrlrrr : Tree := .split 5 3795 uBlrrllrrrlrrrl uBlrrllrrrlrrrr

theorem uBlrrllrrrlrrr_ok : check table5 aBlrrllrrrlrrr uBlrrllrrrlrrr = true := by
  rw [uBlrrllrrrlrrr,check,Bool.and_eq_true,aBlrrllrrrlrrrl_edge,aBlrrllrrrlrrrr_edge]
  exact ⟨uBlrrllrrrlrrrl_ok,uBlrrllrrrlrrrr_ok⟩

def uBlrrllrrrlrr : Tree := .split 5 3399 uBlrrllrrrlrrl uBlrrllrrrlrrr

theorem uBlrrllrrrlrr_ok : check table5 aBlrrllrrrlrr uBlrrllrrrlrr = true := by
  rw [uBlrrllrrrlrr,check,Bool.and_eq_true,aBlrrllrrrlrrl_edge,aBlrrllrrrlrrr_edge]
  exact ⟨uBlrrllrrrlrrl_ok,uBlrrllrrrlrrr_ok⟩

def uBlrrllrrrlr : Tree := .split 2 2211 uBlrrllrrrlrl uBlrrllrrrlrr

theorem uBlrrllrrrlr_ok : check table5 aBlrrllrrrlr uBlrrllrrrlr = true := by
  rw [uBlrrllrrrlr,check,Bool.and_eq_true,aBlrrllrrrlrl_edge,aBlrrllrrrlrr_edge]
  exact ⟨uBlrrllrrrlrl_ok,uBlrrllrrrlrr_ok⟩

def uBlrrllrrrl : Tree := .split 6 3399 uBlrrllrrrll uBlrrllrrrlr

theorem uBlrrllrrrl_ok : check table5 aBlrrllrrrl uBlrrllrrrl = true := by
  rw [uBlrrllrrrl,check,Bool.and_eq_true,aBlrrllrrrll_edge,aBlrrllrrrlr_edge]
  exact ⟨uBlrrllrrrll_ok,uBlrrllrrrlr_ok⟩

def aBlrrllrrrr : Box := ⟨fun i => (#[1419,1419,1815,1815,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrllrrrr_edge : goRight aBlrrllrrr 0 1419 = aBlrrllrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrllrrrr : Tree := .assign 0 2 [298814,274716,274716,274716] [0,-24098,-24098,-24098]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrllrrrr_ok : check table5 aBlrrllrrrr uBlrrllrrrr = true := by decide

def uBlrrllrrr : Tree := .split 0 1419 uBlrrllrrrl uBlrrllrrrr

theorem uBlrrllrrr_ok : check table5 aBlrrllrrr uBlrrllrrr = true := by
  rw [uBlrrllrrr,check,Bool.and_eq_true,aBlrrllrrrl_edge,aBlrrllrrrr_edge]
  exact ⟨uBlrrllrrrl_ok,uBlrrllrrrr_ok⟩

def uBlrrllrr : Tree := .split 7 3399 uBlrrllrrl uBlrrllrrr

theorem uBlrrllrr_ok : check table5 aBlrrllrr uBlrrllrr = true := by
  rw [uBlrrllrr,check,Bool.and_eq_true,aBlrrllrrl_edge,aBlrrllrrr_edge]
  exact ⟨uBlrrllrrl_ok,uBlrrllrrr_ok⟩

def uBlrrllr : Tree := .split 2 1815 uBlrrllrl uBlrrllrr

theorem uBlrrllr_ok : check table5 aBlrrllr uBlrrllr = true := by
  rw [uBlrrllr,check,Bool.and_eq_true,aBlrrllrl_edge,aBlrrllrr_edge]
  exact ⟨uBlrrllrl_ok,uBlrrllrr_ok⟩

def uBlrrll : Tree := .split 8 3399 uBlrrlll uBlrrllr

theorem uBlrrll_ok : check table5 aBlrrll uBlrrll = true := by
  rw [uBlrrll,check,Bool.and_eq_true,aBlrrlll_edge,aBlrrllr_edge]
  exact ⟨uBlrrlll_ok,uBlrrllr_ok⟩

def aBlrrlr : Box := ⟨fun i => (#[1815,1815,1815,1815,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,2607,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrlr_edge : goRight aBlrrl 0 1815 = aBlrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrlr : Tree := .assign 0 2 [250618,250618,250618,250618] [0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrlr_ok : check table5 aBlrrlr uBlrrlr = true := by decide

def uBlrrl : Tree := .split 0 1815 uBlrrll uBlrrlr

theorem uBlrrl_ok : check table5 aBlrrl uBlrrl = true := by
  rw [uBlrrl,check,Bool.and_eq_true,aBlrrll_edge,aBlrrlr_edge]
  exact ⟨uBlrrll_ok,uBlrrlr_ok⟩

def aBlrrr : Box := ⟨fun i => (#[1000,1000,1000,2607,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrr_edge : goRight aBlrr 3 2607 = aBlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrl : Box := ⟨fun i => (#[1000,1000,1000,2607,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,3399,3399,3399,3399,3399,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrl_edge : goLeft aBlrrr 8 3399 = aBlrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrl : Tree := .assign 3 4 [190108,190108,190108,190108,190108,190108] [0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrl_ok : check table5 aBlrrrl uBlrrrl = true := by decide

def aBlrrrr : Box := ⟨fun i => (#[1000,1000,1000,2607,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrr_edge : goRight aBlrrr 8 3399 = aBlrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrl : Box := ⟨fun i => (#[1000,1000,1000,2607,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrl_edge : goLeft aBlrrrr 2 2607 = aBlrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrll : Box := ⟨fun i => (#[1000,1000,1000,2607,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrll_edge : goLeft aBlrrrrl 3 3399 = aBlrrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrlll : Box := ⟨fun i => (#[1000,1000,1000,2607,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,3399,3399,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrlll_edge : goLeft aBlrrrrll 7 3399 = aBlrrrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrlll : Tree := .split 2 1815 (.assign 0 1 [371450,371450,371450] [0,0,0]) (.assign 2 4 [158102,190108,190108,190108,190108,190108] [-32006,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrlll_ok : check table5 aBlrrrrlll uBlrrrrlll = true := by decide

def aBlrrrrllr : Box := ⟨fun i => (#[1000,1000,1000,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllr_edge : goRight aBlrrrrll 7 3399 = aBlrrrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrl : Box := ⟨fun i => (#[1000,1000,1000,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,1815,3399,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrl_edge : goLeft aBlrrrrllr 2 1815 = aBlrrrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrl : Tree := .assign 0 1 [371450,371450,371450] [0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrl_ok : check table5 aBlrrrrllrl uBlrrrrllrl = true := by decide

def aBlrrrrllrr : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrr_edge : goRight aBlrrrrllr 2 1815 = aBlrrrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrl : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrl_edge : goLeft aBlrrrrllrr 6 3399 = aBlrrrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrll_edge : goLeft aBlrrrrllrrl 0 1815 = aBlrrrrllrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrlll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlll_edge : goLeft aBlrrrrllrrll 1 1815 = aBlrrrrllrrlll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrllll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2211,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrllll_edge : goLeft aBlrrrrllrrlll 2 2211 = aBlrrrrllrrllll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrllll : Tree := .assign 0 1 [371450,371450,325490] [0,0,-45960]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrllll_ok : check table5 aBlrrrrllrrllll uBlrrrrllrrllll = true := by decide

def aBlrrrrllrrlllr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlllr_edge : goRight aBlrrrrllrrlll 2 2211 = aBlrrrrllrrlllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrlllrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlllrl_edge : goLeft aBlrrrrllrrlllr 8 3795 = aBlrrrrllrrlllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrlllrl : Tree := .assign 2 5 [160649,190108,190108,190108,190108,164649,164649] [-29459,0,0,0,0,-25459,-25459]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrlllrl_ok : check table5 aBlrrrrllrrlllrl uBlrrrrllrrlllrl = true := by decide

def aBlrrrrllrrlllrr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,2607,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlllrr_edge : goRight aBlrrrrllrrlllr 8 3795 = aBlrrrrllrrlllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrlllrrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,2607,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3399,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlllrrl_edge : goLeft aBlrrrrllrrlllrr 7 3795 = aBlrrrrllrrlllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrlllrrl : Tree := .assign 2 4 [160649,190108,190108,190108,190108,135691] [-501,0,0,0,0,-25459]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrlllrrl_ok : check table5 aBlrrrrllrrlllrrl uBlrrrrllrrlllrrl = true := by decide

def aBlrrrrllrrlllrrr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,2607,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlllrrr_edge : goRight aBlrrrrllrrlllrr 7 3795 = aBlrrrrllrrlllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrlllrrrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,2607,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlllrrrl_edge : goLeft aBlrrrrllrrlllrrr 1 1419 = aBlrrrrllrrlllrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrlllrrrl : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrlllrrrl_ok : check table5 aBlrrrrllrrlllrrrl uBlrrrrllrrlllrrrl = true := by decide

def aBlrrrrllrrlllrrrr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,2607,2607,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlllrrrr_edge : goRight aBlrrrrllrrlllrrr 1 1419 = aBlrrrrllrrlllrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrlllrrrr : Tree := .split 5 3003 (.assign 1 3 [202874,239587,227854,227854,227854] [-36713,0,-11733,-11733,-11733]) (.split 0 1419 (.split 2 2409 (.assign 0 1 [418646,418218,302328] [0,-428,-116318]) (.split 4 3003 (.assign 2 3 [214012,216121,216121,198518,198518] [-2109,0,0,-17603,-17603]) (.split 3 3003 (.split 8 3993 (.assign 2 5 [154782,172103,190108,190108,190108,143461,143461] [-17321,0,0,0,0,-28642,-28642]) (.split 3 2805 (.split 7 3993 (.assign 2 5 [143305,172103,190108,190108,190108,143461,103195] [-17321,0,0,0,0,-28642,-57431]) (.split 1 1617 (.split 0 1221 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343]))) (.assign 1 4 [133592,205934,209158,199633,199633,199633] [-75566,-3224,0,-9525,-9525,-9525]))) (.assign 2 5 [132518,178789,190108,190108,190108,132145,132145] [-46271,0,0,0,0,-46644,-46644]))) (.assign 2 5 [132518,190108,190108,190108,190108,143464,143464] [-57590,0,0,0,0,-46644,-46644])))) (.split 1 1617 (.split 4 3003 (.assign 0 3 [274716,274716,311429,227854,227854] [-36713,-36713,0,-83575,-83575]) (.split 8 3993 (.assign 2 5 [126297,172103,190108,190108,190108,143461,143461] [-45806,0,0,0,0,-28642,-28642]) (.split 3 3003 (.split 2 2409 (.assign 0 1 [424381,424381,308064] [0,0,-116317]) (.split 7 3993 (.assign 2 5 [143305,172103,190108,190108,190108,143461,103195] [-17321,0,0,0,0,-28642,-57431]) (.split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.assign 2 5 [132518,178789,190108,190108,190108,132145,132145] [-46271,0,0,0,0,-46644,-46644])))) (.split 2 2409 (.assign 0 1 [424381,424381,308064] [0,0,-116317]) (.assign 2 5 [132518,190108,190108,190108,190108,143464,143464] [-57590,0,0,0,0,-46644,-46644]))))) (.assign 1 4 [124067,189607,190108,190108,190108,190108] [-66041,-501,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrlllrrrr_ok : check table5 aBlrrrrllrrlllrrrr uBlrrrrllrrlllrrrr = true := by decide

def uBlrrrrllrrlllrrr : Tree := .split 1 1419 uBlrrrrllrrlllrrrl uBlrrrrllrrlllrrrr

theorem uBlrrrrllrrlllrrr_ok : check table5 aBlrrrrllrrlllrrr uBlrrrrllrrlllrrr = true := by
  rw [uBlrrrrllrrlllrrr,check,Bool.and_eq_true,aBlrrrrllrrlllrrrl_edge,aBlrrrrllrrlllrrrr_edge]
  exact ⟨uBlrrrrllrrlllrrrl_ok,uBlrrrrllrrlllrrrr_ok⟩

def uBlrrrrllrrlllrr : Tree := .split 7 3795 uBlrrrrllrrlllrrl uBlrrrrllrrlllrrr

theorem uBlrrrrllrrlllrr_ok : check table5 aBlrrrrllrrlllrr uBlrrrrllrrlllrr = true := by
  rw [uBlrrrrllrrlllrr,check,Bool.and_eq_true,aBlrrrrllrrlllrrl_edge,aBlrrrrllrrlllrrr_edge]
  exact ⟨uBlrrrrllrrlllrrl_ok,uBlrrrrllrrlllrrr_ok⟩

def uBlrrrrllrrlllr : Tree := .split 8 3795 uBlrrrrllrrlllrl uBlrrrrllrrlllrr

theorem uBlrrrrllrrlllr_ok : check table5 aBlrrrrllrrlllr uBlrrrrllrrlllr = true := by
  rw [uBlrrrrllrrlllr,check,Bool.and_eq_true,aBlrrrrllrrlllrl_edge,aBlrrrrllrrlllrr_edge]
  exact ⟨uBlrrrrllrrlllrl_ok,uBlrrrrllrrlllrr_ok⟩

def uBlrrrrllrrlll : Tree := .split 2 2211 uBlrrrrllrrllll uBlrrrrllrrlllr

theorem uBlrrrrllrrlll_ok : check table5 aBlrrrrllrrlll uBlrrrrllrrlll = true := by
  rw [uBlrrrrllrrlll,check,Bool.and_eq_true,aBlrrrrllrrllll_edge,aBlrrrrllrrlllr_edge]
  exact ⟨uBlrrrrllrrllll_ok,uBlrrrrllrrlllr_ok⟩

def aBlrrrrllrrllr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrllr_edge : goRight aBlrrrrllrrll 1 1815 = aBlrrrrllrrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrllr : Tree := .assign 1 4 [158102,158102,190108,190108,190108,190108] [-32006,-32006,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrllr_ok : check table5 aBlrrrrllrrllr uBlrrrrllrrllr = true := by decide

def uBlrrrrllrrll : Tree := .split 1 1815 uBlrrrrllrrlll uBlrrrrllrrllr

theorem uBlrrrrllrrll_ok : check table5 aBlrrrrllrrll uBlrrrrllrrll = true := by
  rw [uBlrrrrllrrll,check,Bool.and_eq_true,aBlrrrrllrrlll_edge,aBlrrrrllrrllr_edge]
  exact ⟨uBlrrrrllrrlll_ok,uBlrrrrllrrllr_ok⟩

def aBlrrrrllrrlr : Box := ⟨fun i => (#[1815,1815,1815,2607,2607,2607,2607,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrlr_edge : goRight aBlrrrrllrrl 0 1815 = aBlrrrrllrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrlr : Tree := .assign 0 5 [158102,158102,158102,190108,190108,190108,190108] [-32006,-32006,-32006,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrlr_ok : check table5 aBlrrrrllrrlr uBlrrrrllrrlr = true := by decide

def uBlrrrrllrrl : Tree := .split 0 1815 uBlrrrrllrrll uBlrrrrllrrlr

theorem uBlrrrrllrrl_ok : check table5 aBlrrrrllrrl uBlrrrrllrrl = true := by
  rw [uBlrrrrllrrl,check,Bool.and_eq_true,aBlrrrrllrrll_edge,aBlrrrrllrrlr_edge]
  exact ⟨uBlrrrrllrrll_ok,uBlrrrrllrrlr_ok⟩

def aBlrrrrllrrr : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrr_edge : goRight aBlrrrrllrr 6 3399 = aBlrrrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrl : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrl_edge : goLeft aBlrrrrllrrr 8 3795 = aBlrrrrllrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrl : Tree := .split 1 1815 (.split 2 2211 (.assign 0 1 [371450,371450,325490] [0,0,-45960]) (.assign 2 5 [135190,164649,164649,164649,164649,164649,164649] [-29459,0,0,0,0,0,0])) (.split 4 3201 (.split 0 1815 (.split 1 2211 (.split 5 3201 (.split 3 2904 (.assign 1 3 [234042,234042,250962,210291,210291] [-16920,-16920,0,-40671,-40671]) (.assign 3 4 [177919,177919,177919,173837,173837,173837] [0,0,0,-4082,-4082,-4082])) (.split 2 2211 (.split 0 1419 (.split 4 2904 (.assign 0 3 [175654,298775,298775,238095,238095] [-123121,0,0,-60680,-60680]) (.assign 3 4 [168731,177919,173837,173837,173837,173837] [-9188,0,-4082,-4082,-4082,-4082])) (.split 3 2904 (.assign 0 3 [242064,298775,298775,238095,160674] [-24014,0,0,-60680,-105404]) (.assign 3 4 [177919,177919,173837,173837,173837,173837] [0,0,-4082,-4082,-4082,-4082]))) (.assign 2 5 [135190,164649,164649,169755,169755,169755,169755] [-34565,-5106,-5106,0,0,0,0]))) (.assign 1 6 [135190,135190,164649,164649,164649,164649,164649,164649] [-29459,-29459,0,0,0,0,0,0])) (.assign 0 3 [250618,250618,250618,193371,193371] [0,0,0,-57247,-57247])) (.assign 3 4 [164649,169755,169755,169755,169755,169755] [-5106,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrl_ok : check table5 aBlrrrrllrrrl uBlrrrrllrrrl = true := by decide

def aBlrrrrllrrrr : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrr_edge : goRight aBlrrrrllrrr 8 3795 = aBlrrrrllrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrl : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrl_edge : goLeft aBlrrrrllrrrr 5 3399 = aBlrrrrllrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrll_edge : goLeft aBlrrrrllrrrrl 7 3795 = aBlrrrrllrrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlll_edge : goLeft aBlrrrrllrrrrll 1 1815 = aBlrrrrllrrrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlll : Tree := .split 2 2211 (.assign 0 1 [371450,371450,325490] [0,0,-45960]) (.split 1 1419 (.split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])) (.split 3 3003 (.split 0 1419 (.split 2 2409 (.assign 0 1 [418646,418218,302328] [0,-428,-116318]) (.assign 2 5 [161310,190108,190108,190108,164649,164649,97254] [-11380,0,0,0,-25459,-25459,-75436])) (.split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.split 5 3102 (.assign 0 4 [181417,181417,227854,227854,202513,202513] [-36713,-36713,0,0,-15617,-15617]) (.split 4 3102 (.assign 2 4 [160592,197012,197012,197012,171610,171610] [-36420,0,0,0,-25402,-25402]) (.split 8 3993 (.assign 2 5 [128856,185741,190108,190108,175977,175977,138442] [-40787,-4367,0,0,-14131,-14131,-31201]) (.split 2 2409 (.split 7 3597 (.assign 2 4 [173957,196084,193096,193096,186700,186700] [-22127,0,-2988,-2988,-9384,-9384]) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716]))) (.assign 2 5 [139470,185741,190108,190108,175977,175977,108582] [-22708,-4367,0,0,-14131,-14131,-53596]))))))) (.assign 2 4 [149926,190108,190108,190108,175372,175372] [-40182,0,0,0,-14736,-14736])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlll_ok : check table5 aBlrrrrllrrrrlll uBlrrrrllrrrrlll = true := by decide

def aBlrrrrllrrrrllr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,2607,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllr_edge : goRight aBlrrrrllrrrrll 1 1815 = aBlrrrrllrrrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,2607,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3003,3003,3003,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrl_edge : goLeft aBlrrrrllrrrrllr 5 3003 = aBlrrrrllrrrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrl : Tree := .assign 1 3 [231791,231791,223956,223956,223956] [0,0,-7835,-7835,-7835]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrl_ok : check table5 aBlrrrrllrrrrllrl uBlrrrrllrrrrllrl = true := by decide

def aBlrrrrllrrrrllrr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrr_edge : goRight aBlrrrrllrrrrllr 5 3003 = aBlrrrrllrrrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrl_edge : goLeft aBlrrrrllrrrrllrr 0 1815 = aBlrrrrllrrrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrrll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrll_edge : goLeft aBlrrrrllrrrrllrrl 1 2211 = aBlrrrrllrrrrllrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrrlll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrlll_edge : goLeft aBlrrrrllrrrrllrrll 0 1419 = aBlrrrrllrrrrllrrlll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrrllll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3597,3597,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrllll_edge : goLeft aBlrrrrllrrrrllrrlll 7 3597 = aBlrrrrllrrrrllrrllll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrllll : Tree := .assign 1 5 [120677,120677,190108,190108,190108,145726,145726] [-32006,-32006,0,0,0,-6957,-6957]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrllll_ok : check table5 aBlrrrrllrrrrllrrllll uBlrrrrllrrrrllrrllll = true := by decide

def aBlrrrrllrrrrllrrlllr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrlllr_edge : goRight aBlrrrrllrrrrllrrlll 7 3597 = aBlrrrrllrrrrllrrlllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrrlllrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3003,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrlllrl_edge : goLeft aBlrrrrllrrrrllrrlllr 4 3003 = aBlrrrrllrrrrllrrlllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrlllrl : Tree := .split 0 1221 (.split 2 2211 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 3 2805 (.assign 1 3 [213458,244963,239899,227854,162000] [-3898,0,-5064,-17109,-55356]) (.assign 2 4 [162098,198518,198518,198518,171610,171610] [-36420,0,0,0,-26908,-26908]))) (.assign 0 3 [196168,267735,267735,223956,223956] [-71567,0,0,-43779,-43779])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrlllrl_ok : check table5 aBlrrrrllrrrrllrrlllrl uBlrrrrllrrrrllrrlllrl = true := by decide

def aBlrrrrllrrrrllrrlllrr : Box := ⟨fun i => (#[1000,1815,1815,2607,3003,3003,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrlllrr_edge : goRight aBlrrrrllrrrrllrrlllr 4 3003 = aBlrrrrllrrrrllrrlllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrrlllrrl : Box := ⟨fun i => (#[1000,1815,1815,2607,3003,3003,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrlllrrl_edge : goLeft aBlrrrrllrrrrllrrlllrr 2 2211 = aBlrrrrllrrrrllrrlllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrlllrrl : Tree := .split 3 3003 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.assign 1 5 [147325,147325,206928,198518,198518,125804,125804] [-20758,-20758,0,-8410,-8410,-42279,-42279])) (.split 8 3993 (.assign 3 4 [180989,180989,180989,175372,175372,161466] [0,0,0,-5617,-5617,-19523]) (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 6 3597 (.assign 1 5 [152104,152104,190108,190108,190108,158056,117394] [-12348,-12348,0,0,0,-6396,-47058]) (.split 3 3201 (.assign 1 5 [129750,129750,200076,195092,195092,122378,122378] [-17332,-17332,0,-4984,-4984,-24704,-24704]) (.assign 3 9 [118063,118063,118063,157038,157038,173832,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-16794,0,-50670,-50670,-50670,-50670,-50670]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrlllrrl_ok : check table5 aBlrrrrllrrrrllrrlllrrl uBlrrrrllrrrrllrrlllrrl = true := by decide

def aBlrrrrllrrrrllrrlllrrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3003,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrlllrrr_edge : goRight aBlrrrrllrrrrllrrlllrr 2 2211 = aBlrrrrllrrrrllrrlllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrlllrrr : Tree := .split 3 3003 (.split 8 3993 (.assign 2 5 [133579,179385,190108,190108,175372,175372,137837] [-40182,-10723,0,0,-14736,-14736,-35924]) (.split 0 1221 (.split 1 2013 (.split 6 3597 (.assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]) (.split 2 2409 (.split 5 3201 (.assign 2 4 [162084,191543,202266,202266,164649,164649] [-29459,0,0,0,-26894,-26894]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [150587,179385,190108,190108,175372,175372,107977] [-22103,-10723,0,0,-14736,-14736,-64713]))) (.assign 1 5 [147325,177469,206928,198518,198518,144101,144101] [-39055,-8911,0,-8410,-8410,-42279,-42279])) (.split 1 2013 (.split 6 3597 (.assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]) (.split 2 2409 (.split 5 3201 (.assign 2 4 [162084,191543,202266,202266,164649,164649] [-29459,0,0,0,-26894,-26894]) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 5 [122755,177469,206928,198518,198518,144101,144101] [-63625,-8911,0,-8410,-8410,-42279,-42279]))) (.assign 2 5 [150587,179385,190108,190108,175372,175372,107977] [-22103,-10723,0,0,-14736,-14736,-64713]))) (.assign 1 5 [147325,177469,206928,198518,198518,144101,144101] [-39055,-8911,0,-8410,-8410,-42279,-42279])))) (.assign 2 4 [149926,190108,190108,190108,175372,175372] [-40182,0,0,0,-14736,-14736])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrlllrrr_ok : check table5 aBlrrrrllrrrrllrrlllrrr uBlrrrrllrrrrllrrlllrrr = true := by decide

def uBlrrrrllrrrrllrrlllrr : Tree := .split 2 2211 uBlrrrrllrrrrllrrlllrrl uBlrrrrllrrrrllrrlllrrr

theorem uBlrrrrllrrrrllrrlllrr_ok : check table5 aBlrrrrllrrrrllrrlllrr uBlrrrrllrrrrllrrlllrr = true := by
  rw [uBlrrrrllrrrrllrrlllrr,check,Bool.and_eq_true,aBlrrrrllrrrrllrrlllrrl_edge,aBlrrrrllrrrrllrrlllrrr_edge]
  exact ⟨uBlrrrrllrrrrllrrlllrrl_ok,uBlrrrrllrrrrllrrlllrrr_ok⟩

def uBlrrrrllrrrrllrrlllr : Tree := .split 4 3003 uBlrrrrllrrrrllrrlllrl uBlrrrrllrrrrllrrlllrr

theorem uBlrrrrllrrrrllrrlllr_ok : check table5 aBlrrrrllrrrrllrrlllr uBlrrrrllrrrrllrrlllr = true := by
  rw [uBlrrrrllrrrrllrrlllr,check,Bool.and_eq_true,aBlrrrrllrrrrllrrlllrl_edge,aBlrrrrllrrrrllrrlllrr_edge]
  exact ⟨uBlrrrrllrrrrllrrlllrl_ok,uBlrrrrllrrrrllrrlllrr_ok⟩

def uBlrrrrllrrrrllrrlll : Tree := .split 7 3597 uBlrrrrllrrrrllrrllll uBlrrrrllrrrrllrrlllr

theorem uBlrrrrllrrrrllrrlll_ok : check table5 aBlrrrrllrrrrllrrlll uBlrrrrllrrrrllrrlll = true := by
  rw [uBlrrrrllrrrrllrrlll,check,Bool.and_eq_true,aBlrrrrllrrrrllrrllll_edge,aBlrrrrllrrrrllrrlllr_edge]
  exact ⟨uBlrrrrllrrrrllrrllll_ok,uBlrrrrllrrrrllrrlllr_ok⟩

def aBlrrrrllrrrrllrrllr : Box := ⟨fun i => (#[1419,1815,1815,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrllr_edge : goRight aBlrrrrllrrrrllrrll 0 1419 = aBlrrrrllrrrrllrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrrllrl : Box := ⟨fun i => (#[1419,1815,1815,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3003,3003,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrllrl_edge : goLeft aBlrrrrllrrrrllrrllr 4 3003 = aBlrrrrllrrrrllrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrllrl : Tree := .assign 0 3 [234920,267735,267735,223956,223956] [-32815,0,0,-43779,-43779]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrllrl_ok : check table5 aBlrrrrllrrrrllrrllrl uBlrrrrllrrrrllrrllrl = true := by decide

def aBlrrrrllrrrrllrrllrr : Box := ⟨fun i => (#[1419,1815,1815,2607,3003,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrllrr_edge : goRight aBlrrrrllrrrrllrrllr 4 3003 = aBlrrrrllrrrrllrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrllrrllrrl : Box := ⟨fun i => (#[1419,1815,1815,2607,3003,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3003,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrllrrl_edge : goLeft aBlrrrrllrrrrllrrllrr 3 3003 = aBlrrrrllrrrrllrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrllrrl : Tree := .split 3 2805 (.assign 0 2 [263209,267735,267735,235373] [0,0,0,-27836]) (.split 2 2211 (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.assign 1 5 [140364,140364,206928,198518,198518,125804,125804] [-20758,-20758,0,-8410,-8410,-35318,-35318])) (.split 8 3993 (.assign 2 5 [129461,186346,190108,190108,175372,175372,137837] [-40182,-3762,0,0,-14736,-14736,-31806]) (.split 7 3597 (.assign 1 5 [133948,184801,206928,198518,198518,173484,173484] [-59764,-8911,0,-8410,-8410,-20228,-20228]) (.split 0 1617 (.split 6 3597 (.assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]) (.split 1 2013 (.split 5 3201 (.assign 0 4 [156510,213221,227854,227854,197269,197269] [-60609,-3898,0,0,-19850,-19850]) (.split 2 2409 (.split 4 3201 (.assign 2 4 [154910,191330,195092,195092,171610,171610] [-36420,0,0,0,-19720,-19720]) (.split 3 2904 (.assign 0 2 [269657,293671,293671,214081] [0,0,0,-55576]) (.split 8 4092 (.assign 2 5 [110090,187968,190108,190108,175977,175977,112857] [-40787,-2140,0,0,-14131,-14131,-38020]) (.split 4 3300 (.assign 2 4 [151996,190643,192783,192783,173837,173837] [-38647,0,0,0,-16806,-16806]) (.assign 4 8 [81005,81005,106368,106368,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-19213,0,0,0,0,0,0]))))) (.assign 2 5 [140075,186346,190108,190713,175977,175977,108582] [-22708,-4367,-605,0,-14736,-14736,-54201]))) (.assign 1 5 [140364,170508,206928,198518,198518,144101,144101] [-39055,-8911,0,-8410,-8410,-35318,-35318]))) (.assign 0 4 [162314,196349,227854,227854,162000,162000] [-37933,-3898,0,0,-38247,-38247])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrllrrl_ok : check table5 aBlrrrrllrrrrllrrllrrl uBlrrrrllrrrrllrrllrrl = true := by decide

def aBlrrrrllrrrrllrrllrrr : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrllrrr_edge : goRight aBlrrrrllrrrrllrrllrr 3 3003 = aBlrrrrllrrrrllrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrllrrr : Tree := .split 5 3201 (.assign 0 4 [136660,193371,193371,193371,193371,193371] [-56711,0,0,0,0,0]) (.split 2 2211 (.split 8 3993 (.assign 3 4 [181594,181594,182199,175977,175977,162071] [-605,-605,0,-6222,-6222,-20128]) (.split 7 3597 (.assign 1 5 [120116,120116,190108,190108,190108,145726,145726] [-32006,-32006,0,0,0,-6396,-6396]) (.split 2 2013 (.assign 0 1 [366175,348562,348562] [0,-17613,-17613]) (.split 6 3597 (.assign 3 4 [185481,185481,185481,183712,175372,143464] [0,0,0,-1769,-10109,-42017]) (.split 3 3201 (.split 4 3201 (.split 4 3102 (.assign 0 3 [255467,298775,307582,217915,217915] [-52115,-8807,0,-89667,-89667]) (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [162362,196397,208318,205292,205292,156403] [-32336,-11921,0,-3026,-3026,-38295])) (.assign 1 5 [131940,131940,202266,202266,195092,122378,122378] [-17332,-17332,0,0,-7174,-26894,-26894]))) (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 0 1716 (.assign 0 1 [375886,357157,331423] [0,-18729,-44463]) (.assign 0 4 [171158,185634,205292,205292,170023,170023] [-26397,-11921,0,0,-27532,-27532]))) (.assign 1 5 [129750,129750,200076,195092,195092,122378,122378] [-17332,-17332,0,-4984,-4984,-24704,-24704]))) (.assign 3 9 [118063,118063,118063,157038,157038,173832,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-16794,0,-50670,-50670,-50670,-50670,-50670])))))) (.assign 2 4 [149926,190108,190108,190108,175372,175372] [-40182,0,0,0,-14736,-14736]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrllrrr_ok : check table5 aBlrrrrllrrrrllrrllrrr uBlrrrrllrrrrllrrllrrr = true := by decide

def uBlrrrrllrrrrllrrllrr : Tree := .split 3 3003 uBlrrrrllrrrrllrrllrrl uBlrrrrllrrrrllrrllrrr

theorem uBlrrrrllrrrrllrrllrr_ok : check table5 aBlrrrrllrrrrllrrllrr uBlrrrrllrrrrllrrllrr = true := by
  rw [uBlrrrrllrrrrllrrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrllrrllrrl_edge,aBlrrrrllrrrrllrrllrrr_edge]
  exact ⟨uBlrrrrllrrrrllrrllrrl_ok,uBlrrrrllrrrrllrrllrrr_ok⟩

def uBlrrrrllrrrrllrrllr : Tree := .split 4 3003 uBlrrrrllrrrrllrrllrl uBlrrrrllrrrrllrrllrr

theorem uBlrrrrllrrrrllrrllr_ok : check table5 aBlrrrrllrrrrllrrllr uBlrrrrllrrrrllrrllr = true := by
  rw [uBlrrrrllrrrrllrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrllrrllrl_edge,aBlrrrrllrrrrllrrllrr_edge]
  exact ⟨uBlrrrrllrrrrllrrllrl_ok,uBlrrrrllrrrrllrrllrr_ok⟩

def uBlrrrrllrrrrllrrll : Tree := .split 0 1419 uBlrrrrllrrrrllrrlll uBlrrrrllrrrrllrrllr

theorem uBlrrrrllrrrrllrrll_ok : check table5 aBlrrrrllrrrrllrrll uBlrrrrllrrrrllrrll = true := by
  rw [uBlrrrrllrrrrllrrll,check,Bool.and_eq_true,aBlrrrrllrrrrllrrlll_edge,aBlrrrrllrrrrllrrllr_edge]
  exact ⟨uBlrrrrllrrrrllrrlll_ok,uBlrrrrllrrrrllrrllr_ok⟩

def aBlrrrrllrrrrllrrlr : Box := ⟨fun i => (#[1000,2211,2211,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrlr_edge : goRight aBlrrrrllrrrrllrrl 1 2211 = aBlrrrrllrrrrllrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrlr : Tree := .assign 1 5 [160649,160649,190108,190108,190108,135691,135691] [-501,-501,0,0,0,-25459,-25459]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrlr_ok : check table5 aBlrrrrllrrrrllrrlr uBlrrrrllrrrrllrrlr = true := by decide

def uBlrrrrllrrrrllrrl : Tree := .split 1 2211 uBlrrrrllrrrrllrrll uBlrrrrllrrrrllrrlr

theorem uBlrrrrllrrrrllrrl_ok : check table5 aBlrrrrllrrrrllrrl uBlrrrrllrrrrllrrl = true := by
  rw [uBlrrrrllrrrrllrrl,check,Bool.and_eq_true,aBlrrrrllrrrrllrrll_edge,aBlrrrrllrrrrllrrlr_edge]
  exact ⟨uBlrrrrllrrrrllrrll_ok,uBlrrrrllrrrrllrrlr_ok⟩

def aBlrrrrllrrrrllrrr : Box := ⟨fun i => (#[1815,1815,1815,2607,2607,3003,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrllrrr_edge : goRight aBlrrrrllrrrrllrr 0 1815 = aBlrrrrllrrrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrllrrr : Tree := .split 3 3003 (.assign 0 4 [223956,223956,223956,223956,158102,158102] [0,0,0,0,-65854,-65854]) (.split 2 2211 (.split 3 3201 (.assign 0 4 [193371,193371,193371,193371,158102,158102] [0,0,0,0,-35269,-35269]) (.assign 3 4 [182199,182199,182199,175977,175977,150723] [0,0,0,-6222,-6222,-31476])) (.assign 0 4 [158102,158102,189607,189607,189607,189607] [-31505,-31505,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrllrrr_ok : check table5 aBlrrrrllrrrrllrrr uBlrrrrllrrrrllrrr = true := by decide

def uBlrrrrllrrrrllrr : Tree := .split 0 1815 uBlrrrrllrrrrllrrl uBlrrrrllrrrrllrrr

theorem uBlrrrrllrrrrllrr_ok : check table5 aBlrrrrllrrrrllrr uBlrrrrllrrrrllrr = true := by
  rw [uBlrrrrllrrrrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrllrrl_edge,aBlrrrrllrrrrllrrr_edge]
  exact ⟨uBlrrrrllrrrrllrrl_ok,uBlrrrrllrrrrllrrr_ok⟩

def uBlrrrrllrrrrllr : Tree := .split 5 3003 uBlrrrrllrrrrllrl uBlrrrrllrrrrllrr

theorem uBlrrrrllrrrrllr_ok : check table5 aBlrrrrllrrrrllr uBlrrrrllrrrrllr = true := by
  rw [uBlrrrrllrrrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrllrl_edge,aBlrrrrllrrrrllrr_edge]
  exact ⟨uBlrrrrllrrrrllrl_ok,uBlrrrrllrrrrllrr_ok⟩

def uBlrrrrllrrrrll : Tree := .split 1 1815 uBlrrrrllrrrrlll uBlrrrrllrrrrllr

theorem uBlrrrrllrrrrll_ok : check table5 aBlrrrrllrrrrll uBlrrrrllrrrrll = true := by
  rw [uBlrrrrllrrrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlll_edge,aBlrrrrllrrrrllr_edge]
  exact ⟨uBlrrrrllrrrrlll_ok,uBlrrrrllrrrrllr_ok⟩

def aBlrrrrllrrrrlr : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlr_edge : goRight aBlrrrrllrrrrl 7 3795 = aBlrrrrllrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrl : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrl_edge : goLeft aBlrrrrllrrrrlr 1 1815 = aBlrrrrllrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2211,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrll_edge : goLeft aBlrrrrllrrrrlrl 2 2211 = aBlrrrrllrrrrlrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrll : Tree := .assign 0 1 [371450,371450,325490] [0,0,-45960]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrll_ok : check table5 aBlrrrrllrrrrlrll uBlrrrrllrrrrlrll = true := by decide

def aBlrrrrllrrrrlrlr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlr_edge : goRight aBlrrrrllrrrrlrl 2 2211 = aBlrrrrllrrrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrl_edge : goLeft aBlrrrrllrrrrlrlr 6 3795 = aBlrrrrllrrrrlrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrll : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrll_edge : goLeft aBlrrrrllrrrrlrlrl 8 3993 = aBlrrrrllrrrrlrlrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrll : Tree := .assign 2 5 [144302,190108,190108,190108,164649,143461,143461] [-45806,0,0,0,-25459,-46647,-46647]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrll_ok : check table5 aBlrrrrllrrrrlrlrll uBlrrrrllrrrrlrlrll = true := by decide

def aBlrrrrllrrrrlrlrlr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlr_edge : goRight aBlrrrrllrrrrlrlrl 8 3993 = aBlrrrrllrrrrlrlrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrl_edge : goLeft aBlrrrrllrrrrlrlrlr 1 1419 = aBlrrrrllrrrrlrlrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrl : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrl_ok : check table5 aBlrrrrllrrrrlrlrlrl uBlrrrrllrrrrlrlrlrl = true := by decide

def aBlrrrrllrrrrlrlrlrr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,2607,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrr_edge : goRight aBlrrrrllrrrrlrlrlr 1 1419 = aBlrrrrllrrrrlrlrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrl : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,2607,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3003,3003,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrl_edge : goLeft aBlrrrrllrrrrlrlrlrr 5 3003 = aBlrrrrllrrrrlrlrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrl : Tree := .assign 1 3 [202874,239587,227854,227854,227854] [-36713,0,-11733,-11733,-11733]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrl uBlrrrrllrrrrlrlrlrrl = true := by decide

def aBlrrrrllrrrrlrlrlrrr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrr_edge : goRight aBlrrrrllrrrrlrlrlrr 5 3003 = aBlrrrrllrrrrlrlrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrl : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrr 0 1419 = aBlrrrrllrrrrlrlrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrll : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrll_edge : goLeft aBlrrrrllrrrrlrlrlrrrl 2 2409 = aBlrrrrllrrrrlrlrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrll : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrll_ok : check table5 aBlrrrrllrrrrlrlrlrrrll uBlrrrrllrrrrlrlrlrrrll = true := by decide
#print axioms A023393M5.uBlrrrrllrrrrlrlrlrrrll_ok

def aBlrrrrllrrrrlrlrlrrrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlr_edge : goRight aBlrrrrllrrrrlrlrlrrrl 2 2409 = aBlrrrrllrrrrlrlrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrlr 4 3003 = aBlrrrrllrrrrlrlrlrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrll : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,2805,2805,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrll_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrl 4 2805 = aBlrrrrllrrrrlrlrlrrrlrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrll : Tree := .assign 0 3 [204913,274716,279242,239899,239899] [-74329,-4526,0,-39343,-39343]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrll_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrll uBlrrrrllrrrrlrlrlrrrlrll = true := by decide

def aBlrrrrllrrrrlrlrlrrrlrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,2805,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrlr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrl 4 2805 = aBlrrrrllrrrrlrlrlrrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrlr : Tree := .split 7 3993 (.assign 2 5 [158641,187439,198518,202280,175372,154184,113918] [-28044,-10723,-3762,0,-26908,-43978,-72767]) (.split 8 4092 (.assign 2 5 [163525,184927,198518,202280,175372,142217,142217] [-32125,-10723,-3762,0,-26908,-53433,-53433]) (.split 0 1221 (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 6 3597 (.assign 2 5 [171658,184033,201506,198518,186700,118221,118221] [-15924,-3549,0,-2988,-14806,-69361,-69361]) (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.assign 1 3 [198078,239587,227854,227854,188626] [-15670,0,-11733,-11733,-25122]) (.split 5 3300 (.split 3 2805 (.split 3 2706 (.split 7 4092 (.assign 2 5 [177465,189840,203431,208371,176550,143395,123622] [-21325,-11901,-4940,0,-31821,-58346,-75168]) (.split 0 1122 (.split 6 3696 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [206103,247744,245426,227854,174076] [-8901,0,-2318,-19890,-40928])) (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [206103,247744,245426,227854,174076] [-8901,0,-2318,-19890,-40928]))) (.assign 0 3 [201011,294665,277435,262656,153292] [-34762,0,-17230,-32009,-82481]))) (.assign 2 5 [173583,195666,203431,208371,176550,132340,132340] [-30043,-7960,-4940,0,-31821,-71286,-71286])) (.assign 2 5 [173583,203431,203431,208371,176550,137085,137085] [-34788,-4940,-4940,0,-31821,-71286,-71286])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])))))) (.split 1 1617 (.split 6 3597 (.split 3 2805 (.assign 0 3 [235964,274716,279242,239899,178262] [-25873,-4526,0,-39343,-83575]) (.assign 2 5 [155235,201506,201506,198518,186700,132145,132145] [-46271,0,0,-2988,-14806,-69361,-69361])) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 3 [258516,274716,311429,227854,227854] [-52913,-36713,0,-83575,-83575]))) (.assign 0 3 [217640,277435,293105,227854,227854] [-75465,-15670,0,-65251,-65251]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrlr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrlr uBlrrrrllrrrrlrlrlrrrlrlr = true := by decide

def uBlrrrrllrrrrlrlrlrrrlrl : Tree := .split 4 2805 uBlrrrrllrrrrlrlrlrrrlrll uBlrrrrllrrrrlrlrlrrrlrlr

theorem uBlrrrrllrrrrlrlrlrrrlrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrl uBlrrrrllrrrrlrlrlrrrlrl = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrll_edge,aBlrrrrllrrrrlrlrlrrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrll_ok,uBlrrrrllrrrrlrlrlrrrlrlr_ok⟩

def aBlrrrrllrrrrlrlrlrrrlrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrr_edge : goRight aBlrrrrllrrrrlrlrlrrrlr 4 3003 = aBlrrrrllrrrrlrlrlrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrr 3 3003 = aBlrrrrllrrrrlrlrlrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrll : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrll_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrrl 7 3993 = aBlrrrrllrrrrlrlrlrrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrll : Tree := .split 4 3201 (.assign 2 5 [148289,177087,195092,195092,175372,154184,113918] [-28044,-10723,0,0,-19720,-33626,-62415]) (.assign 2 5 [139407,168205,190108,190108,175977,154789,114523] [-28649,-11328,0,0,-14131,-24744,-53533])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrll_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrll uBlrrrrllrrrrlrlrlrrrlrrll = true := by decide

def aBlrrrrllrrrrlrlrlrrrlrrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrrl 7 3993 = aBlrrrrllrrrrlrlrlrrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3795,4092,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrrlr 8 4092 = aBlrrrrllrrrrlrlrlrrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrlrl : Tree := .assign 2 5 [146384,167786,190108,190108,175372,142217,142217] [-32125,-10723,0,0,-14736,-36292,-36292]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrlrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrl uBlrrrrllrrrrlrlrlrrrlrrlrl = true := by decide

def aBlrrrrllrrrrlrlrlrrrlrrlrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrrlr 8 4092 = aBlrrrrllrrrrlrlrlrrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrlrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrrlrr 0 1221 = aBlrrrrllrrrrlrlrlrrrlrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrlrrll : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2508,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrll_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrrlrrl 2 2508 = aBlrrrrllrrrrlrlrlrrrlrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrlrrll : Tree := .assign 0 1 [443208,460730,289802] [-17522,0,-170928]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrlrrll_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrll uBlrrrrllrrrrlrlrlrrrlrrlrrll = true := by decide

def aBlrrrrllrrrrlrlrlrrrlrrlrrlr : Box := ⟨fun i => (#[1000,1419,2508,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrlr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrrlrrl 2 2508 = aBlrrrrllrrrrlrlrlrrrlrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrlrrlrl : Box := ⟨fun i => (#[1000,1419,2508,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2607,3003,3399,3399,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrlrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrrlrrlr 6 3597 = aBlrrrrllrrrrlrlrlrrrlrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrlrrlrl : Tree := .split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.assign 2 5 [161099,173474,202266,202266,186558,118079,118079] [-15782,-3407,0,0,-15708,-58802,-58802]) (.split 3 2805 (.split 4 3201 (.split 7 4092 (.assign 2 5 [163241,175616,197938,195092,186558,134901,115128] [-12831,-3407,0,-2846,-11380,-44122,-60944]) (.split 0 1122 (.split 2 2541 (.assign 0 1 [456499,480313,285712] [-23814,0,-194601]) (.assign 2 5 [161257,169146,197938,195092,186558,118079,118079] [-11296,-3407,0,-2846,-11380,-54474,-54474])) (.split 3 2706 (.assign 0 2 [259903,281143,277435,249134] [-21240,0,-3708,-32009]) (.assign 2 5 [156771,178854,197938,195092,186558,125648,125648] [-23351,-1268,0,-2846,-11380,-54474,-54474])))) (.split 4 3300 (.split 7 4092 (.assign 2 5 [154394,166769,194407,192783,185336,133679,113906] [-11609,-2185,0,-1624,-9071,-35275,-52097]) (.split 3 2706 (.split 0 1122 (.split 2 2541 (.assign 0 1 [456499,480313,285712] [-23814,0,-194601]) (.assign 2 5 [150467,158356,194407,192783,185336,116857,116857] [-10074,-2185,0,-1624,-9071,-43684,-43684])) (.assign 0 2 [259903,281143,277435,249134] [-21240,0,-3708,-32009])) (.assign 2 5 [145981,168064,194407,192783,185336,124426,124426] [-22129,-46,0,-1624,-9071,-43684,-43684]))) (.assign 4 8 [81005,81005,91390,123162,125581,125581,125581,125581,125581,125581] [-44576,-44576,-34191,-2419,0,0,0,0,0,0]))) (.assign 2 5 [148941,178789,190108,190108,183712,132145,132145] [-29848,0,0,0,-6396,-46644,-46644])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrlrrlrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrlrl uBlrrrrllrrrrlrlrlrrrlrrlrrlrl = true := by decide

def aBlrrrrllrrrrlrlrlrrrlrrlrrlrr : Box := ⟨fun i => (#[1000,1419,2508,2607,3003,3003,3597,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrlrr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrrlrrlr 6 3597 = aBlrrrrllrrrrlrlrlrrrlrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrlrrlrrl : Box := ⟨fun i => (#[1000,1419,2508,2607,3003,3003,3597,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1617,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrrlrrlrr 1 1617 = aBlrrrrllrrrrlrlrlrrrlrrlrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrlrrlrrl : Tree := .assign 0 1 [491244,525570,274716] [-34326,0,-250854]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrlrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrlrrl uBlrrrrllrrrrlrlrlrrrlrrlrrlrrl = true := by decide

def aBlrrrrllrrrrlrlrlrrrlrrlrrlrrr : Box := ⟨fun i => (#[1000,1617,2508,2607,3003,3003,3597,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrlrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrrlrrlrr 1 1617 = aBlrrrrllrrrrlrlrlrrrlrrlrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrlrrlrrr : Tree := .split 5 3201 (.split 3 2805 (.assign 1 3 [200701,242210,239899,214465,214465] [-41509,0,-2311,-27745,-27745]) (.assign 2 5 [161099,190947,202266,202266,175372,135907,135907] [-33610,-3762,0,0,-26894,-58802,-58802])) (.split 5 3300 (.split 3 2805 (.split 7 4092 (.assign 2 5 [161298,173673,195995,197173,176550,143395,123622] [-21325,-11901,-1178,0,-20623,-42179,-59001]) (.split 4 3135 (.split 5 3234 (.assign 1 3 [196728,243131,239899,219082,198014] [-32319,0,-3232,-24049,-31033]) (.split 0 1122 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [201490,243131,239899,219082,187728] [-22553,0,-3232,-24049,-36315])) (.split 1 1716 (.assign 0 1 [466694,488678,278179] [-21984,0,-210499]) (.assign 1 3 [201490,243131,239899,219082,187728] [-22553,0,-3232,-24049,-36315])))) (.split 3 2706 (.split 0 1122 (.split 2 2541 (.assign 0 1 [456499,480313,285712] [-23814,0,-194601]) (.split 6 3696 (.assign 2 5 [154104,161993,195995,195995,181110,121597,121597] [-14814,-6925,0,0,-14885,-47321,-47321]) (.split 3 2640 (.assign 0 2 [257686,294731,277435,266221] [-37045,0,-17296,-28510]) (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.split 4 3201 (.assign 2 5 [156961,168338,198852,198924,176550,128635,128635] [-21852,-10475,-72,0,-22374,-50178,-50178]) (.split 8 4158 (.assign 2 5 [157149,167175,195995,195995,176550,136399,136399] [-20501,-10475,0,0,-19445,-41251,-41251]) (.split 7 4158 (.assign 2 5 [155798,167175,195995,195995,176550,136399,127284] [-20501,-10475,0,0,-19445,-41251,-49015]) (.assign 4 8 [67393,67393,111879,126893,126893,126893,126893,126893,126893,126893] [-59500,-59500,-15014,0,0,0,0,0,0,0])))))))) (.assign 0 2 [259903,281143,277435,249134] [-21240,0,-3708,-32009])) (.assign 2 5 [149618,171701,195995,196067,176550,132340,132340] [-30043,-7960,-72,0,-19517,-47321,-47321])))) (.assign 2 5 [154828,184676,195995,197173,176550,137085,137085] [-34788,-4940,-1178,0,-20623,-52531,-52531])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrlrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrlrrr uBlrrrrllrrrrlrlrlrrrlrrlrrlrrr = true := by decide

def uBlrrrrllrrrrlrlrlrrrlrrlrrlrr : Tree := .split 1 1617 uBlrrrrllrrrrlrlrlrrrlrrlrrlrrl uBlrrrrllrrrrlrlrlrrrlrrlrrlrrr

theorem uBlrrrrllrrrrlrlrlrrrlrrlrrlrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrlrr uBlrrrrllrrrrlrlrlrrrlrrlrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrrlrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrlrrlrrl_edge,aBlrrrrllrrrrlrlrlrrrlrrlrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrlrrlrrl_ok,uBlrrrrllrrrrlrlrlrrrlrrlrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrlrrlrrlr : Tree := .split 6 3597 uBlrrrrllrrrrlrlrlrrrlrrlrrlrl uBlrrrrllrrrrlrlrlrrrlrrlrrlrr

theorem uBlrrrrllrrrrlrlrlrrrlrrlrrlr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrlr uBlrrrrllrrrrlrlrlrrrlrrlrrlr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrlrrlrl_edge,aBlrrrrllrrrrlrlrlrrrlrrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrlrrlrl_ok,uBlrrrrllrrrrlrlrlrrrlrrlrrlrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrlrrlrrl : Tree := .split 2 2508 uBlrrrrllrrrrlrlrlrrrlrrlrrll uBlrrrrllrrrrlrlrlrrrlrrlrrlr

theorem uBlrrrrllrrrrlrlrlrrrlrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrl uBlrrrrllrrrrlrlrlrrrlrrlrrl = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrlrrll_edge,aBlrrrrllrrrrlrlrlrrrlrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrlrrll_ok,uBlrrrrllrrrrlrlrlrrrlrrlrrlr_ok⟩

def aBlrrrrllrrrrlrlrlrrrlrrlrrr : Box := ⟨fun i => (#[1221,1419,2409,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrrlrr 0 1221 = aBlrrrrllrrrrlrlrlrrrlrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrlrrrl : Box := ⟨fun i => (#[1221,1419,2409,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2508,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrrlrrr 2 2508 = aBlrrrrllrrrrlrlrlrrrlrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrlrrlrrrll : Box := ⟨fun i => (#[1221,1419,2409,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2508,3003,3399,3399,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrrll_edge : goLeft aBlrrrrllrrrrlrlrlrrrlrrlrrrl 6 3597 = aBlrrrrllrrrrlrlrlrrrlrrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrlrrrll : Tree := .split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.assign 0 4 [127423,194659,229707,229707,190479,190479] [-84759,-17523,0,0,-21703,-21703])) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 4 3201 (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.assign 2 5 [140348,186619,197938,195092,186558,132145,132145] [-46271,0,0,-2846,-11380,-54474,-54474])) (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.split 7 4092 (.assign 2 5 [129790,176061,190108,190108,183712,145085,120867] [-34993,0,0,0,-6396,-30976,-43916]) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrlrrrll_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrrll uBlrrrrllrrrrlrlrlrrrlrrlrrrll = true := by decide

def aBlrrrrllrrrrlrlrlrrrlrrlrrrlr : Box := ⟨fun i => (#[1221,1419,2409,2607,3003,3003,3597,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2508,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrrlr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrrlrrrl 6 3597 = aBlrrrrllrrrrlrlrlrrrlrrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrlrrrlr : Tree := .split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.assign 0 4 [127423,194659,229707,229707,190479,190479] [-84759,-17523,0,0,-21703,-21703])) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 4 3201 (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.split 7 4092 (.assign 2 5 [140090,186361,195092,195697,175977,149452,125234] [-39360,-4367,-605,0,-19720,-41276,-54216]) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])))) (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.split 7 4092 (.assign 2 5 [129790,176061,190108,190108,175977,149452,125234] [-39360,-4367,0,0,-14131,-30976,-43916]) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrlrrrlr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrrlr uBlrrrrllrrrrlrlrlrrrlrrlrrrlr = true := by decide

def uBlrrrrllrrrrlrlrlrrrlrrlrrrl : Tree := .split 6 3597 uBlrrrrllrrrrlrlrlrrrlrrlrrrll uBlrrrrllrrrrlrlrlrrrlrrlrrrlr

theorem uBlrrrrllrrrrlrlrlrrrlrrlrrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrrl uBlrrrrllrrrrlrlrlrrrlrrlrrrl = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrrlrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrlrrrll_edge,aBlrrrrllrrrrlrlrlrrrlrrlrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrlrrrll_ok,uBlrrrrllrrrrlrlrlrrrlrrlrrrlr_ok⟩

def aBlrrrrllrrrrlrlrlrrrlrrlrrrr : Box := ⟨fun i => (#[1221,1419,2508,2607,3003,3003,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrlrrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrrlrrr 2 2508 = aBlrrrrllrrrrlrlrlrrrlrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrlrrrr : Tree := .split 6 3597 (.split 3 2805 (.split 5 3201 (.assign 2 5 [161099,173474,202266,202266,186558,118079,118079] [-15782,-3407,0,0,-15708,-58802,-58802]) (.split 3 2706 (.assign 0 2 [269555,279456,274716,250166] [-9901,0,-4740,-29290]) (.assign 2 5 [148941,171024,190108,190108,183712,124380,124380] [-22083,0,0,0,-6396,-46644,-46644]))) (.assign 2 5 [148941,178789,190108,190108,183712,132145,132145] [-29848,0,0,0,-6396,-46644,-46644])) (.split 3 2805 (.split 5 3201 (.split 3 2706 (.assign 0 2 [269555,279456,274716,250166] [-9901,0,-4740,-29290]) (.assign 2 5 [161099,183182,202266,202266,175372,131162,131162] [-28865,-6782,0,0,-26894,-58802,-58802])) (.split 3 2706 (.assign 0 2 [269555,279456,274716,250166] [-9901,0,-4740,-29290]) (.split 4 3201 (.split 4 3102 (.assign 2 5 [155845,177928,197012,197617,175977,131767,131767] [-29470,-7387,-605,0,-21640,-53548,-53548]) (.assign 2 5 [150189,172272,195410,195092,176295,132085,132085] [-29788,-7705,0,-318,-19115,-47892,-47892])) (.split 5 3300 (.assign 2 5 [147569,169652,195995,195995,176550,132340,132340] [-30043,-7960,0,0,-19445,-45272,-45272]) (.assign 4 8 [67393,81005,106368,123162,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-2419,0,0,0,0,0,0]))))) (.assign 2 5 [148941,178789,190108,190108,175372,135907,135907] [-33610,-3762,0,0,-14736,-46644,-46644]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrlrrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrrr uBlrrrrllrrrrlrlrlrrrlrrlrrrr = true := by decide

def uBlrrrrllrrrrlrlrlrrrlrrlrrr : Tree := .split 2 2508 uBlrrrrllrrrrlrlrlrrrlrrlrrrl uBlrrrrllrrrrlrlrlrrrlrrlrrrr

theorem uBlrrrrllrrrrlrlrlrrrlrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrrr uBlrrrrllrrrrlrlrlrrrlrrlrrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrlrrrl_edge,aBlrrrrllrrrrlrlrlrrrlrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrlrrrl_ok,uBlrrrrllrrrrlrlrlrrrlrrlrrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrlrrlrr : Tree := .split 0 1221 uBlrrrrllrrrrlrlrlrrrlrrlrrl uBlrrrrllrrrrlrlrlrrrlrrlrrr

theorem uBlrrrrllrrrrlrlrlrrrlrrlrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlrr uBlrrrrllrrrrlrlrlrrrlrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrlrrl_edge,aBlrrrrllrrrrlrlrlrrrlrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrlrrl_ok,uBlrrrrllrrrrlrlrlrrrlrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrlrrlr : Tree := .split 8 4092 uBlrrrrllrrrrlrlrlrrrlrrlrl uBlrrrrllrrrrlrlrlrrrlrrlrr

theorem uBlrrrrllrrrrlrlrlrrrlrrlr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrlr uBlrrrrllrrrrlrlrlrrrlrrlr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrlrl_edge,aBlrrrrllrrrrlrlrlrrrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrlrl_ok,uBlrrrrllrrrrlrlrlrrrlrrlrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrlrrl : Tree := .split 7 3993 uBlrrrrllrrrrlrlrlrrrlrrll uBlrrrrllrrrrlrlrlrrrlrrlr

theorem uBlrrrrllrrrrlrlrlrrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrl uBlrrrrllrrrrlrlrlrrrlrrl = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrll_edge,aBlrrrrllrrrrlrlrlrrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrll_ok,uBlrrrrllrrrrlrlrlrrrlrrlr_ok⟩

def aBlrrrrllrrrrlrlrlrrrlrrr : Box := ⟨fun i => (#[1000,1419,2409,3003,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrlrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrlrr 3 3003 = aBlrrrrllrrrrlrlrlrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrlrrr : Tree := .split 7 3993 (.assign 2 5 [132518,190108,190108,190108,175372,161466,121200] [-35326,0,0,0,-14736,-28642,-46644]) (.split 4 3201 (.assign 2 5 [137502,195092,195092,195092,175372,143464,143464] [-57590,0,0,0,-19720,-51628,-51628]) (.assign 2 5 [125259,182849,190108,190108,175977,144069,144069] [-58195,-605,0,0,-14131,-39385,-39385]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrrr uBlrrrrllrrrrlrlrlrrrlrrr = true := by decide

def uBlrrrrllrrrrlrlrlrrrlrr : Tree := .split 3 3003 uBlrrrrllrrrrlrlrlrrrlrrl uBlrrrrllrrrrlrlrlrrrlrrr

theorem uBlrrrrllrrrrlrlrlrrrlrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlrr uBlrrrrllrrrrlrlrlrrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrrl_edge,aBlrrrrllrrrrlrlrlrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrrl_ok,uBlrrrrllrrrrlrlrlrrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrlr : Tree := .split 4 3003 uBlrrrrllrrrrlrlrlrrrlrl uBlrrrrllrrrrlrlrlrrrlrr

theorem uBlrrrrllrrrrlrlrlrrrlr_ok : check table5 aBlrrrrllrrrrlrlrlrrrlr uBlrrrrllrrrrlrlrlrrrlr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrlrl_edge,aBlrrrrllrrrrlrlrlrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrlrl_ok,uBlrrrrllrrrrlrlrlrrrlrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrl : Tree := .split 2 2409 uBlrrrrllrrrrlrlrlrrrll uBlrrrrllrrrrlrlrlrrrlr

theorem uBlrrrrllrrrrlrlrlrrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrl uBlrrrrllrrrrlrlrlrrrl = true := by
  rw [uBlrrrrllrrrrlrlrlrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrll_edge,aBlrrrrllrrrrlrlrlrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrll_ok,uBlrrrrllrrrrlrlrlrrrlr_ok⟩

def aBlrrrrllrrrrlrlrlrrrr : Box := ⟨fun i => (#[1419,1419,2211,2607,2607,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrr_edge : goRight aBlrrrrllrrrrlrlrlrrr 0 1419 = aBlrrrrllrrrrlrlrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrrl : Box := ⟨fun i => (#[1419,1419,2211,2607,2607,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3003,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrr 4 3003 = aBlrrrrllrrrrlrlrlrrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrl : Tree := .assign 0 3 [274716,274716,311429,227854,227854] [-36713,-36713,0,-83575,-83575]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrrl uBlrrrrllrrrrlrlrlrrrrl = true := by decide

def aBlrrrrllrrrrlrlrlrrrrr : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrr 4 3003 = aBlrrrrllrrrrlrlrlrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrrrl : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrrr 3 3003 = aBlrrrrllrrrrlrlrlrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrrrll : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,2805,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrll_edge : goLeft aBlrrrrllrrrrlrlrlrrrrrl 3 2805 = aBlrrrrllrrrrlrlrlrrrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrrll : Tree := .assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrrll_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrll uBlrrrrllrrrrlrlrlrrrrrll = true := by decide

def aBlrrrrllrrrrlrlrlrrrrrlr : Box := ⟨fun i => (#[1419,1419,2211,2805,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrlr_edge : goRight aBlrrrrllrrrrlrlrlrrrrrl 3 2805 = aBlrrrrllrrrrlrlrlrrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrrrlrl : Box := ⟨fun i => (#[1419,1419,2211,2805,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrlrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrrrlr 7 3993 = aBlrrrrllrrrrlrlrlrrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrrlrl : Tree := .split 2 2409 (.split 6 3597 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716])) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716]))) (.assign 2 5 [136911,183182,190108,190108,175372,158302,118036] [-32162,-3762,0,0,-14736,-28642,-51037])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrrlrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrlrl uBlrrrrllrrrrlrlrlrrrrrlrl = true := by decide

def aBlrrrrllrrrrlrlrlrrrrrlrr : Box := ⟨fun i => (#[1419,1419,2211,2805,3003,3003,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrlrr_edge : goRight aBlrrrrllrrrrlrlrlrrrrrlr 7 3993 = aBlrrrrllrrrrlrlrlrrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrrrlrrl : Box := ⟨fun i => (#[1419,1419,2211,2805,3003,3003,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3201,3201,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrrrlrr 5 3201 = aBlrrrrllrrrrlrlrlrrrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrrlrrl : Tree := .assign 0 4 [156510,156510,227854,227854,173373,173373] [-36713,-36713,0,0,-19850,-19850]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrlrrl uBlrrrrllrrrrlrlrlrrrrrlrrl = true := by decide

def aBlrrrrllrrrrlrlrlrrrrrlrrr : Box := ⟨fun i => (#[1419,1419,2211,2805,3003,3201,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrlrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrrrlrr 5 3201 = aBlrrrrllrrrrlrlrlrrrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrrrlrrrl : Box := ⟨fun i => (#[1419,1419,2211,2805,3003,3201,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrlrrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrrrlrrr 6 3597 = aBlrrrrllrrrrlrlrlrrrrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrrlrrrl : Tree := .split 2 2409 (.split 4 3201 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [196002,196002,231050,231050,191822,142933] [-18866,-18866,0,0,-23046,-71935])) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716]))) (.split 4 3201 (.assign 2 5 [140348,186619,197938,195092,186558,132145,132145] [-46271,0,0,-2846,-11380,-54474,-54474]) (.split 7 4092 (.assign 2 5 [129790,176061,190108,190108,183712,145085,120867] [-34993,0,0,0,-6396,-30976,-43916]) (.split 1 1617 (.split 2 2508 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 2 5 [141682,171530,190108,190108,183712,132145,132145] [-29848,0,0,0,-6396,-39385,-39385])) (.split 4 3300 (.split 0 1617 (.split 2 2508 (.split 6 3498 (.assign 2 5 [130082,176353,194931,192783,189228,132145,132145] [-46271,0,0,-2148,-5703,-44208,-44208]) (.split 3 2904 (.assign 0 2 [274049,289802,289802,214081] [0,0,0,-59968]) (.assign 2 5 [129558,182093,194407,192783,185336,138409,138409] [-52535,0,0,-1624,-9071,-43684,-43684]))) (.assign 2 5 [145981,175829,194407,192783,185336,132145,132145] [-29848,0,0,-1624,-9071,-43684,-43684])) (.assign 0 4 [174704,174704,227854,227854,165951,139737] [-15670,-15670,0,0,-24423,-50637])) (.assign 4 8 [81005,81005,91390,125581,125581,125581,125581,125581,125581,125581] [-44576,-44576,-34191,0,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrrlrrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrlrrrl uBlrrrrllrrrrlrlrlrrrrrlrrrl = true := by decide

def aBlrrrrllrrrrlrlrlrrrrrlrrrr : Box := ⟨fun i => (#[1419,1419,2211,2805,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrlrrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrrrlrrr 6 3597 = aBlrrrrllrrrrlrlrlrrrrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrrlrrrr : Tree := .split 2 2409 (.split 4 3201 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [196002,196002,231050,231050,191822,142933] [-18866,-18866,0,0,-23046,-71935])) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716]))) (.split 4 3201 (.split 2 2508 (.split 1 1617 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 0 3 [253506,289802,307325,229707,175226] [-38566,-17523,0,-77618,-116846])) (.assign 2 5 [153925,183773,195092,195697,175977,136512,136512] [-34215,-4367,-605,0,-19720,-51628,-51628])) (.split 5 3300 (.split 1 1617 (.split 2 2508 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 2 5 [147569,177417,195995,195995,176550,137085,137085] [-34788,-4940,0,0,-19445,-45272,-45272])) (.split 0 1617 (.split 8 4092 (.assign 2 5 [146955,181948,195995,195995,176550,150025,150025] [-39933,-4940,0,0,-19445,-36863,-36863]) (.split 5 3234 (.assign 0 4 [146979,187031,227854,227854,181365,181365] [-55722,-15670,0,0,-21336,-21336]) (.split 7 4092 (.assign 2 5 [135677,181948,195995,195995,176550,150025,125807] [-39933,-4940,0,0,-19445,-36863,-49803]) (.split 5 3267 (.split 6 3696 (.split 2 2508 (.assign 0 4 [138379,182865,229707,229707,175674,175674] [-62009,-17523,0,0,-24714,-24714]) (.assign 2 5 [149615,179463,198041,198041,181384,134152,134152] [-31855,-2007,0,0,-16657,-47318,-47318])) (.assign 4 8 [67393,72401,111879,125581,125581,125581,125581,125581,125581,125581] [-58188,-53180,-13702,0,0,0,0,0,0,0])) (.assign 4 8 [67393,76909,106368,125581,125581,125581,125581,125581,125581,125581] [-58188,-48672,-19213,0,0,0,0,0,0,0]))))) (.assign 0 4 [174704,174704,227854,227854,165951,165951] [-15670,-15670,0,0,-24423,-24423]))) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrrlrrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrlrrrr uBlrrrrllrrrrlrlrlrrrrrlrrrr = true := by decide

def uBlrrrrllrrrrlrlrlrrrrrlrrr : Tree := .split 6 3597 uBlrrrrllrrrrlrlrlrrrrrlrrrl uBlrrrrllrrrrlrlrlrrrrrlrrrr

theorem uBlrrrrllrrrrlrlrlrrrrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrlrrr uBlrrrrllrrrrlrlrlrrrrrlrrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrrrlrrrl_edge,aBlrrrrllrrrrlrlrlrrrrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrrrlrrrl_ok,uBlrrrrllrrrrlrlrlrrrrrlrrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrrrlrr : Tree := .split 5 3201 uBlrrrrllrrrrlrlrlrrrrrlrrl uBlrrrrllrrrrlrlrlrrrrrlrrr

theorem uBlrrrrllrrrrlrlrlrrrrrlrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrlrr uBlrrrrllrrrrlrlrlrrrrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrrrlrrl_edge,aBlrrrrllrrrrlrlrlrrrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrrrlrrl_ok,uBlrrrrllrrrrlrlrlrrrrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrrrlr : Tree := .split 7 3993 uBlrrrrllrrrrlrlrlrrrrrlrl uBlrrrrllrrrrlrlrlrrrrrlrr

theorem uBlrrrrllrrrrlrlrlrrrrrlr_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrlr uBlrrrrllrrrrlrlrlrrrrrlr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrrrlrl_edge,aBlrrrrllrrrrlrlrlrrrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrrrlrl_ok,uBlrrrrllrrrrlrlrlrrrrrlrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrrrl : Tree := .split 3 2805 uBlrrrrllrrrrlrlrlrrrrrll uBlrrrrllrrrrlrlrlrrrrrlr

theorem uBlrrrrllrrrrlrlrlrrrrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrl uBlrrrrllrrrrlrlrlrrrrrl = true := by
  rw [uBlrrrrllrrrrlrlrlrrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrrrll_edge,aBlrrrrllrrrrlrlrlrrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrrrll_ok,uBlrrrrllrrrrlrlrlrrrrrlr_ok⟩

def aBlrrrrllrrrrlrlrlrrrrrr : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrrr 3 3003 = aBlrrrrllrrrrlrlrlrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrrrrl : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrrl_edge : goLeft aBlrrrrllrrrrlrlrlrrrrrr 2 2409 = aBlrrrrllrrrrlrlrlrrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrlrrrrrrll : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrrll_edge : goLeft aBlrrrrllrrrrlrlrlrrrrrrl 7 3993 = aBlrrrrllrrrrlrlrlrrrrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrrrll : Tree := .split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 6 3597 (.split 2 2310 (.split 5 3201 (.assign 0 5 [182501,182501,221356,211811,211811,211811,76112] [-38855,-38855,0,-9545,-9545,-9545,-145244]) (.split 0 1716 (.assign 0 1 [387585,382936,318430] [0,-4649,-69155]) (.assign 0 5 [143626,143626,189607,190108,190108,190108,133824] [-46482,-46482,-501,0,0,0,-56284]))) (.assign 2 5 [108545,190108,190108,190108,183712,161466,109516] [-47615,0,0,0,-6396,-28642,-46644])) (.split 3 3201 (.split 5 3201 (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545]) (.split 5 3300 (.assign 0 4 [163240,163240,211811,211811,189136,189136] [-38855,-38855,0,0,-12959,-12959]) (.split 4 3201 (.assign 0 4 [182501,182501,221356,211811,211811,162922] [-38855,-38855,0,-9545,-9545,-58434]) (.split 8 4092 (.assign 2 5 [104464,186210,190108,190108,175977,162071,136486] [-64416,-605,0,0,-14131,-24744,-32394]) (.split 7 3894 (.split 2 2310 (.split 6 3696 (.split 3 3102 (.assign 0 2 [313781,313781,313781,193363] [0,0,0,-120418]) (.assign 3 9 [87896,107623,121235,146598,156645,165811,125581,125581,125581,125581,125581] [-77915,-58188,-44576,-19213,-9166,0,-40230,-40230,-40230,-40230,-40230])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])) (.assign 2 5 [105979,187542,190108,190108,175977,169241,100640] [-38739,-605,0,0,-14131,-18906,-44078])) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0])))))) (.assign 3 9 [106718,106718,106718,145693,155740,162487,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-6747,0,-39325,-39325,-39325,-39325,-39325])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrrrll_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrrll uBlrrrrllrrrrlrlrlrrrrrrll = true := by decide

def aBlrrrrllrrrrlrlrlrrrrrrlr : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrrlr_edge : goRight aBlrrrrllrrrrlrlrlrrrrrrl 7 3993 = aBlrrrrllrrrrlrlrlrrrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrrrlr : Tree := .split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 6 3597 (.split 0 1716 (.split 5 3201 (.assign 0 5 [182501,182501,221356,211811,211811,211811,76112] [-38855,-38855,0,-9545,-9545,-9545,-145244]) (.split 4 3201 (.assign 0 4 [182501,182501,221356,211811,211811,162922] [-38855,-38855,0,-9545,-9545,-58434]) (.split 3 3201 (.split 8 4092 (.assign 2 5 [103046,184792,190108,190108,183712,153816,153816] [-81746,0,0,0,-6396,-30976,-30976]) (.split 7 4092 (.split 1 1716 (.assign 0 1 [396000,396000,305276] [0,0,-90724]) (.split 6 3498 (.assign 0 5 [138443,165830,211811,217296,195092,195092,162292] [-71025,-51466,-5485,0,-22204,-22204,-47176]) (.split 4 3300 (.assign 0 4 [158575,178134,211811,211811,192464,166250] [-42183,-27289,0,0,-12959,-34508]) (.assign 4 8 [81005,81005,99654,123162,125581,125581,125581,125581,125581,125581] [-44576,-44576,-25927,-2419,0,0,0,0,0,0])))) (.split 1 1716 (.assign 0 1 [396000,396000,305276] [0,0,-90724]) (.split 6 3498 (.assign 0 5 [138443,165830,211811,217296,195092,195092,162292] [-71025,-51466,-5485,0,-22204,-22204,-47176]) (.split 4 3300 (.assign 0 4 [158575,178134,211811,211811,192464,166250] [-42183,-27289,0,0,-12959,-34508]) (.assign 4 8 [81005,81005,99654,125581,125581,125581,125581,125581,125581,125581] [-44576,-44576,-25927,0,0,0,0,0,0,0])))))) (.split 5 3300 (.assign 0 4 [155290,155290,206013,201004,201004,201004] [-50723,-50723,0,-5009,-5009,-5009]) (.assign 3 9 [96683,96683,110295,120680,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-42157,-31772,0,0,-29290,-29290,-29290,-29290,-29290]))))) (.assign 0 5 [143626,143626,189607,190108,190108,190108,133824] [-46482,-46482,-501,0,0,0,-56284])) (.split 3 3201 (.split 5 3201 (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545]) (.split 5 3300 (.assign 0 4 [163240,163240,211811,211811,189136,189136] [-38855,-38855,0,0,-12959,-12959]) (.split 4 3201 (.assign 0 4 [182501,182501,221356,211811,211811,162922] [-38855,-38855,0,-9545,-9545,-58434]) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])))) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrrrlr_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrrlr uBlrrrrllrrrrlrlrlrrrrrrlr = true := by decide

def uBlrrrrllrrrrlrlrlrrrrrrl : Tree := .split 7 3993 uBlrrrrllrrrrlrlrlrrrrrrll uBlrrrrllrrrrlrlrlrrrrrrlr

theorem uBlrrrrllrrrrlrlrlrrrrrrl_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrrl uBlrrrrllrrrrlrlrlrrrrrrl = true := by
  rw [uBlrrrrllrrrrlrlrlrrrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrrrrll_edge,aBlrrrrllrrrrlrlrlrrrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrrrrll_ok,uBlrrrrllrrrrlrlrlrrrrrrlr_ok⟩

def aBlrrrrllrrrrlrlrlrrrrrrr : Box := ⟨fun i => (#[1419,1419,2409,3003,3003,3003,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrlrrrrrrr_edge : goRight aBlrrrrllrrrrlrlrlrrrrrr 2 2409 = aBlrrrrllrrrrlrlrlrrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrlrrrrrrr : Tree := .split 7 3993 (.assign 2 5 [132518,190108,190108,190108,175372,161466,121200] [-35326,0,0,0,-14736,-28642,-46644]) (.split 4 3201 (.assign 2 5 [137502,195092,195092,195092,175372,143464,143464] [-57590,0,0,0,-19720,-51628,-51628]) (.assign 2 5 [125259,182849,190108,190108,175977,144069,144069] [-58195,-605,0,0,-14131,-39385,-39385]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrlrrrrrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrrr uBlrrrrllrrrrlrlrlrrrrrrr = true := by decide

def uBlrrrrllrrrrlrlrlrrrrrr : Tree := .split 2 2409 uBlrrrrllrrrrlrlrlrrrrrrl uBlrrrrllrrrrlrlrlrrrrrrr

theorem uBlrrrrllrrrrlrlrlrrrrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrrrr uBlrrrrllrrrrlrlrlrrrrrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrrrrl_edge,aBlrrrrllrrrrlrlrlrrrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrrrrl_ok,uBlrrrrllrrrrlrlrlrrrrrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrrr : Tree := .split 3 3003 uBlrrrrllrrrrlrlrlrrrrrl uBlrrrrllrrrrlrlrlrrrrrr

theorem uBlrrrrllrrrrlrlrlrrrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrrr uBlrrrrllrrrrlrlrlrrrrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrrrl_edge,aBlrrrrllrrrrlrlrlrrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrrrl_ok,uBlrrrrllrrrrlrlrlrrrrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrrr : Tree := .split 4 3003 uBlrrrrllrrrrlrlrlrrrrl uBlrrrrllrrrrlrlrlrrrrr

theorem uBlrrrrllrrrrlrlrlrrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrrr uBlrrrrllrrrrlrlrlrrrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrrl_edge,aBlrrrrllrrrrlrlrlrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrrl_ok,uBlrrrrllrrrrlrlrlrrrrr_ok⟩

def uBlrrrrllrrrrlrlrlrrr : Tree := .split 0 1419 uBlrrrrllrrrrlrlrlrrrl uBlrrrrllrrrrlrlrlrrrr

theorem uBlrrrrllrrrrlrlrlrrr_ok : check table5 aBlrrrrllrrrrlrlrlrrr uBlrrrrllrrrrlrlrlrrr = true := by
  rw [uBlrrrrllrrrrlrlrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrrl_edge,aBlrrrrllrrrrlrlrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrrl_ok,uBlrrrrllrrrrlrlrlrrrr_ok⟩

def uBlrrrrllrrrrlrlrlrr : Tree := .split 5 3003 uBlrrrrllrrrrlrlrlrrl uBlrrrrllrrrrlrlrlrrr

theorem uBlrrrrllrrrrlrlrlrr_ok : check table5 aBlrrrrllrrrrlrlrlrr uBlrrrrllrrrrlrlrlrr = true := by
  rw [uBlrrrrllrrrrlrlrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrrl_edge,aBlrrrrllrrrrlrlrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrrl_ok,uBlrrrrllrrrrlrlrlrrr_ok⟩

def uBlrrrrllrrrrlrlrlr : Tree := .split 1 1419 uBlrrrrllrrrrlrlrlrl uBlrrrrllrrrrlrlrlrr

theorem uBlrrrrllrrrrlrlrlr_ok : check table5 aBlrrrrllrrrrlrlrlr uBlrrrrllrrrrlrlrlr = true := by
  rw [uBlrrrrllrrrrlrlrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrlrl_edge,aBlrrrrllrrrrlrlrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrlrl_ok,uBlrrrrllrrrrlrlrlrr_ok⟩

def uBlrrrrllrrrrlrlrl : Tree := .split 8 3993 uBlrrrrllrrrrlrlrll uBlrrrrllrrrrlrlrlr

theorem uBlrrrrllrrrrlrlrl_ok : check table5 aBlrrrrllrrrrlrlrl uBlrrrrllrrrrlrlrl = true := by
  rw [uBlrrrrllrrrrlrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrll_edge,aBlrrrrllrrrrlrlrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrll_ok,uBlrrrrllrrrrlrlrlr_ok⟩

def aBlrrrrllrrrrlrlrr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrr_edge : goRight aBlrrrrllrrrrlrlr 6 3795 = aBlrrrrllrrrrlrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrl_edge : goLeft aBlrrrrllrrrrlrlrr 6 3993 = aBlrrrrllrrrrlrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrll : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrll_edge : goLeft aBlrrrrllrrrrlrlrrl 1 1419 = aBlrrrrllrrrrlrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrll : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrll_ok : check table5 aBlrrrrllrrrrlrlrrll uBlrrrrllrrrrlrlrrll = true := by decide

def aBlrrrrllrrrrlrlrrlr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,2607,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlr_edge : goRight aBlrrrrllrrrrlrlrrl 1 1419 = aBlrrrrllrrrrlrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrl : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,2607,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3003,3003,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrl_edge : goLeft aBlrrrrllrrrrlrlrrlr 5 3003 = aBlrrrrllrrrrlrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrl : Tree := .assign 1 3 [202874,239587,227854,227854,227854] [-36713,0,-11733,-11733,-11733]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrl_ok : check table5 aBlrrrrllrrrrlrlrrlrl uBlrrrrllrrrrlrlrrlrl = true := by decide

def aBlrrrrllrrrrlrlrrlrr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrr_edge : goRight aBlrrrrllrrrrlrlrrlr 5 3003 = aBlrrrrllrrrrlrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrl : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrr 0 1419 = aBlrrrrllrrrrlrlrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrll : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2409,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrll_edge : goLeft aBlrrrrllrrrrlrlrrlrrl 2 2409 = aBlrrrrllrrrrlrlrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrll : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrll_ok : check table5 aBlrrrrllrrrrlrlrrlrrll uBlrrrrllrrrrlrlrrlrrll = true := by decide

def aBlrrrrllrrrrlrlrrlrrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlr_edge : goRight aBlrrrrllrrrrlrlrrlrrl 2 2409 = aBlrrrrllrrrrlrlrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlr 4 3003 = aBlrrrrllrrrrlrlrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrll : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrll_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrl 8 3993 = aBlrrrrllrrrrlrlrrlrrlrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrll : Tree := .assign 2 5 [181197,198518,198518,216523,161466,161466,161466] [-35326,-18005,-18005,0,-55057,-55057,-55057]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrll_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrll uBlrrrrllrrrrlrlrrlrrlrll = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrlr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrl 8 3993 = aBlrrrrllrrrrlrlrrlrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrlrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrlr 7 3993 = aBlrrrrllrrrrlrlrrlrrlrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrlrl : Tree := .split 7 3894 (.assign 2 5 [169720,198518,198518,212703,168636,168636,114145] [-28271,-14185,-14185,0,-44067,-44067,-83846]) (.split 0 1221 (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 5 3201 (.assign 2 5 [195629,208004,208004,226009,161466,161466,127983] [-25686,-18005,-18005,0,-64543,-64543,-93332]) (.split 4 2805 (.assign 0 3 [204913,274716,279242,239899,239899] [-74329,-4526,0,-39343,-39343]) (.assign 2 5 [175064,187439,198518,209342,165364,165364,131881] [-29584,-21903,-10824,0,-43978,-43978,-72767])))) (.split 1 1617 (.split 5 3201 (.split 3 2805 (.assign 0 3 [235964,274716,279242,239899,178262] [-25873,-4526,0,-39343,-83575]) (.assign 2 5 [161733,208004,208004,214930,161466,161466,121200] [-35326,-6926,-6926,0,-53464,-53464,-75859])) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 3 [258516,274716,311429,227854,227854] [-52913,-36713,0,-83575,-83575]))) (.assign 0 3 [217640,277435,293105,227854,227854] [-75465,-15670,0,-65251,-65251])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrlrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrlrl uBlrrrrllrrrrlrlrrlrrlrlrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrlrr : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrlrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrlr 7 3993 = aBlrrrrllrrrrlrlrrlrrlrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrlrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,2805,2805,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrlrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrlrr 4 2805 = aBlrrrrllrrrrlrlrrlrrlrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrlrrl : Tree := .assign 0 3 [204913,274716,279242,239899,239899] [-74329,-4526,0,-39343,-39343]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrlrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrlrrl uBlrrrrllrrrrlrlrrlrrlrlrrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrlrrr : Box := ⟨fun i => (#[1000,1419,2409,2607,2805,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrlrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrlrr 4 2805 = aBlrrrrllrrrrlrlrrlrrlrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrlrrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2805,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrlrrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrlrrr 0 1221 = aBlrrrrllrrrrlrlrrlrrlrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrlrrrl : Tree := .split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.assign 1 3 [198078,239587,227854,227854,188626] [-15670,0,-11733,-11733,-25122]) (.split 8 4092 (.assign 2 5 [163525,184927,198518,209342,165364,153397,153397] [-43305,-21903,-10824,0,-43978,-53433,-53433]) (.split 3 2805 (.split 0 1122 (.split 7 4092 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.split 6 3894 (.split 2 2508 (.assign 0 1 [456499,474021,289802] [-17522,0,-184219]) (.assign 2 5 [172552,184927,198518,206367,171202,148245,128472] [-26175,-16751,-7849,0,-35165,-53433,-70255])) (.assign 5 7 [67393,120136,123162,125581,127850,127850,127850,127850,127850] [-60457,-7714,-4688,-2269,0,0,0,0,0]))) (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.split 6 3894 (.split 5 3300 (.assign 1 3 [204433,244963,239899,227854,174076] [-8901,0,-5064,-17109,-39258]) (.assign 5 7 [81005,116415,125581,125581,127850,127850,127850,127850,127850] [-46845,-11435,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])))) (.assign 0 3 [190473,284127,277435,246591,168120] [-49590,0,-6692,-37536,-71943])) (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 7 4092 (.assign 2 5 [168670,198518,198518,209342,165364,155909,136136] [-33839,-10824,-10824,0,-43978,-53433,-66373]) (.split 6 3894 (.assign 2 5 [168670,198518,198518,206367,171202,139994,139994] [-37697,-7849,-7849,0,-35165,-66373,-66373]) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrlrrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrlrrrl uBlrrrrllrrrrlrlrrlrrlrlrrrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrlrrrr : Box := ⟨fun i => (#[1221,1419,2409,2607,2805,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrlrrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrlrrr 0 1221 = aBlrrrrllrrrrlrlrrlrrlrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrlrrrr : Tree := .split 1 1617 (.split 5 3201 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 4 [171934,202874,239587,227854,227854,158633] [-52913,-36713,0,-11733,-11733,-66214])) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 3 [258516,274716,311429,227854,227854] [-52913,-36713,0,-83575,-83575]))) (.assign 0 3 [217640,277435,293105,227854,227854] [-75465,-15670,0,-65251,-65251])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrlrrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrlrrrr uBlrrrrllrrrrlrlrrlrrlrlrrrr = true := by decide

def uBlrrrrllrrrrlrlrrlrrlrlrrr : Tree := .split 0 1221 uBlrrrrllrrrrlrlrrlrrlrlrrrl uBlrrrrllrrrrlrlrrlrrlrlrrrr

theorem uBlrrrrllrrrrlrlrrlrrlrlrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrlrrr uBlrrrrllrrrrlrlrrlrrlrlrrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrlrrrl_edge,aBlrrrrllrrrrlrlrrlrrlrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrlrrrl_ok,uBlrrrrllrrrrlrlrrlrrlrlrrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrlrr : Tree := .split 4 2805 uBlrrrrllrrrrlrlrrlrrlrlrrl uBlrrrrllrrrrlrlrrlrrlrlrrr

theorem uBlrrrrllrrrrlrlrrlrrlrlrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrlrr uBlrrrrllrrrrlrlrrlrrlrlrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrlrrl_edge,aBlrrrrllrrrrlrlrrlrrlrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrlrrl_ok,uBlrrrrllrrrrlrlrrlrrlrlrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrlr : Tree := .split 7 3993 uBlrrrrllrrrrlrlrrlrrlrlrl uBlrrrrllrrrrlrlrrlrrlrlrr

theorem uBlrrrrllrrrrlrlrrlrrlrlr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrlr uBlrrrrllrrrrlrlrrlrrlrlr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrlrl_edge,aBlrrrrllrrrrlrlrrlrrlrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrlrl_ok,uBlrrrrllrrrrlrlrrlrrlrlrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrl : Tree := .split 8 3993 uBlrrrrllrrrrlrlrrlrrlrll uBlrrrrllrrrrlrlrrlrrlrlr

theorem uBlrrrrllrrrrlrlrrlrrlrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrl uBlrrrrllrrrrlrlrrlrrlrl = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrll_edge,aBlrrrrllrrrrlrlrrlrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrll_ok,uBlrrrrllrrrrlrlrrlrrlrlr_ok⟩

def aBlrrrrllrrrrlrlrrlrrlrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlr 4 3003 = aBlrrrrllrrrrlrlrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrr 8 3993 = aBlrrrrllrrrrlrlrrlrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrl : Tree := .assign 2 5 [154782,172103,190108,190108,161466,161466,161466] [-35326,-18005,0,0,-28642,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrl uBlrrrrllrrrrlrlrrlrrlrrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrr 8 3993 = aBlrrrrllrrrrlrlrrlrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrrr 3 3003 = aBlrrrrllrrrrlrlrrlrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrrll : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3993,4092,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrll_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrrrl 8 4092 = aBlrrrrllrrrrlrlrrlrrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrll : Tree := .split 0 1221 (.split 4 3201 (.assign 2 5 [151368,172770,195092,195092,161466,149499,149499] [-39407,-18005,0,0,-33626,-41276,-41276]) (.assign 2 5 [141068,162470,190108,190108,165364,153397,153397] [-43305,-21903,0,0,-24744,-30976,-30976])) (.split 4 3201 (.assign 2 5 [151368,172770,195092,195092,161466,149499,149499] [-39407,-18005,0,0,-33626,-41276,-41276]) (.assign 2 5 [141068,162470,190108,190108,165364,153397,153397] [-43305,-21903,0,0,-24744,-30976,-30976]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrll_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrll uBlrrrrllrrrrlrlrrlrrlrrrll = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrrrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrrrl 8 4092 = aBlrrrrllrrrrlrlrrlrrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrrrlr 7 3993 = aBlrrrrllrrrrlrlrrlrrlrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrlrl : Tree := .split 2 2508 (.split 0 1221 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.assign 0 4 [127423,194659,229707,229707,190479,190479] [-84759,-17523,0,0,-21703,-21703])) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 4 3201 (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.assign 2 5 [141895,188166,195092,198990,165364,165364,125098] [-39224,-10824,-3898,0,-33626,-33626,-56021])) (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.assign 2 5 [133013,179284,190108,190108,165364,165364,125098] [-39224,-10824,0,0,-24744,-24744,-47139]))))))) (.assign 2 5 [159728,172103,190108,190108,161466,161466,127983] [-25686,-18005,0,0,-28642,-28642,-57431])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrlrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrl uBlrrrrllrrrrlrlrrlrrlrrrlrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrrrlrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrrrlr 7 3993 = aBlrrrrllrrrrlrlrrlrrlrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrrlrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3201,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrrrlrr 4 3201 = aBlrrrrllrrrrlrlrrlrrlrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrrlrrll : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2607,3003,3201,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrll_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrrrlrrl 0 1221 = aBlrrrrllrrrrlrlrrlrrlrrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrlrrll : Tree := .split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.split 3 2805 (.assign 1 3 [200701,242210,239899,214465,214465] [-41509,0,-2311,-27745,-27745]) (.split 7 4092 (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.assign 2 5 [163687,193535,202266,202266,161466,152011,132238] [-29941,-6926,0,0,-40800,-48450,-61390])) (.split 1 1716 (.split 0 1122 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 0 1 [466694,488678,278179] [-21984,0,-210499])) (.assign 1 3 [204372,234315,227854,214465,214465] [-29943,0,-6461,-19850,-19850])))) (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 3 2805 (.split 5 3300 (.split 7 4092 (.split 6 3894 (.assign 2 5 [164155,176530,198852,201418,171202,148245,128472] [-26175,-16751,-2566,0,-30216,-45036,-61858]) (.assign 5 7 [67393,120136,123162,125581,127850,127850,127850,127850,127850] [-60457,-7714,-4688,-2269,0,0,0,0,0])) (.split 5 3234 (.split 0 1122 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [208383,242210,239899,214465,208214] [-29943,0,-2311,-27745,-30112])) (.split 1 1716 (.assign 0 1 [466694,488678,278179] [-21984,0,-210499]) (.assign 1 3 [208383,242210,239899,214465,208214] [-29943,0,-2311,-27745,-30112]))) (.assign 5 7 [72401,116415,125581,125581,127850,127850,127850,127850,127850] [-55449,-11435,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [81005,116415,123162,125581,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-2269,0,0,0,0,0])) (.split 6 3894 (.assign 2 5 [153925,183773,195092,197658,171202,139994,139994] [-37697,-7849,-2566,0,-26456,-51628,-51628]) (.assign 5 7 [67393,120136,123162,125581,127850,127850,127850,127850,127850] [-60457,-7714,-4688,-2269,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrll_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrll uBlrrrrllrrrrlrlrrlrrlrrrlrrll = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrrrlrrlr : Box := ⟨fun i => (#[1221,1419,2409,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3201,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrlr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrrrlrrl 0 1221 = aBlrrrrllrrrrlrlrrlrrlrrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrrlrrlrl : Box := ⟨fun i => (#[1221,1419,2409,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2508,3003,3201,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrlrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrrrlrrlr 2 2508 = aBlrrrrllrrrrlrlrrlrrlrrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrlrrlrl : Tree := .split 5 3201 (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 3 2805 (.assign 0 2 [280783,289802,289802,226354] [0,0,0,-54429]) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.assign 0 4 [127423,194659,229707,229707,190479,190479] [-84759,-17523,0,0,-21703,-21703])))) (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 3 2805 (.assign 0 2 [280783,289802,289802,226354] [0,0,0,-54429]) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 7 4092 (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrlrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrlrl uBlrrrrllrrrrlrlrrlrrlrrrlrrlrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrrrlrrlrr : Box := ⟨fun i => (#[1221,1419,2508,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3201,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrlrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrrrlrrlr 2 2508 = aBlrrrrllrrrrlrlrrlrrlrrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl : Box := ⟨fun i => (#[1221,1419,2508,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3201,3201,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrrrlrrlrr 5 3201 = aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl : Tree := .split 5 3102 (.assign 0 4 [127340,181417,227854,227854,202513,202513] [-90790,-36713,0,0,-15617,-15617]) (.split 3 2805 (.split 1 1617 (.split 7 4092 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343])) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343]))) (.assign 1 3 [200701,242210,239899,214465,214465] [-41509,0,-2311,-27745,-27745])) (.split 7 4092 (.assign 2 5 [163687,193535,202266,204544,163744,154289,134516] [-32219,-9204,-2278,0,-40800,-48450,-61390]) (.split 1 1617 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 1 [456146,460088,274716] [-3942,0,-185372])) (.split 3 2904 (.assign 1 3 [196707,238216,234042,214465,214465] [-41509,0,-4174,-23751,-23751]) (.assign 2 5 [161099,197211,202266,204544,163744,143715,143715] [-41418,-5306,-2278,0,-40800,-58802,-58802])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr : Box := ⟨fun i => (#[1221,1419,2508,2607,3003,3201,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3201,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrrrlrrlrr 5 3201 = aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr : Tree := .split 5 3300 (.split 3 2805 (.split 0 1320 (.split 1 1617 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.split 5 3234 (.split 7 4092 (.split 3 2706 (.assign 1 3 [199928,246331,245426,214465,207204] [-41509,0,-905,-31866,-34233]) (.assign 2 5 [164295,186378,201167,205065,165364,154774,135001] [-32704,-15747,-3898,0,-39701,-47351,-61998])) (.split 1 1716 (.split 6 3894 (.split 8 4158 (.assign 2 5 [164731,175583,201167,203733,171202,139588,139588] [-27603,-16751,-2566,0,-32531,-52746,-52746]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])) (.assign 1 3 [208383,242210,239899,214465,208214] [-29943,0,-2311,-27745,-30112]))) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0]))) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343])) (.split 6 3894 (.assign 2 5 [157685,187533,198852,201418,171202,139994,139994] [-37697,-7849,-2566,0,-30216,-55388,-55388]) (.assign 5 7 [67393,120136,123162,125581,127850,127850,127850,127850,127850] [-60457,-7714,-4688,-2269,0,0,0,0,0]))) (.assign 5 7 [81005,116415,123162,125581,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-2269,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr = true := by decide

def uBlrrrrllrrrrlrlrrlrrlrrrlrrlrr : Tree := .split 5 3201 uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr

theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrlrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrlrr uBlrrrrllrrrrlrlrrlrrlrrrlrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrrrlrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl_edge,aBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrl_ok,uBlrrrrllrrrrlrlrrlrrlrrrlrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrrrlrrlr : Tree := .split 2 2508 uBlrrrrllrrrrlrlrrlrrlrrrlrrlrl uBlrrrrllrrrrlrlrrlrrlrrrlrrlrr

theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrlr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrlr uBlrrrrllrrrrlrlrrlrrlrrrlrrlr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrrrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrrlrrlrl_edge,aBlrrrrllrrrrlrlrrlrrlrrrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrrlrrlrl_ok,uBlrrrrllrrrrlrlrrlrrlrrrlrrlrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrrrlrrl : Tree := .split 0 1221 uBlrrrrllrrrrlrlrrlrrlrrrlrrll uBlrrrrllrrrrlrlrrlrrlrrrlrrlr

theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrl uBlrrrrllrrrrlrlrrlrrlrrrlrrl = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrrlrrll_edge,aBlrrrrllrrrrlrlrrlrrlrrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrrlrrll_ok,uBlrrrrllrrrrlrlrrlrrlrrrlrrlr_ok⟩

def aBlrrrrllrrrrlrlrrlrrlrrrlrrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3201,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrrrlrr 4 3201 = aBlrrrrllrrrrlrlrrlrrlrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrlrrrlrrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3201,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrlrrrlrrr 0 1221 = aBlrrrrllrrrrlrlrrlrrlrrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrlrrrl : Tree := .split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 3 2805 (.split 7 4092 (.split 0 1122 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.split 6 3894 (.split 2 2508 (.assign 0 1 [456499,474021,289802] [-17522,0,-184219]) (.assign 2 5 [150095,162470,190108,190108,171202,148245,128472] [-26175,-16751,0,0,-18906,-30976,-47798])) (.assign 4 8 [67393,67393,120136,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-2419,0,0,0,0,0,0]))) (.split 1 1716 (.assign 0 1 [466694,488678,278179] [-21984,0,-210499]) (.split 6 3894 (.split 2 2508 (.assign 0 1 [443208,450203,289802] [-6995,0,-160401]) (.assign 2 5 [150095,162470,190108,190108,171202,148245,128472] [-26175,-16751,0,0,-18906,-30976,-47798])) (.assign 4 8 [67393,67393,120136,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-2419,0,0,0,0,0,0])))) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0])) (.split 7 4092 (.split 0 1122 (.split 2 2508 (.assign 0 1 [456499,474021,289802] [-17522,0,-184219]) (.assign 2 5 [146213,176061,190108,190108,165364,155909,136136] [-33839,-10824,0,0,-24744,-30976,-43916])) (.split 2 2508 (.assign 0 1 [443208,450203,289802] [-6995,0,-160401]) (.assign 2 5 [146213,176061,190108,190108,165364,155909,136136] [-33839,-10824,0,0,-24744,-30976,-43916]))) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrrl uBlrrrrllrrrrlrlrrlrrlrrrlrrrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrlrrrlrrrr : Box := ⟨fun i => (#[1221,1419,2409,2607,3201,3201,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrlrrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrrrlrrr 0 1221 = aBlrrrrllrrrrlrlrrlrrlrrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrlrrrr : Tree := .split 7 4092 (.split 3 2805 (.split 0 1320 (.split 1 1617 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.split 2 2508 (.assign 0 2 [260595,289802,289802,215622] [-1596,0,0,-46569]) (.split 6 3894 (.assign 2 5 [150095,162470,190108,190108,171202,148245,128472] [-26175,-16751,0,0,-18906,-30976,-47798]) (.assign 4 8 [67393,67393,120136,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-2419,0,0,0,0,0,0])))) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343])) (.split 8 4158 (.assign 2 5 [135642,176061,190108,190108,165364,155909,143764] [-45817,-10824,0,0,-24744,-30976,-37695]) (.assign 4 8 [67393,67393,116415,123162,126893,126893,126893,126893,126893,126893] [-59500,-59500,-10478,-3731,0,0,0,0,0,0]))) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrrr uBlrrrrllrrrrlrlrrlrrlrrrlrrrr = true := by decide

def uBlrrrrllrrrrlrlrrlrrlrrrlrrr : Tree := .split 0 1221 uBlrrrrllrrrrlrlrrlrrlrrrlrrrl uBlrrrrllrrrrlrlrrlrrlrrrlrrrr

theorem uBlrrrrllrrrrlrlrrlrrlrrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrrr uBlrrrrllrrrrlrlrrlrrlrrrlrrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrrlrrrl_edge,aBlrrrrllrrrrlrlrrlrrlrrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrrlrrrl_ok,uBlrrrrllrrrrlrlrrlrrlrrrlrrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrrrlrr : Tree := .split 4 3201 uBlrrrrllrrrrlrlrrlrrlrrrlrrl uBlrrrrllrrrrlrlrrlrrlrrrlrrr

theorem uBlrrrrllrrrrlrlrrlrrlrrrlrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlrr uBlrrrrllrrrrlrlrrlrrlrrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrrlrrl_edge,aBlrrrrllrrrrlrlrrlrrlrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrrlrrl_ok,uBlrrrrllrrrrlrlrrlrrlrrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrrrlr : Tree := .split 7 3993 uBlrrrrllrrrrlrlrrlrrlrrrlrl uBlrrrrllrrrrlrlrrlrrlrrrlrr

theorem uBlrrrrllrrrrlrlrrlrrlrrrlr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrlr uBlrrrrllrrrrlrlrrlrrlrrrlr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrrlrl_edge,aBlrrrrllrrrrlrlrrlrrlrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrrlrl_ok,uBlrrrrllrrrrlrlrrlrrlrrrlrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrrrl : Tree := .split 8 4092 uBlrrrrllrrrrlrlrrlrrlrrrll uBlrrrrllrrrrlrlrrlrrlrrrlr

theorem uBlrrrrllrrrrlrlrrlrrlrrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrl uBlrrrrllrrrrlrlrrlrrlrrrl = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrrll_edge,aBlrrrrllrrrrlrlrrlrrlrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrrll_ok,uBlrrrrllrrrrlrlrrlrrlrrrlr_ok⟩

def aBlrrrrllrrrrlrlrrlrrlrrrr : Box := ⟨fun i => (#[1000,1419,2409,3003,3003,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrlrrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrlrrr 3 3003 = aBlrrrrllrrrrlrlrrlrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrlrrrr : Tree := .split 7 3993 (.assign 2 5 [132518,190108,190108,190108,161466,161466,121200] [-35326,0,0,0,-28642,-28642,-46644]) (.split 0 1221 (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.assign 2 5 [148941,190108,190108,190108,161466,143464,143464] [-41167,0,0,0,-28642,-46644,-46644])) (.split 2 2508 (.split 5 3201 (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 1 1716 (.assign 0 1 [436859,437208,291902] [-349,0,-145306]) (.assign 0 4 [118005,196807,226836,214551,214551,214551] [-108831,-30029,0,-12285,-12285,-12285])))) (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 4 3201 (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 8 4092 (.assign 2 5 [151368,195092,195092,198990,165364,157714,157714] [-47622,-3898,-3898,0,-33626,-41276,-41276]) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])))) (.split 7 4092 (.assign 2 5 [127202,184792,190108,190108,165364,157714,133496] [-47622,-3898,0,0,-24744,-30976,-41328]) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0]))))) (.assign 2 5 [148941,190108,190108,190108,161466,143464,143464] [-41167,0,0,0,-28642,-46644,-46644])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrlrrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrrr uBlrrrrllrrrrlrlrrlrrlrrrr = true := by decide

def uBlrrrrllrrrrlrlrrlrrlrrr : Tree := .split 3 3003 uBlrrrrllrrrrlrlrrlrrlrrrl uBlrrrrllrrrrlrlrrlrrlrrrr

theorem uBlrrrrllrrrrlrlrrlrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrrr uBlrrrrllrrrrlrlrrlrrlrrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrrl_edge,aBlrrrrllrrrrlrlrrlrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrrl_ok,uBlrrrrllrrrrlrlrrlrrlrrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlrr : Tree := .split 8 3993 uBlrrrrllrrrrlrlrrlrrlrrl uBlrrrrllrrrrlrlrrlrrlrrr

theorem uBlrrrrllrrrrlrlrrlrrlrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlrr uBlrrrrllrrrrlrlrrlrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrrl_edge,aBlrrrrllrrrrlrlrrlrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrrl_ok,uBlrrrrllrrrrlrlrrlrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrlr : Tree := .split 4 3003 uBlrrrrllrrrrlrlrrlrrlrl uBlrrrrllrrrrlrlrrlrrlrr

theorem uBlrrrrllrrrrlrlrrlrrlr_ok : check table5 aBlrrrrllrrrrlrlrrlrrlr uBlrrrrllrrrrlrlrrlrrlr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrlrl_edge,aBlrrrrllrrrrlrlrrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrlrl_ok,uBlrrrrllrrrrlrlrrlrrlrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrl : Tree := .split 2 2409 uBlrrrrllrrrrlrlrrlrrll uBlrrrrllrrrrlrlrrlrrlr

theorem uBlrrrrllrrrrlrlrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrl uBlrrrrllrrrrlrlrrlrrl = true := by
  rw [uBlrrrrllrrrrlrlrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrll_edge,aBlrrrrllrrrrlrlrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrll_ok,uBlrrrrllrrrrlrlrrlrrlr_ok⟩

def aBlrrrrllrrrrlrlrrlrrr : Box := ⟨fun i => (#[1419,1419,2211,2607,2607,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrr_edge : goRight aBlrrrrllrrrrlrlrrlrr 0 1419 = aBlrrrrllrrrrlrlrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrrl : Box := ⟨fun i => (#[1419,1419,2211,2607,2607,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrr 4 3003 = aBlrrrrllrrrrlrlrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrrl : Tree := .assign 0 3 [274716,274716,311429,227854,227854] [-36713,-36713,0,-83575,-83575]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrrl uBlrrrrllrrrrlrlrrlrrrl = true := by decide
#print axioms A023393M5.uBlrrrrllrrrrlrlrrlrrrl_ok

def aBlrrrrllrrrrlrlrrlrrrr : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrr 4 3003 = aBlrrrrllrrrrlrlrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrrrl : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrrr 3 3003 = aBlrrrrllrrrrlrlrrlrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrrrll : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3201,3201,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrll_edge : goLeft aBlrrrrllrrrrlrlrrlrrrrl 5 3201 = aBlrrrrllrrrrlrlrrlrrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrrrll : Tree := .assign 0 4 [156510,156510,227854,227854,173373,173373] [-36713,-36713,0,0,-19850,-19850]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrrrll_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrll uBlrrrrllrrrrlrlrrlrrrrll = true := by decide

def aBlrrrrllrrrrlrlrrlrrrrlr : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrlr_edge : goRight aBlrrrrllrrrrlrlrrlrrrrl 5 3201 = aBlrrrrllrrrrlrlrrlrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrrrlrl : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrlrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrrrlr 8 3993 = aBlrrrrllrrrrlrlrrlrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrrrlrl : Tree := .split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.assign 2 5 [126297,183182,190108,194006,165364,165364,165364] [-67709,-10824,-3898,0,-28642,-28642,-28642])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrrrlrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrlrl uBlrrrrllrrrrlrlrrlrrrrlrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrrrlrr : Box := ⟨fun i => (#[1419,1419,2211,2607,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrlrr_edge : goRight aBlrrrrllrrrrlrlrrlrrrrlr 8 3993 = aBlrrrrllrrrrlrlrrlrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrrrlrr : Tree := .split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.split 7 3993 (.split 5 3300 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [180327,180327,231050,231050,169147,169147] [-18866,-18866,0,0,-30046,-30046])) (.assign 2 5 [142798,189069,195995,199893,165364,165364,125098] [-39224,-10824,-3898,0,-34529,-34529,-56924])) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])) (.split 5 3300 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [180327,180327,231050,231050,169147,169147] [-18866,-18866,0,0,-30046,-30046])) (.split 8 4092 (.assign 2 5 [152271,187264,195995,199893,165364,155909,155909] [-45817,-10824,-3898,0,-34529,-42179,-42179]) (.split 1 1617 (.split 4 3135 (.assign 0 3 [274716,274716,311429,227854,193324] [-36713,-36713,0,-83575,-118105]) (.split 7 4092 (.split 2 2508 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 2 5 [153552,183400,195995,197006,165364,155909,136136] [-33839,-10824,-1011,0,-31642,-38315,-51255])) (.split 8 4158 (.split 6 3894 (.assign 2 5 [140960,181379,195995,196588,171202,146215,146215] [-48268,-7849,-593,0,-25386,-43013,-43013]) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.split 0 1617 (.split 4 3135 (.assign 0 4 [153851,203753,227854,227854,202433,146201] [-45822,-15670,0,0,-16990,-53472]) (.split 5 3234 (.assign 0 4 [146979,187031,227854,227854,181365,181365] [-55722,-15670,0,0,-21336,-21336]) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0]))) (.assign 0 4 [174704,174704,227854,227854,165951,165951] [-15670,-15670,0,0,-24423,-24423]))))) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrrrlrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrlrr uBlrrrrllrrrrlrlrrlrrrrlrr = true := by decide

def uBlrrrrllrrrrlrlrrlrrrrlr : Tree := .split 8 3993 uBlrrrrllrrrrlrlrrlrrrrlrl uBlrrrrllrrrrlrlrrlrrrrlrr

theorem uBlrrrrllrrrrlrlrrlrrrrlr_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrlr uBlrrrrllrrrrlrlrrlrrrrlr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrrrlrl_edge,aBlrrrrllrrrrlrlrrlrrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrrrlrl_ok,uBlrrrrllrrrrlrlrrlrrrrlrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrrrl : Tree := .split 5 3201 uBlrrrrllrrrrlrlrrlrrrrll uBlrrrrllrrrrlrlrrlrrrrlr

theorem uBlrrrrllrrrrlrlrrlrrrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrl uBlrrrrllrrrrlrlrrlrrrrl = true := by
  rw [uBlrrrrllrrrrlrlrrlrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrrrll_edge,aBlrrrrllrrrrlrlrrlrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrrrll_ok,uBlrrrrllrrrrlrlrrlrrrrlr_ok⟩

def aBlrrrrllrrrrlrlrrlrrrrr : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrrr 3 3003 = aBlrrrrllrrrrlrlrrlrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrrrrl : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrrrr 8 3993 = aBlrrrrllrrrrlrlrrlrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrrrrl : Tree := .assign 2 5 [126297,190108,190108,190108,161466,161466,161466] [-63811,0,0,0,-28642,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrrrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrrl uBlrrrrllrrrrlrlrrlrrrrrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrrrrr : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrrrr 8 3993 = aBlrrrrllrrrrlrlrrlrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrlrrrrrrl : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrrrl_edge : goLeft aBlrrrrllrrrrlrlrrlrrrrrr 7 3993 = aBlrrrrllrrrrlrlrrlrrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrrrrrl : Tree := .split 2 2409 (.split 5 3201 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545])) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 4 3201 (.assign 0 4 [182501,182501,221356,211811,211811,162922] [-38855,-38855,0,-9545,-9545,-58434]) (.split 5 3300 (.assign 0 4 [155290,155290,206013,201004,201004,201004] [-50723,-50723,0,-5009,-5009,-5009]) (.assign 4 8 [67393,81005,116415,116415,123162,123162,123162,123162,123162,123162] [-55769,-42157,-6747,-6747,0,0,0,0,0,0]))))) (.assign 2 5 [132518,190108,190108,190108,161466,161466,121200] [-35326,0,0,0,-28642,-28642,-46644])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrrrrrl_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrrrl uBlrrrrllrrrrlrlrrlrrrrrrl = true := by decide

def aBlrrrrllrrrrlrlrrlrrrrrrr : Box := ⟨fun i => (#[1419,1419,2211,3003,3003,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrlrrrrrrr_edge : goRight aBlrrrrllrrrrlrlrrlrrrrrr 7 3993 = aBlrrrrllrrrrlrlrrlrrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrlrrrrrrr : Tree := .split 3 3201 (.split 5 3201 (.split 0 1617 (.split 2 2409 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 7 4092 (.assign 2 5 [144676,202266,202266,202266,161466,153816,129598] [-43724,0,0,0,-40800,-48450,-58802]) (.split 1 1617 (.split 1 1518 (.assign 0 1 [457696,457696,274716] [0,0,-182980]) (.assign 0 4 [148859,169831,226664,214465,214465,214465] [-77805,-56833,0,-12199,-12199,-12199])) (.assign 0 4 [148859,185155,226664,214465,214465,214465] [-77805,-41509,0,-12199,-12199,-12199])))) (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545])) (.split 5 3300 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [163240,163240,211811,211811,189136,189136] [-38855,-38855,0,0,-12959,-12959])) (.split 7 4092 (.assign 2 5 [138405,195995,195995,199893,165364,157714,133496] [-47622,-3898,-3898,0,-34529,-42179,-52531]) (.split 1 1617 (.split 2 2508 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 2 5 [154828,195995,195995,199893,165364,147362,147362] [-45065,-3898,-3898,0,-34529,-52531,-52531])) (.split 8 4158 (.assign 2 5 [145521,195995,195995,199893,165364,152319,152319] [-54372,-3898,-3898,0,-34529,-47574,-47574]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0]))))) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0]))) (.assign 3 9 [96683,96683,96683,145705,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-6747,0,0,-29290,-29290,-29290,-29290,-29290])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrlrrrrrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrrrr uBlrrrrllrrrrlrlrrlrrrrrrr = true := by decide

def uBlrrrrllrrrrlrlrrlrrrrrr : Tree := .split 7 3993 uBlrrrrllrrrrlrlrrlrrrrrrl uBlrrrrllrrrrlrlrrlrrrrrrr

theorem uBlrrrrllrrrrlrlrrlrrrrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrrr uBlrrrrllrrrrlrlrrlrrrrrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrrrrrl_edge,aBlrrrrllrrrrlrlrrlrrrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrrrrrl_ok,uBlrrrrllrrrrlrlrrlrrrrrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrrrr : Tree := .split 8 3993 uBlrrrrllrrrrlrlrrlrrrrrl uBlrrrrllrrrrlrlrrlrrrrrr

theorem uBlrrrrllrrrrlrlrrlrrrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrrrr uBlrrrrllrrrrlrlrrlrrrrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrrrrl_edge,aBlrrrrllrrrrlrlrrlrrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrrrrl_ok,uBlrrrrllrrrrlrlrrlrrrrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrrr : Tree := .split 3 3003 uBlrrrrllrrrrlrlrrlrrrrl uBlrrrrllrrrrlrlrrlrrrrr

theorem uBlrrrrllrrrrlrlrrlrrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrrr uBlrrrrllrrrrlrlrrlrrrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrrrl_edge,aBlrrrrllrrrrlrlrrlrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrrrl_ok,uBlrrrrllrrrrlrlrrlrrrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrrr : Tree := .split 4 3003 uBlrrrrllrrrrlrlrrlrrrl uBlrrrrllrrrrlrlrrlrrrr

theorem uBlrrrrllrrrrlrlrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrrlrrr uBlrrrrllrrrrlrlrrlrrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrrl_edge,aBlrrrrllrrrrlrlrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrrl_ok,uBlrrrrllrrrrlrlrrlrrrr_ok⟩

def uBlrrrrllrrrrlrlrrlrr : Tree := .split 0 1419 uBlrrrrllrrrrlrlrrlrrl uBlrrrrllrrrrlrlrrlrrr

theorem uBlrrrrllrrrrlrlrrlrr_ok : check table5 aBlrrrrllrrrrlrlrrlrr uBlrrrrllrrrrlrlrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrrl_edge,aBlrrrrllrrrrlrlrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrrl_ok,uBlrrrrllrrrrlrlrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrrlr : Tree := .split 5 3003 uBlrrrrllrrrrlrlrrlrl uBlrrrrllrrrrlrlrrlrr

theorem uBlrrrrllrrrrlrlrrlr_ok : check table5 aBlrrrrllrrrrlrlrrlr uBlrrrrllrrrrlrlrrlr = true := by
  rw [uBlrrrrllrrrrlrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrlrl_edge,aBlrrrrllrrrrlrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrlrl_ok,uBlrrrrllrrrrlrlrrlrr_ok⟩

def uBlrrrrllrrrrlrlrrl : Tree := .split 1 1419 uBlrrrrllrrrrlrlrrll uBlrrrrllrrrrlrlrrlr

theorem uBlrrrrllrrrrlrlrrl_ok : check table5 aBlrrrrllrrrrlrlrrl uBlrrrrllrrrrlrlrrl = true := by
  rw [uBlrrrrllrrrrlrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrll_edge,aBlrrrrllrrrrlrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrll_ok,uBlrrrrllrrrrlrlrrlr_ok⟩

def aBlrrrrllrrrrlrlrrr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrr_edge : goRight aBlrrrrllrrrrlrlrr 6 3993 = aBlrrrrllrrrrlrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,2607,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrl_edge : goLeft aBlrrrrllrrrrlrlrrr 1 1419 = aBlrrrrllrrrrlrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrl : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrl_ok : check table5 aBlrrrrllrrrrlrlrrrl uBlrrrrllrrrrlrlrrrl = true := by decide

def aBlrrrrllrrrrlrlrrrr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,2607,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrr_edge : goRight aBlrrrrllrrrrlrlrrr 1 1419 = aBlrrrrllrrrrlrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrrrl : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,2607,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3003,3003,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrl_edge : goLeft aBlrrrrllrrrrlrlrrrr 5 3003 = aBlrrrrllrrrrlrlrrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrrl : Tree := .assign 1 3 [202874,239587,227854,227854,227854] [-36713,0,-11733,-11733,-11733]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrrl_ok : check table5 aBlrrrrllrrrrlrlrrrrl uBlrrrrllrrrrlrlrrrrl = true := by decide

def aBlrrrrllrrrrlrlrrrrr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrr_edge : goRight aBlrrrrllrrrrlrlrrrr 5 3003 = aBlrrrrllrrrrlrlrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrrrrl : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrl_edge : goLeft aBlrrrrllrrrrlrlrrrrr 0 1419 = aBlrrrrllrrrrlrlrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrrrrll : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2409,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrll_edge : goLeft aBlrrrrllrrrrlrlrrrrrl 2 2409 = aBlrrrrllrrrrlrlrrrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrrrll : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrrrll_ok : check table5 aBlrrrrllrrrrlrlrrrrrll uBlrrrrllrrrrlrlrrrrrll = true := by decide

def aBlrrrrllrrrrlrlrrrrrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlr_edge : goRight aBlrrrrllrrrrlrlrrrrrl 2 2409 = aBlrrrrllrrrrlrlrrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrrrrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3003,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlrl_edge : goLeft aBlrrrrllrrrrlrlrrrrrlr 4 3003 = aBlrrrrllrrrrlrlrrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrrrlrl : Tree := .split 4 2805 (.assign 0 3 [204913,274716,279242,239899,239899] [-74329,-4526,0,-39343,-39343]) (.split 0 1221 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.assign 1 3 [198078,239587,227854,227854,188626] [-15670,0,-11733,-11733,-25122]) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0]))) (.split 1 1617 (.split 5 3201 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 4 [171934,202874,239587,227854,227854,158633] [-52913,-36713,0,-11733,-11733,-66214])) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0])) (.assign 0 3 [217640,277435,293105,227854,227854] [-75465,-15670,0,-65251,-65251])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrrrlrl_ok : check table5 aBlrrrrllrrrrlrlrrrrrlrl uBlrrrrllrrrrlrlrrrrrlrl = true := by decide

def aBlrrrrllrrrrlrlrrrrrlrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlrr_edge : goRight aBlrrrrllrrrrlrlrrrrrlr 4 3003 = aBlrrrrllrrrrlrlrrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrrrrlrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlrrl_edge : goLeft aBlrrrrllrrrrlrlrrrrrlrr 4 3201 = aBlrrrrllrrrrlrlrrrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrrrrlrrll : Box := ⟨fun i => (#[1000,1419,2409,2607,3003,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,2904,3201,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlrrll_edge : goLeft aBlrrrrllrrrrlrlrrrrrlrrl 3 2904 = aBlrrrrllrrrrlrlrrrrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrrrlrrll : Tree := .split 5 3201 (.split 0 1221 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.assign 1 3 [196707,238216,234042,214465,214465] [-41509,0,-4174,-23751,-23751])) (.split 1 1617 (.split 3 2739 (.assign 0 2 [262834,274716,274716,241640] [-9901,0,0,-31095]) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 1 [456146,460088,274716] [-3942,0,-185372]))) (.assign 1 3 [196707,238216,234042,214465,214465] [-41509,0,-4174,-23751,-23751]))) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrrrlrrll_ok : check table5 aBlrrrrllrrrrlrlrrrrrlrrll uBlrrrrllrrrrlrlrrrrrlrrll = true := by decide

def aBlrrrrllrrrrlrlrrrrrlrrlr : Box := ⟨fun i => (#[1000,1419,2409,2904,3003,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlrrlr_edge : goRight aBlrrrrllrrrrlrlrrrrrlrrl 3 2904 = aBlrrrrllrrrrlrlrrrrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrlrrrrrlrrlrl : Box := ⟨fun i => (#[1000,1419,2409,2904,3003,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3399,4092,4092,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlrrlrl_edge : goLeft aBlrrrrllrrrrlrlrrrrrlrrlr 8 4092 = aBlrrrrllrrrrlrlrrrrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrrrlrrlrl : Tree := .assign 2 5 [151368,191224,195092,195092,153816,153816,153816] [-43724,-3868,0,0,-41276,-41276,-41276]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrrrlrrlrl_ok : check table5 aBlrrrrllrrrrlrlrrrrrlrrlrl uBlrrrrllrrrrlrlrrrrrlrrlrl = true := by decide

def aBlrrrrllrrrrlrlrrrrrlrrlrr : Box := ⟨fun i => (#[1000,1419,2409,2904,3003,3003,3993,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlrrlrr_edge : goRight aBlrrrrllrrrrlrlrrrrrlrrlr 8 4092 = aBlrrrrllrrrrlrlrrrrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrrrlrrlrr : Tree := .split 0 1221 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.split 6 4092 (.split 3 3036 (.split 7 4092 (.split 0 1122 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [203087,233030,225718,214465,214465] [-29943,0,-7312,-18565,-18565])) (.split 1 1716 (.assign 0 1 [466694,488678,278179] [-21984,0,-210499]) (.assign 1 3 [203087,233030,225718,214465,214465] [-29943,0,-7312,-18565,-18565]))) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.assign 2 5 [159645,202266,202266,202266,154912,144918,144918] [-42621,0,0,0,-47354,-57348,-57348]))) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))) (.split 5 3201 (.split 1 1617 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 1 [456146,460088,274716] [-3942,0,-185372])) (.split 6 4092 (.split 3 3036 (.split 7 4092 (.split 5 3102 (.assign 0 4 [126256,207896,227556,225718,213023,213023] [-101300,-19660,0,-1838,-14533,-14533]) (.split 8 4158 (.assign 2 5 [152402,198398,202266,205290,156840,156840,144695] [-46748,-6892,-3024,0,-48450,-48450,-54455]) (.assign 6 6 [123162,123162,126893,127850,127850,127850,127850,127850] [-4688,-4688,-957,0,0,0,0,0]))) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.split 8 4158 (.assign 2 5 [150511,202266,202266,202266,154912,149702,149702] [-51755,0,0,0,-47354,-52564,-52564]) (.assign 6 6 [123162,123162,126893,127850,127850,127850,127850,127850] [-4688,-4688,-957,0,0,0,0,0]))) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrrrlrrlrr_ok : check table5 aBlrrrrllrrrrlrlrrrrrlrrlrr uBlrrrrllrrrrlrlrrrrrlrrlrr = true := by decide

def uBlrrrrllrrrrlrlrrrrrlrrlr : Tree := .split 8 4092 uBlrrrrllrrrrlrlrrrrrlrrlrl uBlrrrrllrrrrlrlrrrrrlrrlrr

theorem uBlrrrrllrrrrlrlrrrrrlrrlr_ok : check table5 aBlrrrrllrrrrlrlrrrrrlrrlr uBlrrrrllrrrrlrlrrrrrlrrlr = true := by
  rw [uBlrrrrllrrrrlrlrrrrrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrrrrlrrlrl_edge,aBlrrrrllrrrrlrlrrrrrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrrrrlrrlrl_ok,uBlrrrrllrrrrlrlrrrrrlrrlrr_ok⟩

def uBlrrrrllrrrrlrlrrrrrlrrl : Tree := .split 3 2904 uBlrrrrllrrrrlrlrrrrrlrrll uBlrrrrllrrrrlrlrrrrrlrrlr

theorem uBlrrrrllrrrrlrlrrrrrlrrl_ok : check table5 aBlrrrrllrrrrlrlrrrrrlrrl uBlrrrrllrrrrlrlrrrrrlrrl = true := by
  rw [uBlrrrrllrrrrlrlrrrrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrrrrlrrll_edge,aBlrrrrllrrrrlrlrrrrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrrrrlrrll_ok,uBlrrrrllrrrrlrlrrrrrlrrlr_ok⟩

def aBlrrrrllrrrrlrlrrrrrlrrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3201,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrlrrr_edge : goRight aBlrrrrllrrrrlrlrrrrrlrr 4 3201 = aBlrrrrllrrrrlrlrrrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrrrlrrr : Tree := .assign 4 8 [67393,67393,123162,123162,123162,123162,123162,123162,123162,123162] [-55769,-55769,0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrrrlrrr_ok : check table5 aBlrrrrllrrrrlrlrrrrrlrrr uBlrrrrllrrrrlrlrrrrrlrrr = true := by decide

def uBlrrrrllrrrrlrlrrrrrlrr : Tree := .split 4 3201 uBlrrrrllrrrrlrlrrrrrlrrl uBlrrrrllrrrrlrlrrrrrlrrr

theorem uBlrrrrllrrrrlrlrrrrrlrr_ok : check table5 aBlrrrrllrrrrlrlrrrrrlrr uBlrrrrllrrrrlrlrrrrrlrr = true := by
  rw [uBlrrrrllrrrrlrlrrrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrrrrlrrl_edge,aBlrrrrllrrrrlrlrrrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrrrrlrrl_ok,uBlrrrrllrrrrlrlrrrrrlrrr_ok⟩

def uBlrrrrllrrrrlrlrrrrrlr : Tree := .split 4 3003 uBlrrrrllrrrrlrlrrrrrlrl uBlrrrrllrrrrlrlrrrrrlrr

theorem uBlrrrrllrrrrlrlrrrrrlr_ok : check table5 aBlrrrrllrrrrlrlrrrrrlr uBlrrrrllrrrrlrlrrrrrlr = true := by
  rw [uBlrrrrllrrrrlrlrrrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrrrrlrl_edge,aBlrrrrllrrrrlrlrrrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrrrrlrl_ok,uBlrrrrllrrrrlrlrrrrrlrr_ok⟩

def uBlrrrrllrrrrlrlrrrrrl : Tree := .split 2 2409 uBlrrrrllrrrrlrlrrrrrll uBlrrrrllrrrrlrlrrrrrlr

theorem uBlrrrrllrrrrlrlrrrrrl_ok : check table5 aBlrrrrllrrrrlrlrrrrrl uBlrrrrllrrrrlrlrrrrrl = true := by
  rw [uBlrrrrllrrrrlrlrrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrrrrll_edge,aBlrrrrllrrrrlrlrrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrrrrll_ok,uBlrrrrllrrrrlrlrrrrrlr_ok⟩

def aBlrrrrllrrrrlrlrrrrrr : Box := ⟨fun i => (#[1419,1419,2211,2607,2607,3003,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrlrrrrrr_edge : goRight aBlrrrrllrrrrlrlrrrrr 0 1419 = aBlrrrrllrrrrlrlrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrlrrrrrr : Tree := .split 4 3003 (.assign 0 3 [274716,274716,311429,227854,227854] [-36713,-36713,0,-83575,-83575]) (.split 3 3003 (.split 5 3201 (.assign 0 4 [156510,156510,227854,227854,173373,173373] [-36713,-36713,0,0,-19850,-19850]) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0])) (.split 3 3201 (.split 5 3201 (.split 0 1617 (.split 2 2409 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 8 4092 (.assign 2 5 [158542,202266,202266,202266,153816,153816,153816] [-43724,0,0,0,-48450,-48450,-48450]) (.split 1 1617 (.split 1 1518 (.assign 0 1 [457696,457696,274716] [0,0,-182980]) (.assign 0 4 [148859,169831,226664,214465,214465,214465] [-77805,-56833,0,-12199,-12199,-12199])) (.assign 0 4 [148859,185155,226664,214465,214465,214465] [-77805,-41509,0,-12199,-12199,-12199])))) (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545])) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0])) (.assign 3 9 [96683,96683,96683,152452,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,0,0,0,-29290,-29290,-29290,-29290,-29290])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrlrrrrrr_ok : check table5 aBlrrrrllrrrrlrlrrrrrr uBlrrrrllrrrrlrlrrrrrr = true := by decide

def uBlrrrrllrrrrlrlrrrrr : Tree := .split 0 1419 uBlrrrrllrrrrlrlrrrrrl uBlrrrrllrrrrlrlrrrrrr

theorem uBlrrrrllrrrrlrlrrrrr_ok : check table5 aBlrrrrllrrrrlrlrrrrr uBlrrrrllrrrrlrlrrrrr = true := by
  rw [uBlrrrrllrrrrlrlrrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrrrrl_edge,aBlrrrrllrrrrlrlrrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrrrrl_ok,uBlrrrrllrrrrlrlrrrrrr_ok⟩

def uBlrrrrllrrrrlrlrrrr : Tree := .split 5 3003 uBlrrrrllrrrrlrlrrrrl uBlrrrrllrrrrlrlrrrrr

theorem uBlrrrrllrrrrlrlrrrr_ok : check table5 aBlrrrrllrrrrlrlrrrr uBlrrrrllrrrrlrlrrrr = true := by
  rw [uBlrrrrllrrrrlrlrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrrrl_edge,aBlrrrrllrrrrlrlrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrrrl_ok,uBlrrrrllrrrrlrlrrrrr_ok⟩

def uBlrrrrllrrrrlrlrrr : Tree := .split 1 1419 uBlrrrrllrrrrlrlrrrl uBlrrrrllrrrrlrlrrrr

theorem uBlrrrrllrrrrlrlrrr_ok : check table5 aBlrrrrllrrrrlrlrrr uBlrrrrllrrrrlrlrrr = true := by
  rw [uBlrrrrllrrrrlrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrrl_edge,aBlrrrrllrrrrlrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrrl_ok,uBlrrrrllrrrrlrlrrrr_ok⟩

def uBlrrrrllrrrrlrlrr : Tree := .split 6 3993 uBlrrrrllrrrrlrlrrl uBlrrrrllrrrrlrlrrr

theorem uBlrrrrllrrrrlrlrr_ok : check table5 aBlrrrrllrrrrlrlrr uBlrrrrllrrrrlrlrr = true := by
  rw [uBlrrrrllrrrrlrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrrl_edge,aBlrrrrllrrrrlrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrrl_ok,uBlrrrrllrrrrlrlrrr_ok⟩

def uBlrrrrllrrrrlrlr : Tree := .split 6 3795 uBlrrrrllrrrrlrlrl uBlrrrrllrrrrlrlrr

theorem uBlrrrrllrrrrlrlr_ok : check table5 aBlrrrrllrrrrlrlr uBlrrrrllrrrrlrlr = true := by
  rw [uBlrrrrllrrrrlrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrlrl_edge,aBlrrrrllrrrrlrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrlrl_ok,uBlrrrrllrrrrlrlrr_ok⟩

def uBlrrrrllrrrrlrl : Tree := .split 2 2211 uBlrrrrllrrrrlrll uBlrrrrllrrrrlrlr

theorem uBlrrrrllrrrrlrl_ok : check table5 aBlrrrrllrrrrlrl uBlrrrrllrrrrlrl = true := by
  rw [uBlrrrrllrrrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrll_edge,aBlrrrrllrrrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrlrll_ok,uBlrrrrllrrrrlrlr_ok⟩

def aBlrrrrllrrrrlrr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrr_edge : goRight aBlrrrrllrrrrlr 1 1815 = aBlrrrrllrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3003,3003,3003,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrl_edge : goLeft aBlrrrrllrrrrlrr 5 3003 = aBlrrrrllrrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrl : Tree := .assign 1 3 [231791,231791,223956,223956,223956] [0,0,-7835,-7835,-7835]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrl_ok : check table5 aBlrrrrllrrrrlrrl uBlrrrrllrrrrlrrl = true := by decide

def aBlrrrrllrrrrlrrr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrr_edge : goRight aBlrrrrllrrrrlrr 5 3003 = aBlrrrrllrrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrl_edge : goLeft aBlrrrrllrrrrlrrr 0 1815 = aBlrrrrllrrrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3003,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3201,3201,3201,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrll_edge : goLeft aBlrrrrllrrrrlrrrl 5 3201 = aBlrrrrllrrrrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrll : Tree := .split 6 3795 (.split 0 1419 (.split 2 2211 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.assign 1 4 [208318,208318,205292,205292,205292,105046] [0,0,-3026,-3026,-3026,-103272])) (.assign 1 3 [202916,221356,211811,211811,211811] [-18440,0,-9545,-9545,-9545])) (.assign 0 4 [136660,193371,193371,193371,193371,193371] [-56711,0,0,0,0,0])) (.split 0 1419 (.split 2 2211 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.assign 1 3 [208318,208318,205292,205292,205292] [0,0,-3026,-3026,-3026])) (.assign 1 3 [202916,221356,211811,211811,211811] [-18440,0,-9545,-9545,-9545])) (.assign 0 4 [136660,193371,193371,193371,193371,193371] [-56711,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrll_ok : check table5 aBlrrrrllrrrrlrrrll uBlrrrrllrrrrlrrrll = true := by decide

def aBlrrrrllrrrrlrrrlr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlr_edge : goRight aBlrrrrllrrrrlrrrl 5 3201 = aBlrrrrllrrrrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrl_edge : goLeft aBlrrrrllrrrrlrrrlr 6 3795 = aBlrrrrllrrrrlrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrll_edge : goLeft aBlrrrrllrrrrlrrrlrl 1 2211 = aBlrrrrllrrrrlrrrlrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlll_edge : goLeft aBlrrrrllrrrrlrrrlrll 0 1419 = aBlrrrrllrrrrlrrrlrlll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllll_edge : goLeft aBlrrrrllrrrrlrrrlrlll 2 2211 = aBlrrrrllrrrrlrrrlrllll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllll : Tree := .split 4 3003 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.assign 0 3 [227208,298775,298775,223956,223956] [-71567,0,0,-74819,-74819])) (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 3 3003 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 6 [110584,110584,179385,190108,190108,164649,117074,117074] [-42414,-42414,0,0,0,-14736,-35924,-35924])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 4 [192853,192853,206928,198518,198518,136310] [-14075,-14075,0,-8410,-8410,-70618])))) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 6 [103302,103302,190108,190108,190108,175372,127797,127797] [-53137,-53137,0,0,0,-14736,-28642,-28642])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 7 3993 (.split 3 3201 (.assign 1 4 [189427,189427,200076,195092,195092,132884] [-10649,-10649,0,-4984,-4984,-67192]) (.split 6 3597 (.assign 1 5 [162676,162676,190108,190108,190108,161945,80325] [-5665,-5665,0,0,0,-6396,-88016]) (.assign 3 9 [106718,106718,106718,145693,155740,162487,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-6747,0,-39325,-39325,-39325,-39325,-39325]))) (.split 3 3201 (.assign 1 4 [189427,189427,200076,195092,195092,132884] [-10649,-10649,0,-4984,-4984,-67192]) (.split 6 3597 (.assign 1 4 [184443,184443,190108,190108,190108,161945] [-5665,-5665,0,0,0,-28163]) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290])))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllll_ok : check table5 aBlrrrrllrrrrlrrrlrllll uBlrrrrllrrrrlrrrlrllll = true := by decide

def aBlrrrrllrrrrlrrrlrlllr : Box := ⟨fun i => (#[1000,1815,2211,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllr_edge : goRight aBlrrrrllrrrrlrrrlrlll 2 2211 = aBlrrrrllrrrrlrrrlrlllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrl : Box := ⟨fun i => (#[1000,1815,2211,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3003,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllr 4 3003 = aBlrrrrllrrrrlrrrlrlllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrl : Tree := .split 8 3993 (.assign 2 5 [152712,198518,198518,209846,175977,154789,154789] [-57134,-11328,-11328,0,-33869,-55057,-55057]) (.split 7 3993 (.split 0 1221 (.split 6 3597 (.assign 1 4 [156357,207210,216121,216121,189607,145225] [-31505,0,0,0,-17603,-42637]) (.split 1 2013 (.split 4 2805 (.assign 0 3 [199383,285470,273712,251657,251657] [-86087,0,-11758,-33813,-33813]) (.split 2 2409 (.split 3 2805 (.assign 1 3 [222895,254400,246140,231050,165196] [-7094,0,-8260,-23350,-64793]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [158641,187439,198518,202885,175977,154789,114523] [-28649,-11328,-4367,0,-26908,-43978,-72767]))) (.assign 1 4 [177066,207210,216121,216121,189607,116893] [-11847,0,0,0,-17603,-72020]))) (.assign 0 3 [196168,267735,271633,227854,227854] [-75465,-3898,0,-43779,-43779])) (.split 0 1221 (.split 6 3597 (.assign 1 4 [156357,207210,216121,216121,189607,145225] [-31505,0,0,0,-17603,-42637]) (.split 5 3300 (.assign 1 3 [215079,239587,227854,227854,180394] [-3898,0,-11733,-11733,-38583]) (.split 4 2805 (.assign 0 3 [193406,278349,267735,250513,250513] [-84943,0,-10614,-27836,-27836]) (.split 1 2013 (.split 3 2805 (.assign 1 3 [213458,244963,239899,227854,162000] [-3898,0,-5064,-17109,-55356]) (.split 7 4092 (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 2 5 [152247,198518,198518,202885,175977,149452,125234] [-39360,-4367,-4367,0,-26908,-53433,-66373])) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))) (.assign 1 4 [177066,207210,216121,216121,189607,116893] [-11847,0,0,0,-17603,-72020]))))) (.assign 0 3 [196168,267735,271633,227854,227854] [-75465,-3898,0,-43779,-43779])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrl uBlrrrrllrrrrlrrrlrlllrl = true := by decide

def aBlrrrrllrrrrlrrrlrlllrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrr_edge : goRight aBlrrrrllrrrrlrrrlrlllr 4 3003 = aBlrrrrllrrrrlrrrlrlllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrr 8 3993 = aBlrrrrllrrrrlrrrlrlllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrl : Tree := .assign 2 5 [126297,172103,190108,190713,175977,154789,154789] [-57134,-11328,-605,0,-14736,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrl uBlrrrrllrrrrlrrrlrlllrrl = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrr 8 3993 = aBlrrrrllrrrrlrrrlrlllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrr 3 3003 = aBlrrrrllrrrrlrrrlrlllrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrll : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrl 6 3597 = aBlrrrrllrrrrlrrrlrlllrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrll : Tree := .assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrll uBlrrrrllrrrrlrrrlrlllrrrll = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrlr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrl 6 3597 = aBlrrrrllrrrrlrrrlrlllrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrlrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrlr 7 3993 = aBlrrrrllrrrrlrrrlrlllrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrlrll : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrlrl 2 2409 = aBlrrrrllrrrrlrrrlrlllrrrlrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrlrlll : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2409,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrlll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrlrll 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrlrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrlll : Tree := .split 1 2013 (.split 4 3201 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.split 4 3201 (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329]) (.split 4 3300 (.split 3 2805 (.assign 1 4 [173007,203151,208474,206327,194930,122216] [-17170,-5323,0,-2147,-13544,-67961]) (.split 1 2112 (.split 8 4092 (.split 2 2310 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 2 5 [131799,182532,193356,192783,176550,159480,139981] [-45629,-4940,0,-573,-16806,-27992,-37447])) (.split 2 2310 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 1 4 [163939,204176,204176,203431,193528,120814] [-15768,0,0,-745,-10648,-58893]))) (.assign 1 5 [149751,172746,209166,203431,198518,144101,96526] [-21866,-8911,0,-5735,-10648,-37556,-75091]))) (.assign 4 8 [81005,81005,106368,116415,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,-6747,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrlll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrlll uBlrrrrllrrrrlrrrlrlllrrrlrlll = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrlrllr : Box := ⟨fun i => (#[1221,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrllr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrlrll 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrlrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrlrllrl : Box := ⟨fun i => (#[1221,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2013,2409,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrllrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrlrllr 1 2013 = aBlrrrrllrrrrlrrrlrlllrrrlrllrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrlrllrll : Box := ⟨fun i => (#[1221,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2013,2409,3003,3201,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrllrll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrlrllrl 4 3201 = aBlrrrrllrrrrlrrrlrlllrrrlrllrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrllrll : Tree := .split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 3 2805 (.assign 1 3 [225705,246140,246483,212154,181176] [-12004,-343,0,-34329,-56533]) (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [137433,188166,195092,195697,175977,158907,139408] [-45056,-4367,-605,0,-19720,-33626,-43081])) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.split 7 3894 (.split 3 2904 (.assign 1 5 [110882,188451,214778,210291,199579,151334,114413] [-61480,-6051,0,-4487,-15199,-43168,-57949]) (.assign 2 5 [116328,192836,195092,195697,175977,168520,99919] [-38018,-2140,-605,0,-19720,-26456,-54427])) (.split 2 2343 (.assign 0 1 [405455,382197,323365] [0,-23258,-82090]) (.split 6 3696 (.assign 2 5 [128894,189863,196789,195092,181707,156870,109744] [-38568,-2330,0,-1697,-15082,-35323,-57718]) (.split 3 2904 (.assign 1 3 [220141,242459,238761,213989,184237] [-11960,0,-3698,-28470,-47864]) (.assign 2 5 [124831,192064,195092,195697,175977,160578,113452] [-42276,-2140,-605,0,-19720,-33626,-53655])))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrllrll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrllrll uBlrrrrllrrrrlrrrlrlllrrrlrllrll = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrlrllrlr : Box := ⟨fun i => (#[1221,1815,2211,2607,3201,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2013,2409,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrllrlr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrlrllrl 4 3201 = aBlrrrrllrrrrlrrrlrlllrrrlrllrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrllrlr : Tree := .split 3 2805 (.assign 0 2 [261557,293671,293671,214026] [0,0,0,-47531]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [128551,179284,190108,190108,175977,158907,139408] [-45056,-4367,0,0,-14131,-24744,-34199])) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 7 3894 (.split 5 3300 (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046]) (.split 6 3696 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [112015,182259,190108,190108,180010,163986,95385] [-33484,-633,0,0,-10098,-18906,-50114])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0]))) (.split 5 3300 (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046]) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrllrlr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrllrlr uBlrrrrllrrrrlrrrlrlllrrrlrllrlr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrlrllrl : Tree := .split 4 3201 uBlrrrrllrrrrlrrrlrlllrrrlrllrll uBlrrrrllrrrrlrrrlrlllrrrlrllrlr

theorem uBlrrrrllrrrrlrrrlrlllrrrlrllrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrllrl uBlrrrrllrrrrlrrrlrlllrrrlrllrl = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrlrllrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrlrllrll_edge,aBlrrrrllrrrrlrrrlrlllrrrlrllrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrlrllrll_ok,uBlrrrrllrrrrlrrrlrlllrrrlrllrlr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrlrllrr : Box := ⟨fun i => (#[1221,2013,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrllrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrlrllr 1 2013 = aBlrrrrllrrrrlrrrlrlllrrrlrllrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrllrr : Tree := .split 4 3201 (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329]) (.split 4 3300 (.split 3 2805 (.assign 1 4 [173007,203151,208474,206327,194930,122216] [-17170,-5323,0,-2147,-13544,-67961]) (.split 1 2112 (.split 8 4092 (.split 3 2904 (.assign 1 3 [226914,238761,242862,205105,190904] [-13144,-4101,0,-37757,-49154]) (.assign 2 5 [108552,186430,193356,192783,176550,161151,135566] [-63496,-2713,0,-573,-16806,-27992,-36482])) (.split 2 2310 (.split 7 3894 (.assign 1 5 [132312,172746,209166,203431,198518,144101,116508] [-39055,-8911,0,-5735,-10648,-37556,-54859]) (.split 5 3300 (.assign 1 4 [178296,208440,210867,203431,203431,116516] [-11470,-2427,0,-7436,-7436,-73250]) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0]))) (.assign 1 4 [163939,204176,204176,203431,193528,120814] [-15768,0,0,-745,-10648,-58893]))) (.assign 1 5 [149751,172746,209166,203431,198518,144101,96526] [-21866,-8911,0,-5735,-10648,-37556,-75091]))) (.assign 4 8 [81005,81005,106368,116415,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,-6747,0,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrllrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrllrr uBlrrrrllrrrrlrrrlrlllrrrlrllrr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrlrllr : Tree := .split 1 2013 uBlrrrrllrrrrlrrrlrlllrrrlrllrl uBlrrrrllrrrrlrrrlrlllrrrlrllrr

theorem uBlrrrrllrrrrlrrrlrlllrrrlrllr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrllr uBlrrrrllrrrrlrrrlrlllrrrlrllr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrlrllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrlrllrl_edge,aBlrrrrllrrrrlrrrlrlllrrrlrllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrlrllrl_ok,uBlrrrrllrrrrlrrrlrlllrrrlrllrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrrlrll : Tree := .split 0 1221 uBlrrrrllrrrrlrrrlrlllrrrlrlll uBlrrrrllrrrrlrrrlrlllrrrlrllr

theorem uBlrrrrllrrrrlrrrlrlllrrrlrll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrll uBlrrrrllrrrrlrrrlrlllrrrlrll = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrlrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrlrlll_edge,aBlrrrrllrrrrlrrrlrlllrrrlrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrlrlll_ok,uBlrrrrllrrrrlrrrlrlllrrrlrllr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrlrlr : Box := ⟨fun i => (#[1000,1815,2409,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrlr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrlrl 2 2409 = aBlrrrrllrrrrlrrrlrlllrrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrlr : Tree := .assign 2 5 [143305,172103,190108,190713,175977,154789,114523] [-28649,-11328,-605,0,-14736,-28642,-57431]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrlr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrlr uBlrrrrllrrrrlrrrlrlllrrrlrlr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrlrl : Tree := .split 2 2409 uBlrrrrllrrrrlrrrlrlllrrrlrll uBlrrrrllrrrrlrrrlrlllrrrlrlr

theorem uBlrrrrllrrrrlrrrlrlllrrrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrl uBlrrrrllrrrrlrrrlrlllrrrlrl = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrlrll_edge,aBlrrrrllrrrrlrrrlrlllrrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrlrll_ok,uBlrrrrllrrrrlrrrlrlllrrrlrlr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrlrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrlr 7 3993 = aBlrrrrllrrrrlrrrlrlllrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrlrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3300,3300,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrlrr 5 3300 = aBlrrrrllrrrrlrrrlrlllrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrlrrll : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2607,3003,3300,3300,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrrll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrlrrl 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrrll : Tree := .split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 4 3135 (.assign 1 3 [211211,235719,227854,218729,191254] [-14758,0,-7865,-16990,-34715]) (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 2 2508 (.split 8 4092 (.assign 2 5 [148407,183400,195995,196067,176550,150025,150025] [-39933,-4940,-72,0,-19517,-38315,-38315]) (.split 3 2904 (.assign 1 3 [208025,237234,236634,205705,205705] [-29209,0,-600,-31529,-31529]) (.split 7 4092 (.assign 2 5 [135728,188263,195995,196067,176550,152661,128443] [-42569,-2713,-72,0,-19517,-38315,-49854]) (.split 4 3201 (.assign 2 5 [136052,188587,198852,198924,176550,141122,141122] [-55248,-2713,-72,0,-22374,-50178,-50178]) (.split 0 1122 (.split 4 3234 (.assign 1 3 [205629,234838,229707,211649,200257] [-23761,0,-5131,-23189,-29133]) (.assign 4 8 [72401,72401,106368,125581,125581,125581,125581,125581,125581,125581] [-53180,-53180,-19213,0,0,0,0,0,0,0])) (.split 4 3234 (.assign 1 3 [205629,234838,229707,211649,200257] [-23761,0,-5131,-23189,-29133]) (.assign 4 8 [72401,72401,106368,125581,125581,125581,125581,125581,125581,125581] [-53180,-53180,-19213,0,0,0,0,0,0,0]))))))) (.assign 2 5 [149618,179466,195995,196067,176550,137085,137085] [-34788,-4940,-72,0,-19517,-47321,-47321]))))) (.assign 1 4 [178296,208440,210867,203431,203431,116516] [-11470,-2427,0,-7436,-7436,-73250])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrrll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrrll uBlrrrrllrrrrlrrrlrlllrrrlrrll = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrlrrlr : Box := ⟨fun i => (#[1221,1815,2211,2607,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3300,3300,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrrlr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrlrrl 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrrlr : Tree := .split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 4 3135 (.assign 1 3 [211211,235719,227854,218729,191254] [-14758,0,-7865,-16990,-34715]) (.split 2 2409 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046])) (.split 2 2508 (.split 8 4092 (.assign 2 5 [148407,183400,195995,196067,176550,150025,150025] [-39933,-4940,-72,0,-19517,-38315,-38315]) (.split 3 2904 (.assign 1 3 [208025,237234,236634,205705,205705] [-29209,0,-600,-31529,-31529]) (.split 7 4092 (.assign 2 5 [135728,188263,195995,196067,176550,152661,128443] [-42569,-2713,-72,0,-19517,-38315,-49854]) (.split 4 3201 (.assign 2 5 [136052,188587,198852,198924,176550,141122,141122] [-55248,-2713,-72,0,-22374,-50178,-50178]) (.split 6 3696 (.assign 2 5 [131146,183681,195995,195995,181110,138664,138664] [-52790,-255,0,0,-14885,-45272,-45272]) (.split 7 4158 (.assign 2 5 [132659,185194,195995,195995,176550,146656,134583] [-48709,-2713,0,0,-19445,-41251,-46785]) (.assign 4 8 [67393,67393,111879,126893,126893,126893,126893,126893,126893,126893] [-59500,-59500,-15014,0,0,0,0,0,0,0]))))))) (.assign 2 5 [149618,179466,195995,196067,176550,137085,137085] [-34788,-4940,-72,0,-19517,-47321,-47321]))))) (.assign 1 4 [178296,208440,210867,203431,203431,116516] [-11470,-2427,0,-7436,-7436,-73250])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrrlr uBlrrrrllrrrrlrrrlrlllrrrlrrlr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrlrrl : Tree := .split 0 1221 uBlrrrrllrrrrlrrrlrlllrrrlrrll uBlrrrrllrrrrlrrrlrlllrrrlrrlr

theorem uBlrrrrllrrrrlrrrlrlllrrrlrrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrrl uBlrrrrllrrrrlrrrlrlllrrrlrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrlrrll_edge,aBlrrrrllrrrrlrrrlrlllrrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrlrrll_ok,uBlrrrrllrrrrlrrrlrlllrrrlrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrlrrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3300,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrlrr 5 3300 = aBlrrrrllrrrrlrrrlrlllrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrlrrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3300,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrlrrr 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrrrl : Tree := .split 4 3201 (.split 3 2805 (.split 1 2013 (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 8 4092 (.assign 2 5 [151368,172770,195092,195697,175977,142822,142822] [-32730,-11328,-605,0,-19720,-41276,-41276]) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0]))) (.assign 1 4 [176525,206669,212154,212154,189950,117236] [-12190,-343,0,0,-17062,-71479])) (.split 1 2013 (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 7 4092 (.assign 2 5 [140090,186361,195092,195697,175977,149452,125234] [-39360,-4367,-605,0,-19720,-41276,-54216]) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))) (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329]))) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrrrl uBlrrrrllrrrrlrrrlrlllrrrlrrrl = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrlrrrr : Box := ⟨fun i => (#[1221,1815,2211,2607,3003,3300,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrlrrrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrlrrr 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrlrrrr : Tree := .split 4 3201 (.split 3 2805 (.split 1 2013 (.split 2 2409 (.assign 0 2 [261557,293671,293671,214026] [0,0,0,-47531]) (.split 8 4092 (.assign 2 5 [151368,172770,195092,195697,175977,142822,142822] [-32730,-11328,-605,0,-19720,-41276,-41276]) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0]))) (.assign 1 4 [176525,206669,212154,212154,189950,117236] [-12190,-343,0,0,-17062,-71479])) (.split 1 2013 (.split 2 2409 (.split 7 4092 (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [135628,186361,195092,195697,175977,149452,149452] [-55100,-4367,-605,0,-19720,-41276,-41276])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0])) (.split 7 4092 (.assign 2 5 [140090,186361,195092,195697,175977,149452,125234] [-39360,-4367,-605,0,-19720,-41276,-54216]) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))) (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329]))) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrlrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrrrr uBlrrrrllrrrrlrrrlrlllrrrlrrrr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrlrrr : Tree := .split 0 1221 uBlrrrrllrrrrlrrrlrlllrrrlrrrl uBlrrrrllrrrrlrrrlrlllrrrlrrrr

theorem uBlrrrrllrrrrlrrrlrlllrrrlrrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrrr uBlrrrrllrrrrlrrrlrlllrrrlrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrlrrrl_edge,aBlrrrrllrrrrlrrrlrlllrrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrlrrrl_ok,uBlrrrrllrrrrlrrrlrlllrrrlrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrrlrr : Tree := .split 5 3300 uBlrrrrllrrrrlrrrlrlllrrrlrrl uBlrrrrllrrrrlrrrlrlllrrrlrrr

theorem uBlrrrrllrrrrlrrrlrlllrrrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlrr uBlrrrrllrrrrlrrrlrlllrrrlrr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrlrrl_edge,aBlrrrrllrrrrlrrrlrlllrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrlrrl_ok,uBlrrrrllrrrrlrrrlrlllrrrlrrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrrlr : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrlllrrrlrl uBlrrrrllrrrrlrrrlrlllrrrlrr

theorem uBlrrrrllrrrrlrrrlrlllrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrlr uBlrrrrllrrrrlrrrlrlllrrrlr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrlrl_edge,aBlrrrrllrrrrlrrrlrlllrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrlrl_ok,uBlrrrrllrrrrlrrrlrlllrrrlrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrrl : Tree := .split 6 3597 uBlrrrrllrrrrlrrrlrlllrrrll uBlrrrrllrrrrlrrrlrlllrrrlr

theorem uBlrrrrllrrrrlrrrlrlllrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrl uBlrrrrllrrrrlrrrlrlllrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrll_edge,aBlrrrrllrrrrlrrrlrlllrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrll_ok,uBlrrrrllrrrrlrrrlrlllrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrr : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrr 3 3003 = aBlrrrrllrrrrlrrrlrlllrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrl : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrr 2 2409 = aBlrrrrllrrrrlrrrlrlllrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrll : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrrl 7 3993 = aBlrrrrllrrrrlrrrlrlllrrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrlll : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrrll 8 4092 = aBlrrrrllrrrrlrrrlrlllrrrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrlll : Tree := .assign 2 5 [108362,190108,190108,190713,175977,162071,136486] [-64416,-605,-605,0,-14736,-28642,-36292]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrlll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlll uBlrrrrllrrrrlrrrlrlllrrrrlll = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrrllr : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrllr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrrll 8 4092 = aBlrrrrllrrrrlrrrlrlllrrrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrllrl : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrllrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrrllr 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrrllrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrllrll : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2310,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrllrll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrrllrl 2 2310 = aBlrrrrllrrrrlrrrlrlllrrrrllrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrllrll : Tree := .split 6 3597 (.split 1 2013 (.assign 0 1 [426270,398318,331240] [0,-27952,-95030]) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034])) (.split 1 2013 (.assign 0 1 [426270,398318,331240] [0,-27952,-95030]) (.split 4 3201 (.split 1 2112 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 1 5 [139089,162084,202266,202266,195092,140675,93100] [-18440,-5485,0,0,-7174,-26894,-64429])) (.split 1 2112 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 1 4 [176652,189607,190108,190108,190108,127900] [-5665,-501,0,0,0,-54417]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrllrll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrllrll uBlrrrrllrrrrlrrrlrlllrrrrllrll = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrrllrlr : Box := ⟨fun i => (#[1000,1815,2310,3003,3003,3201,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrllrlr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrrllrl 2 2310 = aBlrrrrllrrrrlrrrlrlllrrrrllrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrllrlr : Tree := .split 6 3597 (.assign 2 5 [108545,190108,190108,190108,183712,161466,109516] [-47615,0,0,0,-6396,-28642,-46644]) (.split 3 3201 (.split 4 3201 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 1 4 [160465,200702,202266,202266,193528,120814] [-15768,0,0,0,-7174,-55419])) (.split 4 3300 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 1 2112 (.split 0 1122 (.split 2 2343 (.split 7 3894 (.assign 1 5 [118023,171072,201161,198852,195092,146847,119254] [-41801,-1564,0,-2309,-6069,-25789,-40570]) (.split 5 3300 (.assign 1 4 [171388,211625,206667,203810,203810,116895] [-11849,0,-4958,-7815,-7815,-66342]) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0]))) (.assign 2 5 [117170,189458,193356,192783,176550,162644,115518] [-44342,-1178,0,-573,-16806,-27992,-45994])) (.split 2 2343 (.split 7 3894 (.assign 1 5 [118023,171072,201161,198852,195092,146847,119254] [-41801,-1564,0,-2309,-6069,-25789,-40570]) (.split 5 3300 (.assign 1 4 [171388,211625,206667,203810,203810,116895] [-11849,0,-4958,-7815,-7815,-66342]) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0]))) (.assign 2 5 [117170,189458,193356,192783,176550,162644,115518] [-44342,-1178,0,-573,-16806,-27992,-45994]))) (.assign 1 5 [131881,171072,201161,198852,195092,146847,99272] [-24612,-1564,0,-2309,-6069,-25789,-57221]))) (.assign 4 8 [81005,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-9166,0,0,0,0,0,0]))) (.assign 3 9 [106718,106718,106718,145693,155740,164906,125581,125581,125581,125581,125581] [-58188,-58188,-58188,-19213,-9166,0,-39325,-39325,-39325,-39325,-39325]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrllrlr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrllrlr uBlrrrrllrrrrlrrrlrlllrrrrllrlr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrrllrl : Tree := .split 2 2310 uBlrrrrllrrrrlrrrlrlllrrrrllrll uBlrrrrllrrrrlrrrlrlllrrrrllrlr

theorem uBlrrrrllrrrrlrrrlrlllrrrrllrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrllrl uBlrrrrllrrrrlrrrlrlllrrrrllrl = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrrllrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrllrll_edge,aBlrrrrllrrrrlrrrlrlllrrrrllrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrllrll_ok,uBlrrrrllrrrrlrrrlrlllrrrrllrlr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrrllrr : Box := ⟨fun i => (#[1221,1815,2211,3003,3003,3201,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrllrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrrllr 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrrllrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrllrr : Tree := .split 1 2013 (.split 6 3597 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 4 [157058,189607,190108,190108,190108,152960] [-20936,-501,0,0,0,-25034])) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.split 4 3201 (.split 2 2343 (.assign 0 1 [405455,382197,323365] [0,-23258,-82090]) (.assign 2 5 [122804,195092,195092,195697,175977,162071,114945] [-43769,-605,-605,0,-19720,-33626,-51628])) (.split 4 3300 (.split 3 3135 (.split 2 2343 (.assign 0 1 [405455,382197,323365] [0,-23258,-82090]) (.assign 2 5 [117170,189458,193356,192783,176550,162644,115518] [-44342,-1178,0,-573,-16806,-27992,-45994])) (.split 5 3300 (.assign 2 5 [108211,194984,195995,195995,176550,164425,112475] [-50574,-72,0,0,-19445,-30631,-46310]) (.assign 3 9 [94622,106718,120330,145693,155740,164906,125581,125581,125581,125581,125581] [-70284,-58188,-44576,-19213,-9166,0,-39325,-39325,-39325,-39325,-39325]))) (.assign 4 8 [81005,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-9166,0,0,0,0,0,0]))))) (.split 6 3597 (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034]) (.split 5 3300 (.assign 1 4 [175869,206013,201004,201004,201004,114089] [-9043,0,-5009,-5009,-5009,-70823]) (.split 4 3201 (.split 6 3696 (.assign 1 4 [173139,196781,202266,202266,189607,138778] [-11847,0,0,0,-7174,-46208]) (.split 7 3894 (.assign 1 5 [121650,162084,202266,202266,195092,140675,113082] [-35629,-5485,0,0,-7174,-26894,-44197]) (.assign 5 7 [81005,111879,120136,125581,127850,127850,127850,127850,127850] [-46845,-15971,-7714,-2269,0,0,0,0,0]))) (.split 6 3696 (.assign 1 4 [165965,189607,190108,190108,190108,139279] [-12348,-501,0,0,0,-39034]) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrllrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrllrr uBlrrrrllrrrrlrrrlrlllrrrrllrr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrrllr : Tree := .split 0 1221 uBlrrrrllrrrrlrrrlrlllrrrrllrl uBlrrrrllrrrrlrrrlrlllrrrrllrr

theorem uBlrrrrllrrrrlrrrlrlllrrrrllr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrllr uBlrrrrllrrrrlrrrlrlllrrrrllr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrllrl_edge,aBlrrrrllrrrrlrrrlrlllrrrrllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrllrl_ok,uBlrrrrllrrrrlrrrlrlllrrrrllrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrrrll : Tree := .split 8 4092 uBlrrrrllrrrrlrrrlrlllrrrrlll uBlrrrrllrrrrlrrrlrlllrrrrllr

theorem uBlrrrrllrrrrlrrrlrlllrrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrll uBlrrrrllrrrrlrrrlrlllrrrrll = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrlll_edge,aBlrrrrllrrrrlrrrlrlllrrrrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrlll_ok,uBlrrrrllrrrrlrrrlrlllrrrrllr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrrlr : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrrl 7 3993 = aBlrrrrllrrrrlrrrlrlllrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrlrl : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrrlr 6 3597 = aBlrrrrllrrrrlrrrlrlllrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrlrl : Tree := .split 0 1221 (.split 1 2013 (.split 4 3201 (.assign 1 4 [145928,196781,202266,202266,189607,145225] [-31505,0,0,0,-7174,-32208]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034])) (.split 1 2013 (.split 4 3201 (.assign 1 4 [145928,196781,202266,202266,189607,145225] [-31505,0,0,0,-7174,-32208]) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 4 [157058,189607,190108,190108,190108,152960] [-20936,-501,0,0,0,-25034]))) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlrl uBlrrrrllrrrrlrrrlrlllrrrrlrl = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrrlrr : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrrlr 6 3597 = aBlrrrrllrrrrlrrrlrlllrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrlrrl : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlrrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrrlrr 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrlrrl : Tree := .split 3 3201 (.split 4 3201 (.split 1 2013 (.split 8 4092 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.split 8 4092 (.split 3 3102 (.split 0 1122 (.split 3 3036 (.assign 1 4 [171524,201668,207153,207153,189607,116893] [-11847,0,0,0,-12061,-66478]) (.assign 2 5 [112250,195092,195092,195325,175977,155145,155145] [-83075,-233,-233,0,-19348,-40180,-40180])) (.split 3 3036 (.assign 1 4 [171524,201668,207153,207153,189607,116893] [-11847,0,0,0,-12061,-66478]) (.assign 2 5 [112250,195092,195092,195325,175977,155145,155145] [-83075,-233,-233,0,-19348,-40180,-40180]))) (.assign 2 5 [110640,195410,195410,195092,176295,156840,156840] [-84770,0,0,-318,-19115,-38570,-38570])) (.split 5 3300 (.assign 1 4 [176426,206570,204418,204418,201004,114089] [-9043,0,-2152,-2152,-5566,-71380]) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])))) (.split 4 3300 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 5 3300 (.assign 1 4 [175869,206013,203861,201004,201004,114089] [-9043,0,-2152,-5009,-5009,-70823]) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 4 8 [81005,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrlrrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlrrl uBlrrrrllrrrrlrrrlrlllrrrrlrrl = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrrlrrr : Box := ⟨fun i => (#[1221,1815,2211,3003,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlrrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrrlrr 0 1221 = aBlrrrrllrrrrlrrrlrlllrrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrlrrrl : Box := ⟨fun i => (#[1221,1815,2211,3003,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3201,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrrlrrr 3 3201 = aBlrrrrllrrrrlrrrlrlllrrrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrlllrrrrlrrrll : Box := ⟨fun i => (#[1221,1815,2211,3003,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3201,3201,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrlllrrrrlrrrl 4 3201 = aBlrrrrllrrrrlrrrlrlllrrrrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrlrrrll : Tree := .split 1 2013 (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [135628,195092,195092,195697,175977,154421,154421] [-60069,-605,-605,0,-19720,-41276,-41276])) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 7 4092 (.split 5 3300 (.split 6 3696 (.assign 1 4 [165198,206570,204418,204418,201004,124984] [-15783,0,-2152,-2152,-5566,-55997]) (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.assign 1 3 [208017,221356,211811,211811,197447] [-9782,0,-9545,-9545,-20352]))) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])) (.split 5 3300 (.split 6 3696 (.assign 1 4 [165198,206570,204418,204418,201004,124984] [-15783,0,-2152,-2152,-5566,-55997]) (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.assign 1 3 [208017,221356,211811,211811,197447] [-9782,0,-9545,-9545,-20352]))) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))))) (.split 8 4092 (.split 3 3102 (.split 6 3696 (.assign 2 5 [115043,196789,196789,195092,181707,153816,153816] [-81746,0,0,-1697,-15082,-42973,-42973]) (.split 5 3300 (.assign 2 5 [117106,198852,198852,200030,176550,154994,154994] [-82924,-1178,-1178,0,-23480,-45036,-45036]) (.assign 5 7 [81005,111879,123162,123162,127850,127850,127850,127850,127850] [-46845,-15971,-4688,-4688,0,0,0,0,0]))) (.assign 2 5 [110640,195410,195410,195092,176295,156840,156840] [-84770,0,0,-318,-19115,-38570,-38570])) (.split 5 3300 (.assign 1 4 [176426,206570,204418,204418,201004,114089] [-9043,0,-2152,-2152,-5566,-71380]) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrlrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlrrrll uBlrrrrllrrrrlrrrlrlllrrrrlrrrll = true := by decide

def aBlrrrrllrrrrlrrrlrlllrrrrlrrrlr : Box := ⟨fun i => (#[1221,1815,2211,3003,3201,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3201,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrrlrrrl 4 3201 = aBlrrrrllrrrrlrrrlrlllrrrrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrlrrrlr : Tree := .split 4 3300 (.split 1 2013 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [128576,188040,193356,192783,176550,154994,154994] [-60642,-1178,0,-573,-16806,-34224,-34224])) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.split 7 4092 (.split 2 2343 (.assign 0 1 [405455,382197,323365] [0,-23258,-82090]) (.split 6 3696 (.assign 2 5 [116279,188567,193883,192783,181110,153816,124859] [-53683,0,0,-1100,-12773,-34751,-45103]) (.split 5 3300 (.split 3 3102 (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.assign 1 3 [209316,226187,222988,204536,204536] [-16871,0,-3199,-21651,-21651])) (.assign 2 5 [117361,193703,195995,195995,176550,157095,128138] [-56962,-255,0,0,-19445,-36863,-46185])) (.assign 4 8 [67393,81005,111879,123162,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-2419,0,0,0,0,0,0])))) (.split 6 3696 (.assign 1 4 [150086,199597,199597,198852,193528,133557] [-24356,0,0,-745,-6069,-40885]) (.split 5 3300 (.split 5 3234 (.assign 1 3 [207698,222794,213583,210378,210378] [-15096,0,-9211,-12416,-12416]) (.assign 4 8 [67393,72401,111879,125581,125581,125581,125581,125581,125581,125581] [-58188,-53180,-13702,0,0,0,0,0,0,0])) (.assign 4 8 [67393,81005,111879,125581,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,0,0,0,0,0,0,0]))))))) (.split 5 3300 (.assign 1 4 [175869,206013,203861,201004,201004,114089] [-9043,0,-2152,-5009,-5009,-70823]) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 4 8 [81005,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,0,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrlrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlrrrlr uBlrrrrllrrrrlrrrlrlllrrrrlrrrlr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrrlrrrl : Tree := .split 4 3201 uBlrrrrllrrrrlrrrlrlllrrrrlrrrll uBlrrrrllrrrrlrrrlrlllrrrrlrrrlr

theorem uBlrrrrllrrrrlrrrlrlllrrrrlrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlrrrl uBlrrrrllrrrrlrrrlrlllrrrrlrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrrlrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrlrrrll_edge,aBlrrrrllrrrrlrrrlrlllrrrrlrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrlrrrll_ok,uBlrrrrllrrrrlrrrlrlllrrrrlrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrrlrrrr : Box := ⟨fun i => (#[1221,1815,2211,3201,3201,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrlrrrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrrlrrr 3 3201 = aBlrrrrllrrrrlrrrlrlllrrrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrlrrrr : Tree := .assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrlrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlrrrr uBlrrrrllrrrrlrrrlrlllrrrrlrrrr = true := by decide

def uBlrrrrllrrrrlrrrlrlllrrrrlrrr : Tree := .split 3 3201 uBlrrrrllrrrrlrrrlrlllrrrrlrrrl uBlrrrrllrrrrlrrrlrlllrrrrlrrrr

theorem uBlrrrrllrrrrlrrrlrlllrrrrlrrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlrrr uBlrrrrllrrrrlrrrlrlllrrrrlrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrlrrrl_edge,aBlrrrrllrrrrlrrrlrlllrrrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrlrrrl_ok,uBlrrrrllrrrrlrrrlrlllrrrrlrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrrrlrr : Tree := .split 0 1221 uBlrrrrllrrrrlrrrlrlllrrrrlrrl uBlrrrrllrrrrlrrrlrlllrrrrlrrr

theorem uBlrrrrllrrrrlrrrlrlllrrrrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlrr uBlrrrrllrrrrlrrrlrlllrrrrlrr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrlrrl_edge,aBlrrrrllrrrrlrrrlrlllrrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrlrrl_ok,uBlrrrrllrrrrlrrrlrlllrrrrlrrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrrrlr : Tree := .split 6 3597 uBlrrrrllrrrrlrrrlrlllrrrrlrl uBlrrrrllrrrrlrrrlrlllrrrrlrr

theorem uBlrrrrllrrrrlrrrlrlllrrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrlr uBlrrrrllrrrrlrrrlrlllrrrrlr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrlrl_edge,aBlrrrrllrrrrlrrrlrlllrrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrlrl_ok,uBlrrrrllrrrrlrrrlrlllrrrrlrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrrrl : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrlllrrrrll uBlrrrrllrrrrlrrrlrlllrrrrlr

theorem uBlrrrrllrrrrlrrrlrlllrrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrl uBlrrrrllrrrrlrrrlrlllrrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrll_edge,aBlrrrrllrrrrlrrrlrlllrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrll_ok,uBlrrrrllrrrrlrrrlrlllrrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrlllrrrrr : Box := ⟨fun i => (#[1000,1815,2409,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlllrrrrr_edge : goRight aBlrrrrllrrrrlrrrlrlllrrrr 2 2409 = aBlrrrrllrrrrlrrrlrlllrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlllrrrrr : Tree := .assign 2 5 [132518,190108,190108,190713,175977,144069,144069] [-58195,-605,-605,0,-14736,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlllrrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrrr uBlrrrrllrrrrlrrrlrlllrrrrr = true := by decide
#print axioms A023393M5.uBlrrrrllrrrrlrrrlrlllrrrrr_ok

def uBlrrrrllrrrrlrrrlrlllrrrr : Tree := .split 2 2409 uBlrrrrllrrrrlrrrlrlllrrrrl uBlrrrrllrrrrlrrrlrlllrrrrr

theorem uBlrrrrllrrrrlrrrlrlllrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrrr uBlrrrrllrrrrlrrrlrlllrrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrrl_edge,aBlrrrrllrrrrlrrrlrlllrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrrl_ok,uBlrrrrllrrrrlrrrlrlllrrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrrr : Tree := .split 3 3003 uBlrrrrllrrrrlrrrlrlllrrrl uBlrrrrllrrrrlrrrlrlllrrrr

theorem uBlrrrrllrrrrlrrrlrlllrrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrrr uBlrrrrllrrrrlrrrlrlllrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrrl_edge,aBlrrrrllrrrrlrrrlrlllrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrrl_ok,uBlrrrrllrrrrlrrrlrlllrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllrr : Tree := .split 8 3993 uBlrrrrllrrrrlrrrlrlllrrl uBlrrrrllrrrrlrrrlrlllrrr

theorem uBlrrrrllrrrrlrrrlrlllrr_ok : check table5 aBlrrrrllrrrrlrrrlrlllrr uBlrrrrllrrrrlrrrlrlllrr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrrl_edge,aBlrrrrllrrrrlrrrlrlllrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrrl_ok,uBlrrrrllrrrrlrrrlrlllrrr_ok⟩

def uBlrrrrllrrrrlrrrlrlllr : Tree := .split 4 3003 uBlrrrrllrrrrlrrrlrlllrl uBlrrrrllrrrrlrrrlrlllrr

theorem uBlrrrrllrrrrlrrrlrlllr_ok : check table5 aBlrrrrllrrrrlrrrlrlllr uBlrrrrllrrrrlrrrlrlllr = true := by
  rw [uBlrrrrllrrrrlrrrlrlllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlllrl_edge,aBlrrrrllrrrrlrrrlrlllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlllrl_ok,uBlrrrrllrrrrlrrrlrlllrr_ok⟩

def uBlrrrrllrrrrlrrrlrlll : Tree := .split 2 2211 uBlrrrrllrrrrlrrrlrllll uBlrrrrllrrrrlrrrlrlllr

theorem uBlrrrrllrrrrlrrrlrlll_ok : check table5 aBlrrrrllrrrrlrrrlrlll uBlrrrrllrrrrlrrrlrlll = true := by
  rw [uBlrrrrllrrrrlrrrlrlll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllll_edge,aBlrrrrllrrrrlrrrlrlllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllll_ok,uBlrrrrllrrrrlrrrlrlllr_ok⟩

def aBlrrrrllrrrrlrrrlrllr : Box := ⟨fun i => (#[1419,1815,1815,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllr_edge : goRight aBlrrrrllrrrrlrrrlrll 0 1419 = aBlrrrrllrrrrlrrrlrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrl : Box := ⟨fun i => (#[1419,1815,1815,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3003,3003,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrl_edge : goLeft aBlrrrrllrrrrlrrrlrllr 4 3003 = aBlrrrrllrrrrlrrrlrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrl : Tree := .assign 0 3 [234920,267735,267735,223956,223956] [-32815,0,0,-43779,-43779]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrl uBlrrrrllrrrrlrrrlrllrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrr : Box := ⟨fun i => (#[1419,1815,1815,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrr_edge : goRight aBlrrrrllrrrrlrrrlrllr 4 3003 = aBlrrrrllrrrrlrrrlrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrl : Box := ⟨fun i => (#[1419,1815,1815,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrr 3 3003 = aBlrrrrllrrrrlrrrlrllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrll : Box := ⟨fun i => (#[1419,1815,1815,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrll_edge : goLeft aBlrrrrllrrrrlrrrlrllrrl 0 1617 = aBlrrrrllrrrrlrrrlrllrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrlll : Box := ⟨fun i => (#[1419,1815,1815,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2211,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrlll_edge : goLeft aBlrrrrllrrrrlrrrlrllrrll 2 2211 = aBlrrrrllrrrrlrrrlrllrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrlll : Tree := .split 0 1518 (.split 8 3993 (.split 3 2805 (.assign 0 2 [283635,298775,298775,235373] [0,0,0,-48262]) (.split 6 3597 (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.assign 1 4 [186170,186170,206928,198518,198518,166466] [-20758,-20758,0,-8410,-8410,-40462])) (.split 4 3201 (.assign 0 3 [242064,298775,298775,223956,169475] [-32815,0,0,-74819,-105404]) (.split 2 2013 (.assign 0 2 [298134,330949,330949,191141] [0,0,0,-106993]) (.split 2 2112 (.assign 0 2 [281184,313999,313999,191141] [0,0,0,-90043]) (.assign 2 5 [99404,179284,190108,190108,175977,158907,158907] [-84247,-4367,0,0,-14131,-24744,-24744])))))) (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.split 7 3993 (.split 1 2112 (.assign 0 1 [394396,358068,342197] [0,-36328,-52199]) (.assign 1 4 [192853,192853,206928,198518,198518,136310] [-14075,-14075,0,-8410,-8410,-70618])) (.split 1 2112 (.assign 0 1 [394396,358068,342197] [0,-36328,-52199]) (.assign 1 4 [192853,192853,206928,198518,198518,136310] [-14075,-14075,0,-8410,-8410,-70618]))))) (.assign 0 2 [277977,298775,298775,203158] [0,0,0,-74819])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrlll_ok : check table5 aBlrrrrllrrrrlrrrlrllrrlll uBlrrrrllrrrrlrrrlrllrrlll = true := by decide

def aBlrrrrllrrrrlrrrlrllrrllr : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllr_edge : goRight aBlrrrrllrrrrlrrrlrllrrll 2 2211 = aBlrrrrllrrrrlrrrlrllrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrllrl : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrllr 6 3597 = aBlrrrrllrrrrlrrrlrllrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrllrl : Tree := .assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrllrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllrl uBlrrrrllrrrrlrrrlrllrrllrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrllrr : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3201,3597,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrllr 6 3597 = aBlrrrrllrrrrlrrrlrllrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrllrrl : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3201,3597,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrllrr 8 3993 = aBlrrrrllrrrrlrrrlrllrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrllrrl : Tree := .assign 2 5 [126297,172103,190108,190713,175977,154789,154789] [-57134,-11328,-605,0,-14736,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrllrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllrrl uBlrrrrllrrrrlrrrlrllrrllrrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrllrrr : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrllrr 8 3993 = aBlrrrrllrrrrlrrrlrllrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrllrrrl : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3300,3300,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrllrrr 5 3300 = aBlrrrrllrrrrlrrrlrllrrllrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrllrrrl : Tree := .assign 0 4 [127229,203346,227854,227854,180394,180394] [-80015,-3898,0,0,-26850,-26850]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrllrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllrrrl uBlrrrrllrrrrlrrrlrllrrllrrrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrllrrrr : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3300,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllrrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrllrrr 5 3300 = aBlrrrrllrrrrlrrrlrllrrllrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrllrrrrl : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3300,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllrrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrllrrrr 7 3993 = aBlrrrrllrrrrlrrrlrllrrllrrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrllrrrrl : Tree := .split 2 2409 (.split 4 3201 (.assign 0 3 [227083,283794,290888,231050,176569] [-39909,-7094,0,-59838,-90423]) (.split 3 2805 (.assign 0 2 [273027,283794,283794,235373] [0,0,0,-37654]) (.split 1 2013 (.split 3 2904 (.assign 0 2 [269657,293671,293671,214081] [0,0,0,-55576]) (.split 8 4092 (.assign 2 5 [105304,183182,190108,190108,175977,160578,134993] [-62923,-2140,0,0,-14131,-24744,-33234]) (.split 4 3300 (.split 7 3894 (.split 4 3234 (.split 6 3696 (.split 1 1914 (.assign 0 3 [235768,298013,305107,231050,165552] [-39909,-7094,0,-74057,-110125]) (.assign 1 4 [160389,201761,206518,206518,189607,129636] [-20435,0,0,0,-12154,-51188])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])) (.assign 4 8 [72401,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-53180,-44576,-19213,-9166,0,0,0,0,0,0])) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0])) (.assign 4 8 [81005,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-9166,0,0,0,0,0,0])))) (.split 6 3696 (.assign 1 4 [174375,198017,206928,198518,198518,147689] [-20758,-8911,0,-8410,-8410,-47444]) (.split 8 4092 (.split 7 3894 (.assign 1 5 [130074,170508,206928,198518,198518,144101,116508] [-39055,-8911,0,-8410,-8410,-35318,-52621]) (.assign 4 8 [67393,81005,111879,120136,123162,123162,123162,123162,123162,123162] [-55769,-42157,-11283,-3026,0,0,0,0,0,0])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])))))) (.assign 2 5 [143305,172103,190108,190713,175977,154789,114523] [-28649,-11328,-605,0,-14736,-28642,-57431])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrllrrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllrrrrl uBlrrrrllrrrrlrrrlrllrrllrrrrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrllrrrrr : Box := ⟨fun i => (#[1419,1815,2211,2607,3003,3300,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1617,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrllrrrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrllrrrr 7 3993 = aBlrrrrllrrrrlrrrlrllrrllrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrllrrrrr : Tree := .split 3 2805 (.assign 0 2 [263209,267735,267735,235373] [0,0,0,-27836]) (.split 4 3201 (.split 1 2013 (.split 2 2409 (.assign 0 3 [236960,293671,300765,231050,176569] [-39909,-7094,0,-69715,-100300]) (.split 7 4092 (.assign 2 5 [140090,186361,195092,195697,175977,149452,125234] [-39360,-4367,-605,0,-19720,-41276,-54216]) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))) (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329])) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrllrrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllrrrrr uBlrrrrllrrrrlrrrlrllrrllrrrrr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrllrrrr : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrllrrllrrrrl uBlrrrrllrrrrlrrrlrllrrllrrrrr

theorem uBlrrrrllrrrrlrrrlrllrrllrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllrrrr uBlrrrrllrrrrlrrrlrllrrllrrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrllrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrllrrrrl_edge,aBlrrrrllrrrrlrrrlrllrrllrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrllrrrrl_ok,uBlrrrrllrrrrlrrrlrllrrllrrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrllrrr : Tree := .split 5 3300 uBlrrrrllrrrrlrrrlrllrrllrrrl uBlrrrrllrrrrlrrrlrllrrllrrrr

theorem uBlrrrrllrrrrlrrrlrllrrllrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllrrr uBlrrrrllrrrrlrrrlrllrrllrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrllrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrllrrrl_edge,aBlrrrrllrrrrlrrrlrllrrllrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrllrrrl_ok,uBlrrrrllrrrrlrrrlrllrrllrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrllrr : Tree := .split 8 3993 uBlrrrrllrrrrlrrrlrllrrllrrl uBlrrrrllrrrrlrrrlrllrrllrrr

theorem uBlrrrrllrrrrlrrrlrllrrllrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllrr uBlrrrrllrrrrlrrrlrllrrllrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrllrrl_edge,aBlrrrrllrrrrlrrrlrllrrllrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrllrrl_ok,uBlrrrrllrrrrlrrrlrllrrllrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrllr : Tree := .split 6 3597 uBlrrrrllrrrrlrrrlrllrrllrl uBlrrrrllrrrrlrrrlrllrrllrr

theorem uBlrrrrllrrrrlrrrlrllrrllr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrllr uBlrrrrllrrrrlrrrlrllrrllr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrllrl_edge,aBlrrrrllrrrrlrrrlrllrrllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrllrl_ok,uBlrrrrllrrrrlrrrlrllrrllrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrll : Tree := .split 2 2211 uBlrrrrllrrrrlrrrlrllrrlll uBlrrrrllrrrrlrrrlrllrrllr

theorem uBlrrrrllrrrrlrrrlrllrrll_ok : check table5 aBlrrrrllrrrrlrrrlrllrrll uBlrrrrllrrrrlrrrlrllrrll = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrlll_edge,aBlrrrrllrrrrlrrrlrllrrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrlll_ok,uBlrrrrllrrrrlrrrlrllrrllr_ok⟩

def aBlrrrrllrrrrlrrrlrllrrlr : Box := ⟨fun i => (#[1617,1815,1815,2607,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3003,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrlr_edge : goRight aBlrrrrllrrrrlrrrlrllrrl 0 1617 = aBlrrrrllrrrrlrrrlrllrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrlr : Tree := .assign 0 4 [189921,223956,223956,223956,158102,158102] [-34035,0,0,0,-65854,-65854]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrlr uBlrrrrllrrrrlrrrlrllrrlr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrl : Tree := .split 0 1617 uBlrrrrllrrrrlrrrlrllrrll uBlrrrrllrrrrlrrrlrllrrlr

theorem uBlrrrrllrrrrlrrrlrllrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrl uBlrrrrllrrrrlrrrlrllrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrll_edge,aBlrrrrllrrrrlrrrlrllrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrll_ok,uBlrrrrllrrrrlrrrlrllrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrllrrr : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrr 3 3003 = aBlrrrrllrrrrlrrrlrllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrl : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrr 8 3993 = aBlrrrrllrrrrlrrrlrllrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrl : Tree := .split 2 2211 (.split 2 2013 (.assign 0 1 [366175,348562,348562] [0,-17613,-17613]) (.split 6 3597 (.assign 3 4 [179814,179814,183712,183712,161466,161466] [0,0,0,0,-18348,-18348]) (.split 3 3201 (.split 4 3201 (.split 4 3102 (.assign 0 3 [255467,298775,307582,217915,217915] [-52115,-8807,0,-89667,-89667]) (.assign 3 4 [172881,175159,175977,175977,163744,163744] [-2278,0,0,0,-11415,-11415])) (.assign 3 4 [172881,176779,176779,175977,165364,165364] [-3898,0,0,-802,-11415,-11415])) (.assign 3 9 [112126,112126,112126,151101,161148,161148,116415,116415,116415,116415,116415] [-49022,-49022,-49022,-10047,0,0,-44733,-44733,-44733,-44733,-44733])))) (.assign 2 5 [126297,190108,190108,190713,175977,162071,162071] [-64416,-605,-605,0,-14736,-28642,-28642])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrl uBlrrrrllrrrrlrrrlrllrrrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrr : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrr 8 3993 = aBlrrrrllrrrrlrrrlrllrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrl : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrr 2 2211 = aBlrrrrllrrrrlrrrlrllrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrll : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2013,2013,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrl 2 2013 = aBlrrrrllrrrrlrrrlrllrrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrll : Tree := .assign 0 1 [366175,348562,348562] [0,-17613,-17613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrll uBlrrrrllrrrrlrrrlrllrrrrll = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrlr : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrl 2 2013 = aBlrrrrllrrrrlrrrlrllrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrlrl : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrlr 7 3993 = aBlrrrrllrrrrlrrrlrllrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrlrll : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2112,2112,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlrll_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrlrl 2 2112 = aBlrrrrllrrrrlrrrlrllrrrrlrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrlrll : Tree := .split 6 3597 (.split 1 1947 (.assign 0 1 [366205,356195,337070] [0,-10010,-29135]) (.assign 1 4 [169055,177760,190108,190108,190108,154834] [-17831,-12348,0,0,0,-32052])) (.split 0 1617 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.split 4 3201 (.assign 0 4 [162362,196397,208318,205292,205292,156403] [-32336,-11921,0,-3026,-3026,-38295]) (.split 5 3300 (.assign 0 4 [150281,176496,191961,191961,191961,191961] [-41680,-15465,0,0,0,0]) (.split 3 3201 (.split 1 1947 (.assign 0 2 [306645,327060,327060,172956] [0,0,0,-133689]) (.assign 0 4 [151599,199809,205292,205292,175540,175540] [-51473,-3263,0,0,-27532,-27532])) (.assign 3 9 [106718,106718,120330,145693,155740,162487,123162,123162,123162,123162,123162] [-55769,-55769,-42157,-16794,-6747,0,-39325,-39325,-39325,-39325,-39325])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrlrll_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlrll uBlrrrrllrrrrlrrrlrllrrrrlrll = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrlrlr : Box := ⟨fun i => (#[1419,1815,2112,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlrlr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrlrl 2 2112 = aBlrrrrllrrrrlrrrlrllrrrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrlrlrl : Box := ⟨fun i => (#[1419,1815,2112,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3597,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlrlrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrlrlr 6 3597 = aBlrrrrllrrrrlrrrlrllrrrrlrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrlrlrl : Tree := .split 1 2013 (.split 4 3201 (.assign 1 4 [149057,191617,202266,202266,184443,140061] [-26341,0,0,0,-7174,-35337]) (.split 1 1914 (.assign 0 1 [366258,360008,325490] [0,-6250,-40768]) (.assign 1 4 [160187,184443,190108,190108,190108,152960] [-20936,-5665,0,0,0,-28163]))) (.assign 1 4 [173871,184443,190108,190108,190108,158056] [-12348,-5665,0,0,0,-28163])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrlrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlrlrl uBlrrrrllrrrrlrrrlrllrrrrlrlrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrlrlrr : Box := ⟨fun i => (#[1419,1815,2112,3003,3003,3201,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlrlrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrlrlr 6 3597 = aBlrrrrllrrrrlrrrlrllrrrrlrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrlrlrr : Tree := .split 3 3201 (.split 4 3201 (.split 5 3300 (.assign 0 4 [124092,200209,215942,209104,209104,172823] [-72444,-15733,0,-6838,-6838,-23713]) (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [166174,200209,215942,209104,209104,160215] [-36148,-15733,0,-6838,-6838,-42107])) (.split 1 2112 (.split 0 1617 (.split 0 1518 (.assign 0 1 [394396,358068,342197] [0,-36328,-52199]) (.assign 0 4 [129960,212130,215942,209104,209104,147062] [-51472,-3812,0,-6838,-6838,-34370])) (.assign 0 4 [158437,212130,215942,209104,209104,160215] [-36148,-3812,0,-6838,-6838,-34370])) (.assign 1 4 [191617,191617,202266,202266,184443,122235] [0,0,0,0,-7174,-69382])))) (.split 4 3300 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [154440,188475,209104,209104,192229,166015] [-41948,-15733,0,0,-11979,-30373])) (.split 5 3300 (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979]) (.split 0 1617 (.split 6 3696 (.assign 1 4 [177200,190512,198852,198852,186170,135341] [-8410,-1727,0,0,-6069,-50269]) (.split 8 4092 (.split 7 3894 (.assign 3 4 [174542,179858,179858,175977,171202,156382] [-2566,0,0,-3881,-8656,-20726]) (.assign 4 8 [67393,81005,111879,120136,123162,123162,123162,123162,123162,123162] [-55769,-42157,-11283,-3026,0,0,0,0,0,0])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0]))) (.assign 0 4 [150247,203940,209104,209104,195773,169559] [-45492,-3812,0,0,-11979,-26180])))) (.assign 4 8 [81005,81005,106368,116415,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,-6747,0,0,0,0,0,0]))) (.assign 3 9 [106718,106718,106718,145693,155740,162487,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-6747,0,-39325,-39325,-39325,-39325,-39325])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrlrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlrlrr uBlrrrrllrrrrlrrrlrllrrrrlrlrr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrrrlrlr : Tree := .split 6 3597 uBlrrrrllrrrrlrrrlrllrrrrlrlrl uBlrrrrllrrrrlrrrlrllrrrrlrlrr

theorem uBlrrrrllrrrrlrrrlrllrrrrlrlr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlrlr uBlrrrrllrrrrlrrrlrllrrrrlrlr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrlrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrlrlrl_edge,aBlrrrrllrrrrlrrrlrllrrrrlrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrlrlrl_ok,uBlrrrrllrrrrlrrrlrllrrrrlrlrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrrrlrl : Tree := .split 2 2112 uBlrrrrllrrrrlrrrlrllrrrrlrll uBlrrrrllrrrrlrrrlrllrrrrlrlr

theorem uBlrrrrllrrrrlrrrlrllrrrrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlrl uBlrrrrllrrrrlrrrlrllrrrrlrl = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrlrll_edge,aBlrrrrllrrrrlrrrlrllrrrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrlrll_ok,uBlrrrrllrrrrlrrrlrllrrrrlrlr_ok⟩

def aBlrrrrllrrrrlrrrlrllrrrrlrr : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrlr 7 3993 = aBlrrrrllrrrrlrrrlrllrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrlrrl : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrlrr 6 3597 = aBlrrrrllrrrrlrrrlrllrrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrlrrl : Tree := .split 4 3201 (.split 2 2112 (.split 0 1617 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 5 [112197,188660,208318,205292,205292,170023,83213] [-45956,-11921,0,-3026,-3026,-30558,-74940])) (.assign 1 4 [149057,191617,202266,202266,184443,140061] [-26341,0,0,0,-7174,-35337])) (.split 1 2013 (.split 3 3201 (.split 1 1914 (.assign 0 1 [366258,360008,325490] [0,-6250,-40768]) (.assign 1 4 [169060,182744,200076,195092,195092,157944] [-25920,-17332,0,-4984,-4984,-37036])) (.split 5 3300 (.assign 1 4 [159973,191961,195995,195995,195995,133219] [-19499,-4034,0,0,0,-46253]) (.assign 3 9 [96683,96683,110295,120680,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-42157,-31772,0,0,-29290,-29290,-29290,-29290,-29290]))) (.assign 1 4 [177760,177760,190108,190108,190108,158056] [-12348,-12348,0,0,0,-32052]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrlrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlrrl uBlrrrrllrrrrlrrrlrllrrrrlrrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrlrrr : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrlrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrlrr 6 3597 = aBlrrrrllrrrrlrrrlrllrrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrlrrr : Tree := .split 4 3201 (.split 0 1617 (.split 1 2013 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 5 3300 (.assign 0 4 [116736,208318,208318,205292,205292,169011] [-68632,0,0,-3026,-3026,-16357]) (.split 8 4092 (.split 6 3696 (.assign 1 4 [184934,184934,202266,202266,177760,126931] [0,0,0,0,-7174,-58003]) (.assign 5 7 [81005,111879,123162,123162,127850,127850,127850,127850,127850] [-46845,-15971,-4688,-4688,0,0,0,0,0])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])))) (.assign 0 4 [162362,196397,208318,205292,205292,156403] [-32336,-11921,0,-3026,-3026,-38295])) (.split 3 3201 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 8 4092 (.split 0 1716 (.assign 0 1 [375886,357157,331423] [0,-18729,-44463]) (.assign 0 4 [171158,185634,205292,205292,170023,170023] [-26397,-11921,0,0,-27532,-27532])) (.split 0 1716 (.assign 0 1 [375886,357157,331423] [0,-18729,-44463]) (.assign 0 4 [171158,185634,205292,205292,170023,170023] [-26397,-11921,0,0,-27532,-27532])))) (.split 5 3300 (.split 0 1617 (.split 2 2112 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979])) (.assign 0 4 [163612,205292,205292,205292,191961,191961] [-41680,0,0,0,-13331,-13331])) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrlrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlrrr uBlrrrrllrrrrlrrrlrllrrrrlrrr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrrrlrr : Tree := .split 6 3597 uBlrrrrllrrrrlrrrlrllrrrrlrrl uBlrrrrllrrrrlrrrlrllrrrrlrrr

theorem uBlrrrrllrrrrlrrrlrllrrrrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlrr uBlrrrrllrrrrlrrrlrllrrrrlrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrlrrl_edge,aBlrrrrllrrrrlrrrlrllrrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrlrrl_ok,uBlrrrrllrrrrlrrrlrllrrrrlrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrrrlr : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrllrrrrlrl uBlrrrrllrrrrlrrrlrllrrrrlrr

theorem uBlrrrrllrrrrlrrrlrllrrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrlr uBlrrrrllrrrrlrrrlrllrrrrlr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrlrl_edge,aBlrrrrllrrrrlrrrlrllrrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrlrl_ok,uBlrrrrllrrrrlrrrlrllrrrrlrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrrrl : Tree := .split 2 2013 uBlrrrrllrrrrlrrrlrllrrrrll uBlrrrrllrrrrlrrrlrllrrrrlr

theorem uBlrrrrllrrrrlrrrlrllrrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrl uBlrrrrllrrrrlrrrlrllrrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrll_edge,aBlrrrrllrrrrlrrrlrllrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrll_ok,uBlrrrrllrrrrlrrrlrllrrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrllrrrrr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrr 2 2211 = aBlrrrrllrrrrlrrrlrllrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrl : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrr 2 2409 = aBlrrrrllrrrrlrrrlrllrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrll : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrrl 7 3993 = aBlrrrrllrrrrlrrrlrllrrrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrlll : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrlll_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrrll 8 4092 = aBlrrrrllrrrrlrrrlrllrrrrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrlll : Tree := .assign 2 5 [108362,190108,190108,190713,175977,162071,136486] [-64416,-605,-605,0,-14736,-28642,-36292]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrlll_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrlll uBlrrrrllrrrrlrrrlrllrrrrrlll = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrrllr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrrll 8 4092 = aBlrrrrllrrrrlrrrlrllrrrrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrllrl : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3597,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrrllr 6 3597 = aBlrrrrllrrrrlrrrlrllrrrrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrllrl : Tree := .split 1 2013 (.split 4 3201 (.assign 1 4 [145928,196781,202266,202266,189607,145225] [-31505,0,0,0,-7174,-32208]) (.split 1 1914 (.split 3 3201 (.split 2 2310 (.split 0 1617 (.assign 0 1 [393888,379996,322613] [0,-13892,-71275]) (.split 0 1716 (.split 7 3894 (.split 3 3102 (.assign 0 4 [156570,190605,222110,222110,171104,171104] [-47037,-13002,0,0,-32503,-32503]) (.assign 3 4 [181472,184677,184677,183712,171202,148502] [-984,0,0,-965,-13475,-33954])) (.split 0 1650 (.assign 0 1 [389221,376668,321274] [0,-12553,-67947]) (.assign 0 5 [126432,180306,211811,217296,195092,195092,123625] [-63779,-36990,-5485,0,-22204,-22204,-66586]))) (.assign 0 5 [153928,180306,211811,217296,195092,195092,138808] [-51466,-36990,-5485,0,-22204,-22204,-66586]))) (.assign 2 5 [104647,186210,190108,190108,183712,161466,109516] [-47615,0,0,0,-6396,-24744,-42746])) (.split 5 3300 (.assign 1 4 [155160,206013,201004,201004,201004,138228] [-24508,0,-5009,-5009,-5009,-41440]) (.assign 3 9 [106718,106718,120330,130715,155740,164906,125581,125581,125581,125581,125581] [-58188,-58188,-44576,-34191,-9166,0,-39325,-39325,-39325,-39325,-39325]))) (.assign 1 4 [157058,189607,190108,190108,190108,152960] [-20936,-501,0,0,0,-25034]))) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrllrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrl uBlrrrrllrrrrlrrrlrllrrrrrllrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrrllrr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrrllr 6 3597 = aBlrrrrllrrrrlrrrlrllrrrrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrllrrl : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3201,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrrllrr 3 3201 = aBlrrrrllrrrrlrrrlrllrrrrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrllrrll : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3201,3201,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrrll_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrrllrrl 4 3201 = aBlrrrrllrrrrlrrrlrllrrrrrllrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrllrrll : Tree := .split 5 3300 (.assign 0 4 [126799,202916,221356,211811,211811,175530] [-75151,-18440,0,-9545,-9545,-26420]) (.split 1 2013 (.split 0 1617 (.split 7 3894 (.split 2 2310 (.split 6 3696 (.split 0 1518 (.assign 0 1 [396941,373968,326261] [0,-22973,-70680]) (.assign 0 4 [140404,202916,221356,211811,211811,149769] [-54179,-18440,0,-9545,-9545,-44814])) (.split 0 1518 (.assign 0 1 [396941,373968,326261] [0,-22973,-70680]) (.assign 0 4 [140404,202916,221356,211811,211811,149769] [-54179,-18440,0,-9545,-9545,-44814]))) (.assign 2 5 [113529,195092,195092,195697,175977,169241,100640] [-38739,-605,-605,0,-19720,-26456,-51628])) (.split 0 1518 (.split 6 3696 (.split 2 2310 (.assign 0 1 [396941,373968,326261] [0,-22973,-70680]) (.assign 2 5 [115226,196789,196789,195092,181707,161466,109516] [-47615,0,0,-1697,-15082,-35323,-53325])) (.assign 5 7 [81005,111879,120136,125581,127850,127850,127850,127850,127850] [-46845,-15971,-7714,-2269,0,0,0,0,0])) (.assign 0 4 [140404,202916,221356,211811,211811,149769] [-54179,-18440,0,-9545,-9545,-44814]))) (.assign 0 4 [168881,202916,221356,211811,211811,162922] [-38855,-18440,0,-9545,-9545,-44814])) (.split 6 3696 (.assign 1 4 [173139,196781,202266,202266,189607,138778] [-11847,0,0,0,-7174,-46208]) (.split 0 1617 (.split 7 3894 (.assign 1 5 [121650,162084,202266,202266,195092,140675,113082] [-35629,-5485,0,0,-7174,-26894,-44197]) (.assign 5 7 [81005,111879,120136,125581,127850,127850,127850,127850,127850] [-46845,-15971,-7714,-2269,0,0,0,0,0])) (.assign 0 4 [161144,214837,221356,211811,211811,162922] [-38855,-6519,0,-9545,-9545,-37077]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrllrrll_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrrll uBlrrrrllrrrrlrrrlrllrrrrrllrrll = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrrllrrlr : Box := ⟨fun i => (#[1419,1815,2211,3003,3201,3201,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3201,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrrlr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrrllrrl 4 3201 = aBlrrrrllrrrrlrrrlrllrrrrrllrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrllrrlrl : Box := ⟨fun i => (#[1419,1815,2211,3003,3201,3201,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3201,3300,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrrlrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrrllrrlr 4 3300 = aBlrrrrllrrrrlrrrlrllrrrrrllrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrllrrlrll : Box := ⟨fun i => (#[1419,1815,2211,3003,3201,3201,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2013,2409,3201,3300,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrrlrll_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrrllrrlrl 1 2013 = aBlrrrrllrrrrlrrrlrllrrrrrllrrlrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrllrrlrll : Tree := .split 0 1617 (.split 7 3894 (.split 2 2310 (.split 6 3696 (.split 1 1914 (.assign 0 1 [393888,379996,322613] [0,-13892,-71275]) (.split 5 3300 (.assign 1 4 [164641,206013,203861,201004,201004,124984] [-15783,0,-2152,-5009,-5009,-55440]) (.split 3 3102 (.assign 1 4 [156789,198161,201337,201337,189940,129969] [-20768,-333,0,0,-8554,-47588]) (.assign 3 9 [87896,107623,121235,146598,156645,165811,125581,125581,125581,125581,125581] [-77915,-58188,-44576,-19213,-9166,0,-40230,-40230,-40230,-40230,-40230])))) (.split 0 1518 (.assign 0 1 [396941,373968,326261] [0,-22973,-70680]) (.split 5 3300 (.assign 0 4 [142996,189455,211811,211811,194936,194936] [-64899,-18440,0,0,-12959,-12959]) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])))) (.assign 2 5 [109227,190790,193356,192783,176550,169814,101213] [-39312,-1178,0,-573,-16806,-22154,-47326])) (.split 5 3300 (.split 6 3696 (.split 4 3234 (.assign 0 4 [122415,198532,216972,211811,206328,181064] [-80685,-18440,0,-5161,-10644,-22036]) (.split 3 3102 (.split 4 3267 (.assign 0 4 [125556,201673,222110,222110,195269,181983] [-81604,-13002,0,0,-19406,-25177]) (.assign 4 8 [76909,76909,106368,120136,125581,125581,125581,125581,125581,125581] [-48672,-48672,-19213,-5445,0,0,0,0,0,0])) (.split 8 4158 (.assign 3 9 [84830,109565,109565,143532,157300,162745,125581,125581,125581,125581,125581] [-77915,-53180,-53180,-19213,-5445,0,-37164,-37164,-37164,-37164,-37164]) (.assign 3 9 [83270,108005,108005,141972,155740,162497,126893,126893,126893,126893,126893] [-79227,-54492,-54492,-20525,-6757,0,-35604,-35604,-35604,-35604,-35604])))) (.split 4 3234 (.assign 0 4 [122415,198532,216972,211811,206328,181064] [-80685,-18440,0,-5161,-10644,-22036]) (.assign 4 8 [72401,72401,111879,120136,125581,125581,125581,125581,125581,125581] [-53180,-53180,-13702,-5445,0,0,0,0,0,0]))) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0]))) (.assign 0 4 [155420,189455,211811,211811,194936,168722] [-44655,-18440,0,0,-12959,-31353])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrllrrlrll_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrrlrll uBlrrrrllrrrrlrrrlrllrrrrrllrrlrll = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr : Box := ⟨fun i => (#[1419,2013,2211,3003,3201,3201,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3201,3300,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrrllrrlrl 1 2013 = aBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr : Tree := .split 5 3300 (.assign 0 4 [113338,204920,211811,211811,198480,198480] [-98101,-6519,0,0,-12959,-12959]) (.split 0 1617 (.split 6 3696 (.assign 1 4 [172034,195676,198852,198852,189607,138778] [-11847,0,0,0,-6069,-45103]) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])) (.assign 0 4 [151227,204920,211811,211811,198480,172266] [-48199,-6519,0,0,-12959,-27160]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr uBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrrrrllrrlrl : Tree := .split 1 2013 uBlrrrrllrrrrlrrrlrllrrrrrllrrlrll uBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr

theorem uBlrrrrllrrrrlrrrlrllrrrrrllrrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrrlrl uBlrrrrllrrrrlrrrlrllrrrrrllrrlrl = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrrllrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrllrrlrll_edge,aBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrllrrlrll_ok,uBlrrrrllrrrrlrrrlrllrrrrrllrrlrlr_ok⟩

def aBlrrrrllrrrrlrrrlrllrrrrrllrrlrr : Box := ⟨fun i => (#[1419,1815,2211,3003,3300,3300,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3201,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrrlrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrrllrrlr 4 3300 = aBlrrrrllrrrrlrrrlrllrrrrrllrrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrllrrlrr : Tree := .assign 4 8 [81005,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-9166,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrllrrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrrlrr uBlrrrrllrrrrlrrrlrllrrrrrllrrlrr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrrrrllrrlr : Tree := .split 4 3300 uBlrrrrllrrrrlrrrlrllrrrrrllrrlrl uBlrrrrllrrrrlrrrlrllrrrrrllrrlrr

theorem uBlrrrrllrrrrlrrrlrllrrrrrllrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrrlr uBlrrrrllrrrrlrrrlrllrrrrrllrrlr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrrllrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrllrrlrl_edge,aBlrrrrllrrrrlrrrlrllrrrrrllrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrllrrlrl_ok,uBlrrrrllrrrrlrrrlrllrrrrrllrrlrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrrrrllrrl : Tree := .split 4 3201 uBlrrrrllrrrrlrrrlrllrrrrrllrrll uBlrrrrllrrrrlrrrlrllrrrrrllrrlr

theorem uBlrrrrllrrrrlrrrlrllrrrrrllrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrrl uBlrrrrllrrrrlrrrlrllrrrrrllrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrrllrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrllrrll_edge,aBlrrrrllrrrrlrrrlrllrrrrrllrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrllrrll_ok,uBlrrrrllrrrrlrrrlrllrrrrrllrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrllrrrrrllrrr : Box := ⟨fun i => (#[1419,1815,2211,3201,3201,3201,3597,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrllrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrrllrr 3 3201 = aBlrrrrllrrrrlrrrlrllrrrrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrllrrr : Tree := .assign 3 9 [106718,106718,106718,145693,155740,164906,125581,125581,125581,125581,125581] [-58188,-58188,-58188,-19213,-9166,0,-39325,-39325,-39325,-39325,-39325]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrllrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrrr uBlrrrrllrrrrlrrrlrllrrrrrllrrr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrrrrllrr : Tree := .split 3 3201 uBlrrrrllrrrrlrrrlrllrrrrrllrrl uBlrrrrllrrrrlrrrlrllrrrrrllrrr

theorem uBlrrrrllrrrrlrrrlrllrrrrrllrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllrr uBlrrrrllrrrrlrrrlrllrrrrrllrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrllrrl_edge,aBlrrrrllrrrrlrrrlrllrrrrrllrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrllrrl_ok,uBlrrrrllrrrrlrrrlrllrrrrrllrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrrrrllr : Tree := .split 6 3597 uBlrrrrllrrrrlrrrlrllrrrrrllrl uBlrrrrllrrrrlrrrlrllrrrrrllrr

theorem uBlrrrrllrrrrlrrrlrllrrrrrllr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrllr uBlrrrrllrrrrlrrrlrllrrrrrllr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrllrl_edge,aBlrrrrllrrrrlrrrlrllrrrrrllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrllrl_ok,uBlrrrrllrrrrlrrrlrllrrrrrllrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrrrrll : Tree := .split 8 4092 uBlrrrrllrrrrlrrrlrllrrrrrlll uBlrrrrllrrrrlrrrlrllrrrrrllr

theorem uBlrrrrllrrrrlrrrlrllrrrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrll uBlrrrrllrrrrlrrrlrllrrrrrll = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrlll_edge,aBlrrrrllrrrrlrrrlrllrrrrrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrlll_ok,uBlrrrrllrrrrlrrrlrllrrrrrllr_ok⟩

def aBlrrrrllrrrrlrrrlrllrrrrrlr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrrl 7 3993 = aBlrrrrllrrrrlrrrlrllrrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrllrrrrrlrl : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3399,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrlrl_edge : goLeft aBlrrrrllrrrrlrrrlrllrrrrrlr 6 3597 = aBlrrrrllrrrrlrrrlrllrrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrlrl : Tree := .split 4 3201 (.assign 1 4 [145928,196781,202266,202266,189607,145225] [-31505,0,0,0,-7174,-32208]) (.split 1 2013 (.split 3 3201 (.split 4 3300 (.assign 1 4 [144823,195676,198852,198852,189607,145225] [-31505,0,0,0,-6069,-31103]) (.split 0 1617 (.split 8 4092 (.assign 2 5 [101395,183141,190108,190108,183712,153816,153816] [-81746,0,0,0,-6396,-29325,-29325]) (.assign 4 8 [81005,81005,91390,123162,125581,125581,125581,125581,125581,125581] [-44576,-44576,-34191,-2419,0,0,0,0,0,0])) (.split 8 4092 (.assign 2 5 [101395,183141,190108,190108,183712,153816,153816] [-81746,0,0,0,-6396,-29325,-29325]) (.assign 4 8 [81005,81005,91390,123162,125581,125581,125581,125581,125581,125581] [-44576,-44576,-34191,-2419,0,0,0,0,0,0])))) (.split 5 3300 (.assign 1 4 [155160,206013,201004,201004,201004,138228] [-24508,0,-5009,-5009,-5009,-41440]) (.assign 3 9 [96683,96683,110295,120680,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-42157,-31772,0,0,-29290,-29290,-29290,-29290,-29290]))) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrlrl uBlrrrrllrrrrlrrrlrllrrrrrlrl = true := by decide

def aBlrrrrllrrrrlrrrlrllrrrrrlrr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3597,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2409,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrlrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrrlr 6 3597 = aBlrrrrllrrrrlrrrlrllrrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrlrr : Tree := .split 4 3201 (.split 5 3300 (.assign 0 4 [126799,202916,221356,211811,211811,175530] [-75151,-18440,0,-9545,-9545,-26420]) (.split 1 2013 (.split 8 4092 (.split 0 1617 (.split 6 3696 (.assign 2 5 [115043,196789,196789,195092,181707,153816,153816] [-81746,0,0,-1697,-15082,-42973,-42973]) (.assign 5 7 [81005,111879,123162,123162,127850,127850,127850,127850,127850] [-46845,-15971,-4688,-4688,0,0,0,0,0])) (.assign 0 4 [168881,202916,221356,211811,211811,162922] [-38855,-18440,0,-9545,-9545,-44814])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])) (.split 6 3696 (.assign 1 4 [173139,196781,202266,202266,189607,138778] [-11847,0,0,0,-7174,-46208]) (.assign 5 7 [81005,111879,123162,123162,127850,127850,127850,127850,127850] [-46845,-15971,-4688,-4688,0,0,0,0,0])))) (.split 3 3201 (.split 1 2013 (.split 5 3300 (.split 0 1617 (.split 4 3234 (.assign 0 4 [122415,198532,216972,211811,206328,181064] [-80685,-18440,0,-5161,-10644,-22036]) (.split 8 4092 (.assign 2 5 [108315,190061,195995,195995,176550,154994,154994] [-82924,-1178,0,0,-19445,-36245,-36245]) (.split 7 4092 (.split 6 3696 (.split 6 3630 (.assign 1 4 [150627,206013,203861,201004,201004,129159] [-24508,0,-2152,-5009,-5009,-45976]) (.assign 4 8 [72401,72401,108326,123162,125581,125581,125581,125581,125581,125581] [-53180,-53180,-17255,-2419,0,0,0,0,0,0])) (.assign 4 8 [72401,72401,111879,123162,125581,125581,125581,125581,125581,125581] [-53180,-53180,-13702,-2419,0,0,0,0,0,0])) (.assign 4 8 [72401,72401,106368,125581,125581,125581,125581,125581,125581,125581] [-53180,-53180,-19213,0,0,0,0,0,0,0])))) (.assign 0 4 [163240,189455,211811,211811,194936,194936] [-44655,-18440,0,0,-12959,-12959])) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])) (.split 5 3300 (.assign 0 4 [113338,204920,211811,211811,198480,198480] [-98101,-6519,0,0,-12959,-12959]) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrlrr uBlrrrrllrrrrlrrrlrllrrrrrlrr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrrrrlr : Tree := .split 6 3597 uBlrrrrllrrrrlrrrlrllrrrrrlrl uBlrrrrllrrrrlrrrlrllrrrrrlrr

theorem uBlrrrrllrrrrlrrrlrllrrrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrlr uBlrrrrllrrrrlrrrlrllrrrrrlr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrlrl_edge,aBlrrrrllrrrrlrrrlrllrrrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrlrl_ok,uBlrrrrllrrrrlrrrlrllrrrrrlrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrrrrl : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrllrrrrrll uBlrrrrllrrrrlrrrlrllrrrrrlr

theorem uBlrrrrllrrrrlrrrlrllrrrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrl uBlrrrrllrrrrlrrrlrllrrrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrll_edge,aBlrrrrllrrrrlrrrlrllrrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrll_ok,uBlrrrrllrrrrlrrrlrllrrrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrllrrrrrr : Box := ⟨fun i => (#[1419,1815,2409,3003,3003,3201,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrllrrrrrr_edge : goRight aBlrrrrllrrrrlrrrlrllrrrrr 2 2409 = aBlrrrrllrrrrlrrrlrllrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrllrrrrrr : Tree := .assign 2 5 [132518,190108,190108,190713,175977,144069,144069] [-58195,-605,-605,0,-14736,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrllrrrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrrr uBlrrrrllrrrrlrrrlrllrrrrrr = true := by decide

def uBlrrrrllrrrrlrrrlrllrrrrr : Tree := .split 2 2409 uBlrrrrllrrrrlrrrlrllrrrrrl uBlrrrrllrrrrlrrrlrllrrrrrr

theorem uBlrrrrllrrrrlrrrlrllrrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrrr uBlrrrrllrrrrlrrrlrllrrrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrrl_edge,aBlrrrrllrrrrlrrrlrllrrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrrl_ok,uBlrrrrllrrrrlrrrlrllrrrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrrr : Tree := .split 2 2211 uBlrrrrllrrrrlrrrlrllrrrrl uBlrrrrllrrrrlrrrlrllrrrrr

theorem uBlrrrrllrrrrlrrrlrllrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrrr uBlrrrrllrrrrlrrrlrllrrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrrl_edge,aBlrrrrllrrrrlrrrlrllrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrrl_ok,uBlrrrrllrrrrlrrrlrllrrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrrr : Tree := .split 8 3993 uBlrrrrllrrrrlrrrlrllrrrl uBlrrrrllrrrrlrrrlrllrrrr

theorem uBlrrrrllrrrrlrrrlrllrrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrrr uBlrrrrllrrrrlrrrlrllrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrrl_edge,aBlrrrrllrrrrlrrrlrllrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrrl_ok,uBlrrrrllrrrrlrrrlrllrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllrr : Tree := .split 3 3003 uBlrrrrllrrrrlrrrlrllrrl uBlrrrrllrrrrlrrrlrllrrr

theorem uBlrrrrllrrrrlrrrlrllrr_ok : check table5 aBlrrrrllrrrrlrrrlrllrr uBlrrrrllrrrrlrrrlrllrr = true := by
  rw [uBlrrrrllrrrrlrrrlrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrrl_edge,aBlrrrrllrrrrlrrrlrllrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrrl_ok,uBlrrrrllrrrrlrrrlrllrrr_ok⟩

def uBlrrrrllrrrrlrrrlrllr : Tree := .split 4 3003 uBlrrrrllrrrrlrrrlrllrl uBlrrrrllrrrrlrrrlrllrr

theorem uBlrrrrllrrrrlrrrlrllr_ok : check table5 aBlrrrrllrrrrlrrrlrllr uBlrrrrllrrrrlrrrlrllr = true := by
  rw [uBlrrrrllrrrrlrrrlrllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrllrl_edge,aBlrrrrllrrrrlrrrlrllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrllrl_ok,uBlrrrrllrrrrlrrrlrllrr_ok⟩

def uBlrrrrllrrrrlrrrlrll : Tree := .split 0 1419 uBlrrrrllrrrrlrrrlrlll uBlrrrrllrrrrlrrrlrllr

theorem uBlrrrrllrrrrlrrrlrll_ok : check table5 aBlrrrrllrrrrlrrrlrll uBlrrrrllrrrrlrrrlrll = true := by
  rw [uBlrrrrllrrrrlrrrlrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrlll_edge,aBlrrrrllrrrrlrrrlrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrlll_ok,uBlrrrrllrrrrlrrrlrllr_ok⟩

def aBlrrrrllrrrrlrrrlrlr : Box := ⟨fun i => (#[1000,2211,2211,2607,2607,3201,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrlr_edge : goRight aBlrrrrllrrrrlrrrlrl 1 2211 = aBlrrrrllrrrrlrrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrlr : Tree := .assign 1 4 [189607,189607,190108,190108,190108,135691] [-501,-501,0,0,0,-54417]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrlr_ok : check table5 aBlrrrrllrrrrlrrrlrlr uBlrrrrllrrrrlrrrlrlr = true := by decide

def uBlrrrrllrrrrlrrrlrl : Tree := .split 1 2211 uBlrrrrllrrrrlrrrlrll uBlrrrrllrrrrlrrrlrlr

theorem uBlrrrrllrrrrlrrrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrl uBlrrrrllrrrrlrrrlrl = true := by
  rw [uBlrrrrllrrrrlrrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrll_edge,aBlrrrrllrrrrlrrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrll_ok,uBlrrrrllrrrrlrrrlrlr_ok⟩

def aBlrrrrllrrrrlrrrlrr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrr_edge : goRight aBlrrrrllrrrrlrrrlr 6 3795 = aBlrrrrllrrrrlrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrl_edge : goLeft aBlrrrrllrrrrlrrrlrr 6 3993 = aBlrrrrllrrrrlrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrll_edge : goLeft aBlrrrrllrrrrlrrrlrrl 0 1419 = aBlrrrrllrrrrlrrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlll_edge : goLeft aBlrrrrllrrrrlrrrlrrll 2 2211 = aBlrrrrllrrrrlrrrlrrlll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllll_edge : goLeft aBlrrrrllrrrrlrrrlrrlll 4 3003 = aBlrrrrllrrrrlrrrlrrllll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllll : Tree := .split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.assign 0 3 [227208,298775,298775,223956,223956] [-71567,0,0,-74819,-74819])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllll_ok : check table5 aBlrrrrllrrrrlrrrlrrllll uBlrrrrllrrrrlrrrlrrllll = true := by decide

def aBlrrrrllrrrrlrrrlrrlllr : Box := ⟨fun i => (#[1000,1815,1815,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllr_edge : goRight aBlrrrrllrrrrlrrrlrrlll 4 3003 = aBlrrrrllrrrrlrrrlrrlllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlllrl : Box := ⟨fun i => (#[1000,1815,1815,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlllr 0 1221 = aBlrrrrllrrrrlrrrlrrlllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlllrl : Tree := .assign 0 1 [410655,354715,354715] [0,-55940,-55940]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlllrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrl uBlrrrrllrrrrlrrrlrrlllrl = true := by decide

def aBlrrrrllrrrrlrrrlrrlllrr : Box := ⟨fun i => (#[1221,1815,1815,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrr_edge : goRight aBlrrrrllrrrrlrrrlrrlllr 0 1221 = aBlrrrrllrrrrlrrrlrrlllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlllrrl : Box := ⟨fun i => (#[1221,1815,1815,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlllrr 3 3003 = aBlrrrrllrrrrlrrrlrrlllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlllrrl : Tree := .split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 3 2805 (.assign 0 2 [262288,298775,298775,214026] [0,0,0,-48262]) (.split 4 3201 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [232475,232475,231375,209104,184443] [0,0,-1100,-23371,-48032])) (.split 5 3300 (.assign 1 3 [229948,229948,241418,203431,203431] [-11470,-11470,0,-37987,-37987]) (.split 8 3894 (.assign 1 6 [96359,96359,182259,190108,190108,163353,163353,163353] [-85900,-85900,0,0,0,-18906,-18906,-18906]) (.assign 4 8 [67393,81005,116415,116415,120136,120136,120136,120136,120136,120136] [-52743,-39131,-3721,-3721,0,0,0,0,0,0]))))) (.split 5 3300 (.assign 1 3 [229948,229948,241418,203431,203431] [-11470,-11470,0,-37987,-37987]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlllrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrl uBlrrrrllrrrrlrrrlrrlllrrl = true := by decide

def aBlrrrrllrrrrlrrrlrrlllrrr : Box := ⟨fun i => (#[1221,1815,1815,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrr_edge : goRight aBlrrrrllrrrrlrrrlrrlllrr 3 3003 = aBlrrrrllrrrrlrrrlrrlllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlllrrrl : Box := ⟨fun i => (#[1221,1815,1815,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2013,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlllrrr 1 2013 = aBlrrrrllrrrrlrrrlrrlllrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlllrrrl : Tree := .assign 0 1 [416439,382197,346936] [0,-34242,-69503]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlllrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrrl uBlrrrrllrrrrlrrrlrrlllrrrl = true := by decide

def aBlrrrrllrrrrlrrrlrrlllrrrr : Box := ⟨fun i => (#[1221,2013,2013,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrrr_edge : goRight aBlrrrrllrrrrlrrrlrrlllrrr 1 2013 = aBlrrrrllrrrrlrrrlrrlllrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlllrrrrl : Box := ⟨fun i => (#[1221,2013,2013,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlllrrrr 8 3993 = aBlrrrrllrrrrlrrrlrrlllrrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlllrrrrl : Tree := .split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 6 [103302,103302,190108,190108,190108,161466,161466,161466] [-86806,-86806,0,0,0,-28642,-28642,-28642])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlllrrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrrrl uBlrrrrllrrrrlrrrlrrlllrrrrl = true := by decide

def aBlrrrrllrrrrlrrrlrrlllrrrrr : Box := ⟨fun i => (#[1221,2013,2013,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrrrr_edge : goRight aBlrrrrllrrrrlrrrlrrlllrrrr 8 3993 = aBlrrrrllrrrrlrrrlrrlllrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlllrrrrrl : Box := ⟨fun i => (#[1221,2013,2013,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlllrrrrr 3 3201 = aBlrrrrllrrrrlrrrlrrlllrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlllrrrrrll : Box := ⟨fun i => (#[1221,2013,2013,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3201,3399,3399,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrrlllrrrrrl 7 3993 = aBlrrrrllrrrrlrrrlrrlllrrrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlllrrrrrll : Tree := .split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.split 4 3201 (.split 5 3300 (.split 8 4092 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [215942,215942,209104,209104,197125] [0,0,-6838,-6838,-18817])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [215942,215942,209104,209104,197125] [0,0,-6838,-6838,-18817]))) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 8 4092 (.split 5 3300 (.split 7 3894 (.split 1 2145 (.assign 0 1 [402069,358667,346936] [0,-43402,-55133]) (.assign 1 6 [132139,132139,193429,195995,195995,168636,168636,110478] [-61290,-61290,0,0,0,-24793,-24793,-82951])) (.split 1 2145 (.assign 0 1 [402069,358667,346936] [0,-43402,-55133]) (.assign 1 3 [210120,210120,210423,198852,198852] [-303,-303,0,-11571,-11571]))) (.assign 4 8 [67393,81005,116415,116415,123162,123162,123162,123162,123162,123162] [-55769,-42157,-6747,-6747,0,0,0,0,0,0])) (.split 5 3300 (.split 7 3894 (.split 1 2145 (.assign 0 1 [402069,358667,346936] [0,-43402,-55133]) (.assign 1 5 [140419,140419,201709,198852,198852,107649,107649] [-303,-303,0,-2857,-2857,-33073,-33073])) (.split 1 2145 (.assign 0 1 [402069,358667,346936] [0,-43402,-55133]) (.assign 1 3 [210120,210120,210423,198852,198852] [-303,-303,0,-11571,-11571]))) (.assign 4 8 [67393,81005,116415,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-9166,-9166,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlllrrrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrrrrll uBlrrrrllrrrrlrrrlrrlllrrrrrll = true := by decide

def aBlrrrrllrrrrlrrrlrrlllrrrrrlr : Box := ⟨fun i => (#[1221,2013,2013,3003,3003,3201,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrrlllrrrrrl 7 3993 = aBlrrrrllrrrrlrrrlrrlllrrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlllrrrrrlr : Tree := .split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.split 4 3201 (.split 5 3300 (.split 8 4092 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [215942,215942,209104,209104,197125] [0,0,-6838,-6838,-18817])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [215942,215942,209104,209104,197125] [0,0,-6838,-6838,-18817]))) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0])) (.split 7 4092 (.split 8 4092 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 6 3894 (.split 5 3300 (.split 3 3102 (.assign 1 3 [220492,220492,224704,201337,201337] [-4212,-4212,0,-23367,-23367]) (.assign 3 9 [81671,101398,101398,150420,157167,157167,123162,123162,123162,123162,123162] [-75496,-55769,-55769,-6747,0,0,-34005,-34005,-34005,-34005,-34005])) (.assign 4 8 [67393,81005,116415,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-6747,0,0,0,0,0,0,0])) (.assign 4 8 [67393,67393,120136,123162,123162,123162,123162,123162,123162,123162] [-55769,-55769,-3026,0,0,0,0,0,0,0]))) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 6 3894 (.split 3 3102 (.split 5 3300 (.assign 1 3 [220492,220492,224704,201337,201337] [-4212,-4212,0,-23367,-23367]) (.assign 4 8 [67393,81005,116415,123162,125581,125581,125581,125581,125581,125581] [-58188,-44576,-9166,-2419,0,0,0,0,0,0])) (.assign 3 9 [78991,98718,98718,147740,154487,156906,125581,125581,125581,125581,125581] [-77915,-58188,-58188,-9166,-2419,0,-31325,-31325,-31325,-31325,-31325])) (.assign 4 8 [67393,67393,120136,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-2419,0,0,0,0,0,0])))) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlllrrrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrrrrlr uBlrrrrllrrrrlrrrlrrlllrrrrrlr = true := by decide

def uBlrrrrllrrrrlrrrlrrlllrrrrrl : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrrlllrrrrrll uBlrrrrllrrrrlrrrlrrlllrrrrrlr

theorem uBlrrrrllrrrrlrrrlrrlllrrrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrrrrl uBlrrrrllrrrrlrrrlrrlllrrrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrrlllrrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlllrrrrrll_edge,aBlrrrrllrrrrlrrrlrrlllrrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlllrrrrrll_ok,uBlrrrrllrrrrlrrrlrrlllrrrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrrlllrrrrrr : Box := ⟨fun i => (#[1221,2013,2013,3201,3201,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlllrrrrrr_edge : goRight aBlrrrrllrrrrlrrrlrrlllrrrrr 3 3201 = aBlrrrrllrrrrlrrrlrrlllrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlllrrrrrr : Tree := .assign 3 9 [103430,103430,103430,152452,152452,159199,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-6747,-6747,0,-36037,-36037,-36037,-36037,-36037]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlllrrrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrrrrr uBlrrrrllrrrrlrrrlrrlllrrrrrr = true := by decide

def uBlrrrrllrrrrlrrrlrrlllrrrrr : Tree := .split 3 3201 uBlrrrrllrrrrlrrrlrrlllrrrrrl uBlrrrrllrrrrlrrrlrrlllrrrrrr

theorem uBlrrrrllrrrrlrrrlrrlllrrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrrrr uBlrrrrllrrrrlrrrlrrlllrrrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlllrrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlllrrrrrl_edge,aBlrrrrllrrrrlrrrlrrlllrrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlllrrrrrl_ok,uBlrrrrllrrrrlrrrlrrlllrrrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlllrrrr : Tree := .split 8 3993 uBlrrrrllrrrrlrrrlrrlllrrrrl uBlrrrrllrrrrlrrrlrrlllrrrrr

theorem uBlrrrrllrrrrlrrrlrrlllrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrrr uBlrrrrllrrrrlrrrlrrlllrrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlllrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlllrrrrl_edge,aBlrrrrllrrrrlrrrlrrlllrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlllrrrrl_ok,uBlrrrrllrrrrlrrrlrrlllrrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlllrrr : Tree := .split 1 2013 uBlrrrrllrrrrlrrrlrrlllrrrl uBlrrrrllrrrrlrrrlrrlllrrrr

theorem uBlrrrrllrrrrlrrrlrrlllrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrrr uBlrrrrllrrrrlrrrlrrlllrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlllrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlllrrrl_edge,aBlrrrrllrrrrlrrrlrrlllrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlllrrrl_ok,uBlrrrrllrrrrlrrrlrrlllrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlllrr : Tree := .split 3 3003 uBlrrrrllrrrrlrrrlrrlllrrl uBlrrrrllrrrrlrrrlrrlllrrr

theorem uBlrrrrllrrrrlrrrlrrlllrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlllrr uBlrrrrllrrrrlrrrlrrlllrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlllrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlllrrl_edge,aBlrrrrllrrrrlrrrlrrlllrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlllrrl_ok,uBlrrrrllrrrrlrrrlrrlllrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlllr : Tree := .split 0 1221 uBlrrrrllrrrrlrrrlrrlllrl uBlrrrrllrrrrlrrrlrrlllrr

theorem uBlrrrrllrrrrlrrrlrrlllr_ok : check table5 aBlrrrrllrrrrlrrrlrrlllr uBlrrrrllrrrrlrrrlrrlllr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlllrl_edge,aBlrrrrllrrrrlrrrlrrlllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlllrl_ok,uBlrrrrllrrrrlrrrlrrlllrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlll : Tree := .split 4 3003 uBlrrrrllrrrrlrrrlrrllll uBlrrrrllrrrrlrrrlrrlllr

theorem uBlrrrrllrrrrlrrrlrrlll_ok : check table5 aBlrrrrllrrrrlrrrlrrlll uBlrrrrllrrrrlrrrlrrlll = true := by
  rw [uBlrrrrllrrrrlrrrlrrlll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllll_edge,aBlrrrrllrrrrlrrrlrrlllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllll_ok,uBlrrrrllrrrrlrrrlrrlllr_ok⟩

def aBlrrrrllrrrrlrrrlrrllr : Box := ⟨fun i => (#[1000,1815,2211,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllr_edge : goRight aBlrrrrllrrrrlrrrlrrll 2 2211 = aBlrrrrllrrrrlrrrlrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrl : Box := ⟨fun i => (#[1000,1815,2211,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrl_edge : goLeft aBlrrrrllrrrrlrrrlrrllr 4 3003 = aBlrrrrllrrrrlrrrlrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrl : Tree := .split 1 2211 (.split 8 3993 (.split 3 2805 (.assign 1 3 [213458,244963,239899,227854,162000] [-3898,0,-5064,-17109,-55356]) (.assign 2 5 [141633,198518,198518,209342,165364,165364,165364] [-67709,-10824,-10824,0,-43978,-43978,-43978])) (.split 5 3300 (.assign 1 3 [215079,239587,227854,227854,180394] [-3898,0,-11733,-11733,-38583]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]))) (.assign 1 4 [207210,207210,216121,216121,189607,97655] [0,0,0,0,-17603,-109555])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrl_ok : check table5 aBlrrrrllrrrrlrrrlrrllrl uBlrrrrllrrrrlrrrlrrllrl = true := by decide

def aBlrrrrllrrrrlrrrlrrllrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrr_edge : goRight aBlrrrrllrrrrlrrrlrrllr 4 3003 = aBlrrrrllrrrrlrrrlrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrllrr 8 3993 = aBlrrrrllrrrrlrrrlrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrl : Tree := .split 3 3003 (.split 4 3201 (.assign 2 5 [131281,177087,195092,198990,165364,165364,165364] [-67709,-21903,-3898,0,-33626,-33626,-33626]) (.assign 2 5 [122399,168205,190108,190108,165364,165364,165364] [-67709,-21903,0,0,-24744,-24744,-24744])) (.assign 2 5 [126297,190108,190108,194006,165364,165364,165364] [-67709,-3898,-3898,0,-28642,-28642,-28642])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrl uBlrrrrllrrrrlrrrlrrllrrl = true := by decide

def aBlrrrrllrrrrlrrrlrrllrrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrr_edge : goRight aBlrrrrllrrrrlrrrlrrllrr 8 3993 = aBlrrrrllrrrrlrrrlrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrr 3 3003 = aBlrrrrllrrrrlrrrlrrllrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrll : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrl 1 2211 = aBlrrrrllrrrrlrrrlrrllrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrlll : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrlll_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrll 7 3993 = aBlrrrrllrrrrlrrrlrrllrrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrlll : Tree := .split 5 3300 (.split 0 1221 (.split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 2 2409 (.split 4 3135 (.assign 1 3 [214407,238915,231050,218729,191254] [-14758,0,-7865,-20186,-37911]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [142798,189069,195995,199893,165364,165364,125098] [-39224,-10824,-3898,0,-34529,-34529,-56924]))) (.assign 1 3 [218811,227854,230281,203431,203431] [-11470,-2427,0,-26850,-26850])) (.split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 2 2409 (.split 4 3135 (.assign 1 3 [214407,238915,231050,218729,191254] [-14758,0,-7865,-20186,-37911]) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046]))) (.assign 2 5 [142798,189069,195995,199893,165364,165364,125098] [-39224,-10824,-3898,0,-34529,-34529,-56924]))) (.assign 1 3 [218811,227854,230281,203431,203431] [-11470,-2427,0,-26850,-26850]))) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrlll_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrlll uBlrrrrllrrrrlrrrlrrllrrrlll = true := by decide

def aBlrrrrllrrrrlrrrlrrllrrrllr : Box := ⟨fun i => (#[1000,1815,2211,2607,3003,3201,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrllr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrll 7 3993 = aBlrrrrllrrrrlrrrlrrllrrrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrllr : Tree := .split 5 3300 (.split 0 1221 (.split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 4 3135 (.assign 1 3 [211211,235719,227854,218729,191254] [-14758,0,-7865,-16990,-34715]) (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 5 3234 (.assign 1 3 [209224,232985,227854,211649,211649] [-23761,0,-5131,-21336,-21336]) (.split 8 4092 (.assign 2 5 [148407,183400,195995,197413,165771,156316,156316] [-46224,-11231,-1418,0,-31642,-38315,-38315]) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0])))))) (.assign 1 3 [218811,227854,230281,203431,203431] [-11470,-2427,0,-26850,-26850])) (.split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 4 3135 (.assign 1 3 [211211,235719,227854,218729,191254] [-14758,0,-7865,-16990,-34715]) (.split 2 2409 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046])) (.split 5 3234 (.assign 1 3 [209224,232985,227854,211649,211649] [-23761,0,-5131,-21336,-21336]) (.split 8 4092 (.assign 2 5 [148407,183400,195995,197413,165771,156316,156316] [-46224,-11231,-1418,0,-31642,-38315,-38315]) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0])))))) (.assign 1 3 [218811,227854,230281,203431,203431] [-11470,-2427,0,-26850,-26850]))) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrllr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrllr uBlrrrrllrrrrlrrrlrrllrrrllr = true := by decide

def uBlrrrrllrrrrlrrrlrrllrrrll : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrrllrrrlll uBlrrrrllrrrrlrrrlrrllrrrllr

theorem uBlrrrrllrrrrlrrrlrrllrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrll uBlrrrrllrrrrlrrrlrrllrrrll = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrlll_edge,aBlrrrrllrrrrlrrrlrrllrrrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrlll_ok,uBlrrrrllrrrrlrrrlrrllrrrllr_ok⟩

def aBlrrrrllrrrrlrrrlrrllrrrlr : Box := ⟨fun i => (#[1000,2211,2211,2607,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrl 1 2211 = aBlrrrrllrrrrlrrrlrrllrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrlr : Tree := .split 7 3993 (.split 5 3300 (.assign 1 4 [208440,208440,210867,203431,203431,100082] [-2427,-2427,0,-7436,-7436,-110785]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])) (.split 5 3300 (.assign 1 4 [208440,208440,210867,203431,203431,100082] [-2427,-2427,0,-7436,-7436,-110785]) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrlr uBlrrrrllrrrrlrrrlrrllrrrlr = true := by decide

def uBlrrrrllrrrrlrrrlrrllrrrl : Tree := .split 1 2211 uBlrrrrllrrrrlrrrlrrllrrrll uBlrrrrllrrrrlrrrlrrllrrrlr

theorem uBlrrrrllrrrrlrrrlrrllrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrl uBlrrrrllrrrrlrrrlrrllrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrll_edge,aBlrrrrllrrrrlrrrlrrllrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrll_ok,uBlrrrrllrrrrlrrrlrrllrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrrllrrrr : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrr 3 3003 = aBlrrrrllrrrrlrrrlrrllrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrrl : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrr 3 3201 = aBlrrrrllrrrrlrrrlrrllrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrrll : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrrl 1 2211 = aBlrrrrllrrrrlrrrlrrllrrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrrlll : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3201,3300,3300,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlll_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrrll 5 3300 = aBlrrrrllrrrrlrrrlrrllrrrrlll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrrllll : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3201,3300,3300,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrllll_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrrlll 7 3993 = aBlrrrrllrrrrlrrrlrrllrrrrllll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrrlllll : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3201,3300,3300,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlllll_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrrllll 2 2409 = aBlrrrrllrrrrlrrrlrrllrrrrlllll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrrllllll : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,2211,2409,3201,3300,3300,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrllllll_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrrlllll 0 1221 = aBlrrrrllrrrrlrrrlrrllrrrrllllll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrllllll : Tree := .split 1 2013 (.split 4 3135 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.split 4 3135 (.assign 1 3 [221736,230779,218729,218729,196912] [-4951,0,-12050,-12050,-29775]) (.split 1 2112 (.split 8 4092 (.split 2 2310 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 2 5 [133644,193108,195995,197006,165364,165364,145865] [-51513,-3898,-1011,0,-31642,-31642,-39292])) (.split 2 2310 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 1 3 [206692,218541,213583,203810,203810] [-11849,0,-4958,-14731,-14731]))) (.assign 1 3 [210084,213963,211811,201004,201004] [-3879,0,-2152,-12959,-12959])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrllllll_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrllllll uBlrrrrllrrrrlrrrlrrllrrrrllllll = true := by decide
#print axioms A023393M5.uBlrrrrllrrrrlrrrlrrllrrrrllllll_ok

def aBlrrrrllrrrrlrrrlrrllrrrrlllllr : Box := ⟨fun i => (#[1221,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3201,3300,3300,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlllllr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrrlllll 0 1221 = aBlrrrrllrrrrlrrrlrrllrrrrlllllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrrlllllrl : Box := ⟨fun i => (#[1221,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2013,2409,3201,3300,3300,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlllllrl_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrrlllllr 1 2013 = aBlrrrrllrrrrlrrrlrrllrrrrlllllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrlllllrl : Tree := .split 4 3135 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 3 [214996,230779,218729,218729,194348] [-9127,0,-12050,-12050,-29775])) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [133644,193108,195995,197006,165364,165364,145865] [-51513,-3898,-1011,0,-31642,-31642,-39292])) (.split 5 3234 (.assign 1 3 [205926,218913,211811,208269,208269] [-12987,0,-7102,-10644,-10644]) (.split 7 3894 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.split 3 3102 (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.assign 1 3 [209234,225379,222906,203810,203810] [-16145,0,-2473,-21569,-21569])) (.assign 2 5 [109987,195604,195995,196794,171408,171408,102807] [-40906,-1190,-799,0,-25386,-25386,-48086]))) (.split 5 3267 (.split 6 3894 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 1 3 [203862,220675,213583,207121,207121] [-16813,0,-7092,-13554,-13554])) (.assign 5 7 [72401,120136,120136,125581,127850,127850,127850,127850,127850] [-55449,-7714,-7714,-2269,0,0,0,0,0])) (.assign 5 7 [76909,116415,120136,125581,127850,127850,127850,127850,127850] [-50941,-11435,-7714,-2269,0,0,0,0,0]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrlllllrl_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlllllrl uBlrrrrllrrrrlrrrlrrllrrrrlllllrl = true := by decide

def aBlrrrrllrrrrlrrrlrrllrrrrlllllrr : Box := ⟨fun i => (#[1221,2013,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2409,3201,3300,3300,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlllllrr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrrlllllr 1 2013 = aBlrrrrllrrrrlrrrlrrllrrrrlllllrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrlllllrr : Tree := .split 4 3135 (.assign 1 3 [221736,230779,218729,218729,196912] [-4951,0,-12050,-12050,-29775]) (.split 1 2112 (.split 8 4092 (.split 3 3102 (.assign 1 3 [213067,222110,222443,201337,201337] [-9376,-333,0,-21106,-21106]) (.split 7 3894 (.assign 2 5 [110834,195604,195995,196588,171202,171202,125385] [-53315,-984,-593,0,-25386,-25386,-38764]) (.split 4 3201 (.assign 2 5 [113473,198243,198852,199863,165364,165364,139779] [-67709,-1620,-1011,0,-34499,-34499,-41403]) (.split 6 3894 (.assign 2 5 [109605,194375,195995,195995,171202,164728,139143] [-67073,-984,0,0,-24793,-30631,-37535]) (.assign 3 9 [86475,106202,106202,158945,158945,161971,123162,123162,123162,123162,123162] [-75496,-55769,-55769,-3026,-3026,0,-38809,-38809,-38809,-38809,-38809]))))) (.split 2 2310 (.split 7 3894 (.split 1 2046 (.assign 0 1 [404178,376295,329282] [0,-27883,-74896]) (.assign 1 5 [119583,150960,201709,198852,198852,117887,117887] [-31377,0,0,-2857,-2857,-33073,-33073])) (.split 1 2046 (.assign 0 1 [404178,376295,329282] [0,-27883,-74896]) (.split 6 3894 (.split 2 2244 (.assign 0 1 [402488,364534,341063] [0,-37954,-61425]) (.assign 1 3 [207488,215695,212498,202049,202049] [-8207,0,-3197,-13646,-13646])) (.split 4 3201 (.assign 1 3 [214194,221356,211811,211811,198955] [-5113,0,-9545,-9545,-20352]) (.assign 4 8 [67393,67393,120136,120136,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-5445,0,0,0,0,0,0]))))) (.assign 1 3 [206692,218541,213583,203810,203810] [-11849,0,-4958,-14731,-14731]))) (.assign 1 3 [210084,213963,211811,201004,201004] [-3879,0,-2152,-12959,-12959]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrlllllrr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlllllrr uBlrrrrllrrrrlrrrlrrllrrrrlllllrr = true := by decide

def uBlrrrrllrrrrlrrrlrrllrrrrlllllr : Tree := .split 1 2013 uBlrrrrllrrrrlrrrlrrllrrrrlllllrl uBlrrrrllrrrrlrrrlrrllrrrrlllllrr

theorem uBlrrrrllrrrrlrrrlrrllrrrrlllllr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlllllr uBlrrrrllrrrrlrrrlrrllrrrrlllllr = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrrlllllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrrlllllrl_edge,aBlrrrrllrrrrlrrrlrrllrrrrlllllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrrlllllrl_ok,uBlrrrrllrrrrlrrrlrrllrrrrlllllrr_ok⟩

def uBlrrrrllrrrrlrrrlrrllrrrrlllll : Tree := .split 0 1221 uBlrrrrllrrrrlrrrlrrllrrrrllllll uBlrrrrllrrrrlrrrlrrllrrrrlllllr

theorem uBlrrrrllrrrrlrrrlrrllrrrrlllll_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlllll uBlrrrrllrrrrlrrrlrrllrrrrlllll = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrrlllll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrrllllll_edge,aBlrrrrllrrrrlrrrlrrllrrrrlllllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrrllllll_ok,uBlrrrrllrrrrlrrrlrrllrrrrlllllr_ok⟩

def aBlrrrrllrrrrlrrrlrrllrrrrllllr : Box := ⟨fun i => (#[1000,1815,2409,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3201,3300,3300,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrllllr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrrllll 2 2409 = aBlrrrrllrrrrlrrrlrrllrrrrllllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrllllr : Tree := .assign 2 5 [138405,195995,195995,199893,165364,165364,125098] [-39224,-3898,-3898,0,-34529,-34529,-52531]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrllllr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrllllr uBlrrrrllrrrrlrrrlrrllrrrrllllr = true := by decide

def uBlrrrrllrrrrlrrrlrrllrrrrllll : Tree := .split 2 2409 uBlrrrrllrrrrlrrrlrrllrrrrlllll uBlrrrrllrrrrlrrrlrrllrrrrllllr

theorem uBlrrrrllrrrrlrrrlrrllrrrrllll_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrllll uBlrrrrllrrrrlrrrlrrllrrrrllll = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrrllll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrrlllll_edge,aBlrrrrllrrrrlrrrlrrllrrrrllllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrrlllll_ok,uBlrrrrllrrrrlrrrlrrllrrrrllllr_ok⟩

def aBlrrrrllrrrrlrrrlrrllrrrrlllr : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3201,3300,3300,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlllr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrrlll 7 3993 = aBlrrrrllrrrrlrrrlrrllrrrrlllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrllrrrrlllrl : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3201,3300,3300,3993,4092,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlllrl_edge : goLeft aBlrrrrllrrrrlrrrlrrllrrrrlllr 7 4092 = aBlrrrrllrrrrlrrrlrrllrrrrlllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrlllrl : Tree := .split 0 1221 (.split 2 2409 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 5 3234 (.assign 1 3 [211578,218913,211811,208269,208269] [-7335,0,-7102,-10644,-10644]) (.split 4 3135 (.assign 1 3 [221736,230779,218729,218729,196912] [-4951,0,-12050,-12050,-29775]) (.split 4 3201 (.assign 1 3 [212313,221356,211811,211811,198480] [-6519,0,-9545,-9545,-20352]) (.assign 4 8 [67393,72401,116415,123162,123162,123162,123162,123162,123162,123162] [-55769,-50761,-6747,0,0,0,0,0,0,0]))))) (.assign 2 5 [138405,195995,195995,199893,165364,157714,133496] [-47622,-3898,-3898,0,-34529,-42179,-52531])) (.split 2 2409 (.split 1 2013 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 4 3135 (.assign 1 3 [214996,230779,218729,218729,194348] [-9127,0,-12050,-12050,-29775]) (.split 5 3234 (.assign 1 3 [205926,218913,211811,208269,208269] [-12987,0,-7102,-10644,-10644]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [132667,192131,195995,197413,165771,158121,158121] [-63769,-4305,-1418,0,-31642,-38315,-38315])) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0]))))) (.split 5 3234 (.assign 1 3 [211578,218913,211811,208269,208269] [-7335,0,-7102,-10644,-10644]) (.split 4 3135 (.assign 1 3 [221736,230779,218729,218729,196912] [-4951,0,-12050,-12050,-29775]) (.split 4 3201 (.assign 1 3 [212313,221356,211811,211811,198480] [-6519,0,-9545,-9545,-20352]) (.assign 4 8 [67393,72401,116415,123162,123162,123162,123162,123162,123162,123162] [-55769,-50761,-6747,0,0,0,0,0,0,0]))))) (.assign 2 5 [138405,195995,195995,199893,165364,157714,133496] [-47622,-3898,-3898,0,-34529,-42179,-52531]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrlllrl_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlllrl uBlrrrrllrrrrlrrrlrrllrrrrlllrl = true := by decide

def aBlrrrrllrrrrlrrrlrrllrrrrlllrr : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3201,3795,4092,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3201,3300,3300,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlllrr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrrlllr 7 4092 = aBlrrrrllrrrrlrrrlrrllrrrrlllrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrlllrr : Tree := .split 0 1221 (.split 6 3894 (.split 2 2409 (.split 7 4158 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 5 3234 (.assign 1 3 [211578,218913,211811,208269,208269] [-7335,0,-7102,-10644,-10644]) (.assign 5 7 [72401,116415,125581,125581,127850,127850,127850,127850,127850] [-55449,-11435,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,116415,126893,126893,127850,127850,127850,127850,127850] [-60457,-11435,-957,-957,0,0,0,0,0])) (.split 7 4158 (.assign 2 5 [138405,195995,195995,198561,171202,150987,138914] [-53040,-2566,-2566,0,-27359,-47574,-52531]) (.assign 5 7 [67393,116415,126893,126893,127850,127850,127850,127850,127850] [-60457,-11435,-957,-957,0,0,0,0,0]))) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])) (.split 6 3894 (.split 2 2409 (.split 7 4158 (.split 1 2013 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 4 3135 (.assign 1 3 [214996,230779,218729,218729,194348] [-9127,0,-12050,-12050,-29775]) (.split 5 3234 (.assign 1 3 [205926,218913,211811,208269,208269] [-12987,0,-7102,-10644,-10644]) (.assign 5 7 [72401,116415,125581,125581,127850,127850,127850,127850,127850] [-55449,-11435,-2269,-2269,0,0,0,0,0])))) (.split 5 3234 (.assign 1 3 [211578,218913,211811,208269,208269] [-7335,0,-7102,-10644,-10644]) (.assign 5 7 [72401,116415,125581,125581,127850,127850,127850,127850,127850] [-55449,-11435,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,116415,126893,126893,127850,127850,127850,127850,127850] [-60457,-11435,-957,-957,0,0,0,0,0])) (.split 7 4158 (.assign 2 5 [138405,195995,195995,198561,171202,150987,138914] [-53040,-2566,-2566,0,-27359,-47574,-52531]) (.assign 5 7 [67393,116415,126893,126893,127850,127850,127850,127850,127850] [-60457,-11435,-957,-957,0,0,0,0,0]))) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrlllrr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlllrr uBlrrrrllrrrrlrrrlrrllrrrrlllrr = true := by decide

def uBlrrrrllrrrrlrrrlrrllrrrrlllr : Tree := .split 7 4092 uBlrrrrllrrrrlrrrlrrllrrrrlllrl uBlrrrrllrrrrlrrrlrrllrrrrlllrr

theorem uBlrrrrllrrrrlrrrlrrllrrrrlllr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlllr uBlrrrrllrrrrlrrrlrrllrrrrlllr = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrrlllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrrlllrl_edge,aBlrrrrllrrrrlrrrlrrllrrrrlllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrrlllrl_ok,uBlrrrrllrrrrlrrrlrrllrrrrlllrr_ok⟩

def uBlrrrrllrrrrlrrrlrrllrrrrlll : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrrllrrrrllll uBlrrrrllrrrrlrrrlrrllrrrrlllr

theorem uBlrrrrllrrrrlrrrlrrllrrrrlll_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlll uBlrrrrllrrrrlrrrlrrllrrrrlll = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrrlll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrrllll_edge,aBlrrrrllrrrrlrrrlrrllrrrrlllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrrllll_ok,uBlrrrrllrrrrlrrrlrrllrrrrlllr_ok⟩

def aBlrrrrllrrrrlrrrlrrllrrrrllr : Box := ⟨fun i => (#[1000,1815,2211,3003,3003,3300,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrllr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrrll 5 3300 = aBlrrrrllrrrrlrrrlrrllrrrrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrllr : Tree := .assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrllr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrllr uBlrrrrllrrrrlrrrlrrllrrrrllr = true := by decide

def uBlrrrrllrrrrlrrrlrrllrrrrll : Tree := .split 5 3300 uBlrrrrllrrrrlrrrlrrllrrrrlll uBlrrrrllrrrrlrrrlrrllrrrrllr

theorem uBlrrrrllrrrrlrrrlrrllrrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrll uBlrrrrllrrrrlrrrlrrllrrrrll = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrrlll_edge,aBlrrrrllrrrrlrrrlrrllrrrrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrrlll_ok,uBlrrrrllrrrrlrrrlrrllrrrrllr_ok⟩

def aBlrrrrllrrrrlrrrlrrllrrrrlr : Box := ⟨fun i => (#[1000,2211,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrrl 1 2211 = aBlrrrrllrrrrlrrrlrrllrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrlr : Tree := .split 5 3300 (.assign 1 3 [213963,213963,211811,201004,201004] [0,0,-2152,-12959,-12959]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrlr uBlrrrrllrrrrlrrrlrrllrrrrlr = true := by decide

def uBlrrrrllrrrrlrrrlrrllrrrrl : Tree := .split 1 2211 uBlrrrrllrrrrlrrrlrrllrrrrll uBlrrrrllrrrrlrrrlrrllrrrrlr

theorem uBlrrrrllrrrrlrrrlrrllrrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrl uBlrrrrllrrrrlrrrlrrllrrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrrll_edge,aBlrrrrllrrrrlrrrlrrllrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrrll_ok,uBlrrrrllrrrrlrrrlrrllrrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrrllrrrrr : Box := ⟨fun i => (#[1000,1815,2211,3201,3201,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrllrrrrr_edge : goRight aBlrrrrllrrrrlrrrlrrllrrrr 3 3201 = aBlrrrrllrrrrlrrrlrrllrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrllrrrrr : Tree := .assign 3 9 [103430,103430,103430,152452,152452,159199,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-6747,-6747,0,-36037,-36037,-36037,-36037,-36037]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrllrrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrrr uBlrrrrllrrrrlrrrlrrllrrrrr = true := by decide

def uBlrrrrllrrrrlrrrlrrllrrrr : Tree := .split 3 3201 uBlrrrrllrrrrlrrrlrrllrrrrl uBlrrrrllrrrrlrrrlrrllrrrrr

theorem uBlrrrrllrrrrlrrrlrrllrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrrr uBlrrrrllrrrrlrrrlrrllrrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrrl_edge,aBlrrrrllrrrrlrrrlrrllrrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrrl_ok,uBlrrrrllrrrrlrrrlrrllrrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrllrrr : Tree := .split 3 3003 uBlrrrrllrrrrlrrrlrrllrrrl uBlrrrrllrrrrlrrrlrrllrrrr

theorem uBlrrrrllrrrrlrrrlrrllrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrrr uBlrrrrllrrrrlrrrlrrllrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrrl_edge,aBlrrrrllrrrrlrrrlrrllrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrrl_ok,uBlrrrrllrrrrlrrrlrrllrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrllrr : Tree := .split 8 3993 uBlrrrrllrrrrlrrrlrrllrrl uBlrrrrllrrrrlrrrlrrllrrr

theorem uBlrrrrllrrrrlrrrlrrllrr_ok : check table5 aBlrrrrllrrrrlrrrlrrllrr uBlrrrrllrrrrlrrrlrrllrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrrl_edge,aBlrrrrllrrrrlrrrlrrllrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrrl_ok,uBlrrrrllrrrrlrrrlrrllrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrllr : Tree := .split 4 3003 uBlrrrrllrrrrlrrrlrrllrl uBlrrrrllrrrrlrrrlrrllrr

theorem uBlrrrrllrrrrlrrrlrrllr_ok : check table5 aBlrrrrllrrrrlrrrlrrllr uBlrrrrllrrrrlrrrlrrllr = true := by
  rw [uBlrrrrllrrrrlrrrlrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrllrl_edge,aBlrrrrllrrrrlrrrlrrllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrllrl_ok,uBlrrrrllrrrrlrrrlrrllrr_ok⟩

def uBlrrrrllrrrrlrrrlrrll : Tree := .split 2 2211 uBlrrrrllrrrrlrrrlrrlll uBlrrrrllrrrrlrrrlrrllr

theorem uBlrrrrllrrrrlrrrlrrll_ok : check table5 aBlrrrrllrrrrlrrrlrrll uBlrrrrllrrrrlrrrlrrll = true := by
  rw [uBlrrrrllrrrrlrrrlrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlll_edge,aBlrrrrllrrrrlrrrlrrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlll_ok,uBlrrrrllrrrrlrrrlrrllr_ok⟩

def aBlrrrrllrrrrlrrrlrrlr : Box := ⟨fun i => (#[1419,1815,1815,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlr_edge : goRight aBlrrrrllrrrrlrrrlrrl 0 1419 = aBlrrrrllrrrrlrrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrl : Box := ⟨fun i => (#[1419,1815,1815,2607,2607,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlr 4 3003 = aBlrrrrllrrrrlrrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrl : Tree := .assign 0 3 [217803,250618,250618,223956,223956] [-32815,0,0,-26662,-26662]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlrl uBlrrrrllrrrrlrrrlrrlrl = true := by decide

def aBlrrrrllrrrrlrrrlrrlrr : Box := ⟨fun i => (#[1419,1815,1815,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrr_edge : goRight aBlrrrrllrrrrlrrrlrrlr 4 3003 = aBlrrrrllrrrrlrrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrl : Box := ⟨fun i => (#[1419,1815,1815,2607,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlrr 3 3003 = aBlrrrrllrrrrlrrrlrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrl : Tree := .split 0 1617 (.split 2 2211 (.split 5 3300 (.assign 0 4 [147839,223956,223956,223956,176496,176496] [-76117,0,0,0,-47460,-47460]) (.split 8 3993 (.split 4 3201 (.assign 0 3 [242064,298775,298775,223956,169475] [-32815,0,0,-74819,-105404]) (.split 3 2805 (.assign 0 2 [283635,298775,298775,235373] [0,0,0,-48262]) (.split 8 3894 (.assign 3 4 [169628,177477,177888,171613,171613,171613] [-8260,-411,0,-6275,-6275,-6275]) (.assign 4 8 [67393,81005,116415,116415,120136,120136,120136,120136,120136,120136] [-52743,-39131,-3721,-3721,0,0,0,0,0,0])))) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]))) (.split 8 3993 (.split 1 2211 (.split 3 2805 (.assign 0 2 [263209,267735,267735,235373] [0,0,0,-27836]) (.assign 2 5 [126297,183182,190108,194006,165364,165364,165364] [-67709,-10824,-3898,0,-28642,-28642,-28642])) (.assign 1 6 [126297,126297,172103,190108,190108,143461,143461,143461] [-45806,-45806,0,0,0,-28642,-28642,-28642])) (.split 1 2211 (.split 5 3300 (.assign 0 4 [127229,203346,227854,227854,180394,180394] [-80015,-3898,0,0,-26850,-26850]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])) (.split 5 3300 (.assign 0 4 [127229,227854,227854,227854,201004,201004] [-100625,0,0,0,-26850,-26850]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]))))) (.assign 0 4 [189921,223956,223956,223956,158102,158102] [-34035,0,0,0,-65854,-65854])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrl uBlrrrrllrrrrlrrrlrrlrrl = true := by decide

def aBlrrrrllrrrrlrrrlrrlrrr : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrr_edge : goRight aBlrrrrllrrrrlrrrlrrlrr 3 3003 = aBlrrrrllrrrrlrrrlrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrrl : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlrrr 3 3201 = aBlrrrrllrrrrlrrrlrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrrll : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrll_edge : goLeft aBlrrrrllrrrrlrrrlrrlrrrl 2 2211 = aBlrrrrllrrrrlrrrlrrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrrlll : Box := ⟨fun i => (#[1419,1815,1815,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2013,2013,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlll_edge : goLeft aBlrrrrllrrrrlrrrlrrlrrrll 2 2013 = aBlrrrrllrrrrlrrrlrrlrrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrlll : Tree := .assign 0 1 [366175,348562,348562] [0,-17613,-17613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrlll_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlll uBlrrrrllrrrrlrrrlrrlrrrlll = true := by decide

def aBlrrrrllrrrrlrrrlrrlrrrllr : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrllr_edge : goRight aBlrrrrllrrrrlrrrlrrlrrrll 2 2013 = aBlrrrrllrrrrlrrrlrrlrrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrrllrl : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3201,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrllrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlrrrllr 8 3993 = aBlrrrrllrrrrlrrrlrrlrrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrllrl : Tree := .split 7 3894 (.assign 3 4 [174500,174500,177066,171202,171202,164032] [-2566,-2566,0,-5864,-5864,-13034]) (.split 4 3201 (.split 5 3300 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [170182,196397,208318,205292,205292,182617] [-32336,-11921,0,-3026,-3026,-19901])) (.assign 0 4 [116736,208318,208318,205292,205292,169011] [-68632,0,0,-3026,-3026,-16357])) (.assign 5 7 [81005,116415,120136,120136,127850,127850,127850,127850,127850] [-46845,-11435,-7714,-7714,0,0,0,0,0])) (.split 4 3300 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [155792,189827,205292,205292,188417,162203] [-38136,-11921,0,0,-13331,-31725])) (.split 5 3300 (.split 0 1617 (.split 2 2112 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979])) (.assign 0 4 [163612,205292,205292,205292,191961,191961] [-41680,0,0,0,-13331,-13331])) (.assign 4 8 [67393,81005,116415,120136,120136,120136,120136,120136,120136,120136] [-52743,-39131,-3721,0,0,0,0,0,0,0]))) (.assign 4 8 [81005,81005,116415,120136,120136,120136,120136,120136,120136,120136] [-39131,-39131,-3721,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrllrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrllrl uBlrrrrllrrrrlrrrlrrlrrrllrl = true := by decide

def aBlrrrrllrrrrlrrrlrrlrrrllrr : Box := ⟨fun i => (#[1419,1815,2013,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrllrr_edge : goRight aBlrrrrllrrrrlrrrlrrlrrrllr 8 3993 = aBlrrrrllrrrrlrrrlrrlrrrllrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrllrr : Tree := .split 5 3300 (.split 7 3993 (.split 0 1617 (.split 1 2013 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 2 2112 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979]))) (.assign 0 4 [163612,189827,205292,205292,188417,188417] [-38136,-11921,0,0,-13331,-13331])) (.split 0 1617 (.split 1 2013 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 2 2112 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979]))) (.assign 0 4 [163612,189827,205292,205292,188417,188417] [-38136,-11921,0,0,-13331,-13331]))) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrllrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrllrr uBlrrrrllrrrrlrrrlrrlrrrllrr = true := by decide

def uBlrrrrllrrrrlrrrlrrlrrrllr : Tree := .split 8 3993 uBlrrrrllrrrrlrrrlrrlrrrllrl uBlrrrrllrrrrlrrrlrrlrrrllrr

theorem uBlrrrrllrrrrlrrrlrrlrrrllr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrllr uBlrrrrllrrrrlrrrlrrlrrrllr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrrllrl_edge,aBlrrrrllrrrrlrrrlrrlrrrllrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrrllrl_ok,uBlrrrrllrrrrlrrrlrrlrrrllrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlrrrll : Tree := .split 2 2013 uBlrrrrllrrrrlrrrlrrlrrrlll uBlrrrrllrrrrlrrrlrrlrrrllr

theorem uBlrrrrllrrrrlrrrlrrlrrrll_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrll uBlrrrrllrrrrlrrrlrrlrrrll = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrrlll_edge,aBlrrrrllrrrrlrrrlrrlrrrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrrlll_ok,uBlrrrrllrrrrlrrrlrrlrrrllr_ok⟩

def aBlrrrrllrrrrlrrrlrrlrrrlr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlr_edge : goRight aBlrrrrllrrrrlrrrlrrlrrrl 2 2211 = aBlrrrrllrrrrlrrrlrrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrrlrl : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3201,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlrrrlr 8 3993 = aBlrrrrllrrrrlrrrlrrlrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrlrl : Tree := .assign 2 5 [126297,190108,190108,194006,165364,165364,165364] [-67709,-3898,-3898,0,-28642,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrlrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlrl uBlrrrrllrrrrlrrrlrrlrrrlrl = true := by decide

def aBlrrrrllrrrrlrrrlrrlrrrlrr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlrr_edge : goRight aBlrrrrllrrrrlrrrlrrlrrrlr 8 3993 = aBlrrrrllrrrrlrrrlrrlrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrrlrrl : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlrrl_edge : goLeft aBlrrrrllrrrrlrrrlrrlrrrlrr 1 2211 = aBlrrrrllrrrrlrrrlrrlrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrrlrrll : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3201,3300,3300,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlrrll_edge : goLeft aBlrrrrllrrrrlrrrlrrlrrrlrrl 5 3300 = aBlrrrrllrrrrlrrrlrrlrrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrlrrrlrrlrrrlrrlll : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3201,3300,3300,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlrrlll_edge : goLeft aBlrrrrllrrrrlrrrlrrlrrrlrrll 7 3993 = aBlrrrrllrrrrlrrrlrrlrrrlrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrlrrlll : Tree := .split 0 1617 (.split 2 2409 (.split 1 2013 (.split 4 3135 (.assign 0 4 [139904,216021,230779,218729,218729,162497] [-62118,-14758,0,-12050,-12050,-39525]) (.split 5 3234 (.assign 0 4 [136287,198532,216972,211811,206328,206328] [-80685,-18440,0,-5161,-10644,-10644]) (.split 8 4092 (.split 6 3894 (.assign 2 5 [111362,193108,195995,196794,171408,164238,138653] [-66583,-2772,-799,0,-25386,-31642,-39292]) (.split 3 3102 (.split 4 3201 (.assign 0 4 [134042,210159,223161,222110,206373,170092] [-69713,-13002,0,-1051,-16788,-33663]) (.assign 4 8 [67393,72401,120136,120136,123162,123162,123162,123162,123162,123162] [-55769,-50761,-3026,-3026,0,0,0,0,0,0])) (.split 4 3201 (.assign 2 5 [113473,198243,198852,200270,165771,165771,140186] [-68116,-2027,-1418,0,-34499,-34499,-41403]) (.assign 3 9 [86475,106202,111210,158945,158945,161971,123162,123162,123162,123162,123162] [-75496,-55769,-50761,-3026,-3026,0,-38809,-38809,-38809,-38809,-38809])))) (.split 5 3267 (.assign 0 4 [125447,194049,212489,211811,200707,200707] [-87042,-18440,0,-678,-11782,-11782]) (.split 7 3894 (.split 4 3201 (.assign 0 4 [126799,202916,221356,211811,211811,175530] [-75151,-18440,0,-9545,-9545,-26420]) (.assign 4 8 [67393,76909,116415,116415,125581,125581,125581,125581,125581,125581] [-58188,-48672,-9166,-9166,0,0,0,0,0,0])) (.assign 5 7 [76909,116415,120136,125581,127850,127850,127850,127850,127850] [-50941,-11435,-7714,-2269,0,0,0,0,0])))))) (.assign 0 4 [113338,204920,211811,211811,198480,198480] [-98101,-6519,0,0,-12959,-12959])) (.assign 2 5 [138405,195995,195995,199893,165364,165364,125098] [-39224,-3898,-3898,0,-34529,-34529,-52531])) (.assign 0 4 [163240,189455,211811,211811,194936,194936] [-44655,-18440,0,0,-12959,-12959])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrlrrlll_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlrrlll uBlrrrrllrrrrlrrrlrrlrrrlrrlll = true := by decide

def aBlrrrrllrrrrlrrrlrrlrrrlrrllr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3201,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3201,3300,3300,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlrrllr_edge : goRight aBlrrrrllrrrrlrrrlrrlrrrlrrll 7 3993 = aBlrrrrllrrrrlrrrlrrlrrrlrrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrlrrllr : Tree := .split 0 1617 (.split 2 2409 (.split 1 2013 (.split 4 3135 (.assign 0 4 [139904,216021,230779,218729,218729,162497] [-62118,-14758,0,-12050,-12050,-39525]) (.split 5 3234 (.assign 0 4 [136287,198532,216972,211811,206328,206328] [-80685,-18440,0,-5161,-10644,-10644]) (.split 8 4092 (.split 4 3201 (.assign 0 4 [126799,202916,221356,211811,211811,175530] [-75151,-18440,0,-9545,-9545,-26420]) (.assign 4 8 [67393,72401,116415,123162,123162,123162,123162,123162,123162,123162] [-55769,-50761,-6747,0,0,0,0,0,0,0])) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0])))) (.assign 0 4 [113338,204920,211811,211811,198480,198480] [-98101,-6519,0,0,-12959,-12959])) (.split 7 4092 (.assign 2 5 [138405,195995,195995,199893,165364,157714,133496] [-47622,-3898,-3898,0,-34529,-42179,-52531]) (.split 1 2013 (.split 8 4158 (.assign 2 5 [145521,195995,195995,199893,165364,152319,152319] [-54372,-3898,-3898,0,-34529,-47574,-47574]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])) (.assign 0 4 [115992,207574,216747,214465,201134,201134] [-100755,-9173,0,-2282,-15613,-15613])))) (.assign 0 4 [163240,189455,211811,211811,194936,194936] [-44655,-18440,0,0,-12959,-12959])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrlrrllr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlrrllr uBlrrrrllrrrrlrrrlrrlrrrlrrllr = true := by decide

def uBlrrrrllrrrrlrrrlrrlrrrlrrll : Tree := .split 7 3993 uBlrrrrllrrrrlrrrlrrlrrrlrrlll uBlrrrrllrrrrlrrrlrrlrrrlrrllr

theorem uBlrrrrllrrrrlrrrlrrlrrrlrrll_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlrrll uBlrrrrllrrrrlrrrlrrlrrrlrrll = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrrrlrrll,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrrlrrlll_edge,aBlrrrrllrrrrlrrrlrrlrrrlrrllr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrrlrrlll_ok,uBlrrrrllrrrrlrrrlrrlrrrlrrllr_ok⟩

def aBlrrrrllrrrrlrrrlrrlrrrlrrlr : Box := ⟨fun i => (#[1419,1815,2211,3003,3003,3300,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlrrlr_edge : goRight aBlrrrrllrrrrlrrrlrrlrrrlrrl 5 3300 = aBlrrrrllrrrrlrrrlrrlrrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrlrrlr : Tree := .assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrlrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlrrlr uBlrrrrllrrrrlrrrlrrlrrrlrrlr = true := by decide

def uBlrrrrllrrrrlrrrlrrlrrrlrrl : Tree := .split 5 3300 uBlrrrrllrrrrlrrrlrrlrrrlrrll uBlrrrrllrrrrlrrrlrrlrrrlrrlr

theorem uBlrrrrllrrrrlrrrlrrlrrrlrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlrrl uBlrrrrllrrrrlrrrlrrlrrrlrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrrlrrll_edge,aBlrrrrllrrrrlrrrlrrlrrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrrlrrll_ok,uBlrrrrllrrrrlrrrlrrlrrrlrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrrlrrrlrrr : Box := ⟨fun i => (#[1419,2211,2211,3003,3003,3201,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3201,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrlrrr_edge : goRight aBlrrrrllrrrrlrrrlrrlrrrlrr 1 2211 = aBlrrrrllrrrrlrrrlrrlrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrlrrr : Tree := .split 5 3300 (.assign 0 4 [113338,213963,213963,211811,201004,201004] [-100625,0,0,-2152,-12959,-12959]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrlrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlrrr uBlrrrrllrrrrlrrrlrrlrrrlrrr = true := by decide

def uBlrrrrllrrrrlrrrlrrlrrrlrr : Tree := .split 1 2211 uBlrrrrllrrrrlrrrlrrlrrrlrrl uBlrrrrllrrrrlrrrlrrlrrrlrrr

theorem uBlrrrrllrrrrlrrrlrrlrrrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlrr uBlrrrrllrrrrlrrrlrrlrrrlrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrrlrrl_edge,aBlrrrrllrrrrlrrrlrrlrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrrlrrl_ok,uBlrrrrllrrrrlrrrlrrlrrrlrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlrrrlr : Tree := .split 8 3993 uBlrrrrllrrrrlrrrlrrlrrrlrl uBlrrrrllrrrrlrrrlrrlrrrlrr

theorem uBlrrrrllrrrrlrrrlrrlrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrlr uBlrrrrllrrrrlrrrlrrlrrrlr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrrlrl_edge,aBlrrrrllrrrrlrrrlrrlrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrrlrl_ok,uBlrrrrllrrrrlrrrlrrlrrrlrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlrrrl : Tree := .split 2 2211 uBlrrrrllrrrrlrrrlrrlrrrll uBlrrrrllrrrrlrrrlrrlrrrlr

theorem uBlrrrrllrrrrlrrrlrrlrrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrl uBlrrrrllrrrrlrrrlrrlrrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrrll_edge,aBlrrrrllrrrrlrrrlrrlrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrrll_ok,uBlrrrrllrrrrlrrrlrrlrrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrrlrrrr : Box := ⟨fun i => (#[1419,1815,1815,3201,3201,3201,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrlrrrr_edge : goRight aBlrrrrllrrrrlrrrlrrlrrr 3 3201 = aBlrrrrllrrrrlrrrlrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrlrrrr : Tree := .assign 3 9 [103430,103430,103430,152452,152452,152452,116415,116415,116415,116415,116415] [-49022,-49022,-49022,0,0,0,-36037,-36037,-36037,-36037,-36037]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrlrrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrrr uBlrrrrllrrrrlrrrlrrlrrrr = true := by decide

def uBlrrrrllrrrrlrrrlrrlrrr : Tree := .split 3 3201 uBlrrrrllrrrrlrrrlrrlrrrl uBlrrrrllrrrrlrrrlrrlrrrr

theorem uBlrrrrllrrrrlrrrlrrlrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrrr uBlrrrrllrrrrlrrrlrrlrrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrrl_edge,aBlrrrrllrrrrlrrrlrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrrl_ok,uBlrrrrllrrrrlrrrlrrlrrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlrr : Tree := .split 3 3003 uBlrrrrllrrrrlrrrlrrlrrl uBlrrrrllrrrrlrrrlrrlrrr

theorem uBlrrrrllrrrrlrrrlrrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrrlrr uBlrrrrllrrrrlrrrlrrlrr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrrl_edge,aBlrrrrllrrrrlrrrlrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrrl_ok,uBlrrrrllrrrrlrrrlrrlrrr_ok⟩

def uBlrrrrllrrrrlrrrlrrlr : Tree := .split 4 3003 uBlrrrrllrrrrlrrrlrrlrl uBlrrrrllrrrrlrrrlrrlrr

theorem uBlrrrrllrrrrlrrrlrrlr_ok : check table5 aBlrrrrllrrrrlrrrlrrlr uBlrrrrllrrrrlrrrlrrlr = true := by
  rw [uBlrrrrllrrrrlrrrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrlrl_edge,aBlrrrrllrrrrlrrrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrlrl_ok,uBlrrrrllrrrrlrrrlrrlrr_ok⟩

def uBlrrrrllrrrrlrrrlrrl : Tree := .split 0 1419 uBlrrrrllrrrrlrrrlrrll uBlrrrrllrrrrlrrrlrrlr

theorem uBlrrrrllrrrrlrrrlrrl_ok : check table5 aBlrrrrllrrrrlrrrlrrl uBlrrrrllrrrrlrrrlrrl = true := by
  rw [uBlrrrrllrrrrlrrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrll_edge,aBlrrrrllrrrrlrrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrll_ok,uBlrrrrllrrrrlrrrlrrlr_ok⟩

def aBlrrrrllrrrrlrrrlrrr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3201,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrlrrr_edge : goRight aBlrrrrllrrrrlrrrlrr 6 3993 = aBlrrrrllrrrrlrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrlrrr : Tree := .assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrlrrr_ok : check table5 aBlrrrrllrrrrlrrrlrrr uBlrrrrllrrrrlrrrlrrr = true := by decide

def uBlrrrrllrrrrlrrrlrr : Tree := .split 6 3993 uBlrrrrllrrrrlrrrlrrl uBlrrrrllrrrrlrrrlrrr

theorem uBlrrrrllrrrrlrrrlrr_ok : check table5 aBlrrrrllrrrrlrrrlrr uBlrrrrllrrrrlrrrlrr = true := by
  rw [uBlrrrrllrrrrlrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrrl_edge,aBlrrrrllrrrrlrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrrl_ok,uBlrrrrllrrrrlrrrlrrr_ok⟩

def uBlrrrrllrrrrlrrrlr : Tree := .split 6 3795 uBlrrrrllrrrrlrrrlrl uBlrrrrllrrrrlrrrlrr

theorem uBlrrrrllrrrrlrrrlr_ok : check table5 aBlrrrrllrrrrlrrrlr uBlrrrrllrrrrlrrrlr = true := by
  rw [uBlrrrrllrrrrlrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrlrl_edge,aBlrrrrllrrrrlrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrlrl_ok,uBlrrrrllrrrrlrrrlrr_ok⟩

def uBlrrrrllrrrrlrrrl : Tree := .split 5 3201 uBlrrrrllrrrrlrrrll uBlrrrrllrrrrlrrrlr

theorem uBlrrrrllrrrrlrrrl_ok : check table5 aBlrrrrllrrrrlrrrl uBlrrrrllrrrrlrrrl = true := by
  rw [uBlrrrrllrrrrlrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrll_edge,aBlrrrrllrrrrlrrrlr_edge]
  exact ⟨uBlrrrrllrrrrlrrrll_ok,uBlrrrrllrrrrlrrrlr_ok⟩

def aBlrrrrllrrrrlrrrr : Box := ⟨fun i => (#[1815,1815,1815,2607,2607,3003,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrlrrrr_edge : goRight aBlrrrrllrrrrlrrr 0 1815 = aBlrrrrllrrrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrlrrrr : Tree := .split 0 2211 (.split 6 3795 (.split 1 2211 (.split 4 3003 (.assign 0 5 [231791,231791,231791,223956,223956,158102,34234] [0,0,0,-7835,-7835,-73689,-197557]) (.split 2 2211 (.split 3 3003 (.assign 0 4 [223956,223956,223956,223956,158102,158102] [0,0,0,0,-65854,-65854]) (.split 3 3201 (.assign 0 4 [193371,193371,193371,193371,158102,158102] [0,0,0,0,-35269,-35269]) (.split 8 3993 (.assign 3 4 [176779,176779,176779,175977,165364,165364] [0,0,0,-802,-11415,-11415]) (.split 6 3597 (.assign 0 5 [158102,158102,158102,190108,190108,190108,145726] [-32006,-32006,-32006,0,0,0,-44382]) (.assign 3 9 [103430,103430,103430,142405,152452,159199,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-6747,0,-36037,-36037,-36037,-36037,-36037]))))) (.assign 0 4 [158102,158102,189607,189607,189607,189607] [-31505,-31505,0,0,0,0]))) (.assign 0 5 [88651,189607,189607,190108,190108,190108,66240] [-32006,-501,-501,0,0,0,-54417])) (.split 5 3201 (.assign 0 4 [193371,193371,193371,193371,193371,193371] [0,0,0,0,0,0]) (.split 4 3003 (.assign 0 4 [231791,231791,231791,223956,223956,158102] [0,0,0,-7835,-7835,-73689]) (.split 4 3201 (.assign 0 4 [193371,193371,193371,193371,193371,158102] [0,0,0,0,0,-35269]) (.split 3 3003 (.assign 0 4 [223956,223956,223956,223956,158102,158102] [0,0,0,0,-65854,-65854]) (.split 3 3201 (.assign 0 4 [193371,193371,193371,193371,158102,158102] [0,0,0,0,-35269,-35269]) (.assign 3 9 [103430,103430,103430,152452,152452,152452,116415,116415,116415,116415,116415] [-49022,-49022,-49022,0,0,0,-36037,-36037,-36037,-36037,-36037]))))))) (.assign 0 4 [189607,189607,189607,189607,189607,189607] [0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrlrrrr_ok : check table5 aBlrrrrllrrrrlrrrr uBlrrrrllrrrrlrrrr = true := by decide

def uBlrrrrllrrrrlrrr : Tree := .split 0 1815 uBlrrrrllrrrrlrrrl uBlrrrrllrrrrlrrrr

theorem uBlrrrrllrrrrlrrr_ok : check table5 aBlrrrrllrrrrlrrr uBlrrrrllrrrrlrrr = true := by
  rw [uBlrrrrllrrrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrrl_edge,aBlrrrrllrrrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrrl_ok,uBlrrrrllrrrrlrrrr_ok⟩

def uBlrrrrllrrrrlrr : Tree := .split 5 3003 uBlrrrrllrrrrlrrl uBlrrrrllrrrrlrrr

theorem uBlrrrrllrrrrlrr_ok : check table5 aBlrrrrllrrrrlrr uBlrrrrllrrrrlrr = true := by
  rw [uBlrrrrllrrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrlrrl_edge,aBlrrrrllrrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrlrrl_ok,uBlrrrrllrrrrlrrr_ok⟩

def uBlrrrrllrrrrlr : Tree := .split 1 1815 uBlrrrrllrrrrlrl uBlrrrrllrrrrlrr

theorem uBlrrrrllrrrrlr_ok : check table5 aBlrrrrllrrrrlr uBlrrrrllrrrrlr = true := by
  rw [uBlrrrrllrrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrlrl_edge,aBlrrrrllrrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrlrl_ok,uBlrrrrllrrrrlrr_ok⟩

def uBlrrrrllrrrrl : Tree := .split 7 3795 uBlrrrrllrrrrll uBlrrrrllrrrrlr

theorem uBlrrrrllrrrrl_ok : check table5 aBlrrrrllrrrrl uBlrrrrllrrrrl = true := by
  rw [uBlrrrrllrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrll_edge,aBlrrrrllrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrll_ok,uBlrrrrllrrrrlr_ok⟩

def aBlrrrrllrrrrr : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrr_edge : goRight aBlrrrrllrrrr 5 3399 = aBlrrrrllrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrl : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrl_edge : goLeft aBlrrrrllrrrrr 5 3795 = aBlrrrrllrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3795,3795,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrll_edge : goLeft aBlrrrrllrrrrrl 1 1815 = aBlrrrrllrrrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlll_edge : goLeft aBlrrrrllrrrrrll 6 3795 = aBlrrrrllrrrrrlll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllll_edge : goLeft aBlrrrrllrrrrrlll 4 3201 = aBlrrrrllrrrrrllll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllll : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2211,3201,3201,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllll_edge : goLeft aBlrrrrllrrrrrllll 2 2211 = aBlrrrrllrrrrrlllll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllll : Tree := .assign 0 1 [371450,371450,325490] [0,0,-45960]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllll_ok : check table5 aBlrrrrllrrrrrlllll uBlrrrrllrrrrrlllll = true := by decide

def aBlrrrrllrrrrrllllr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllr_edge : goRight aBlrrrrllrrrrrllll 2 2211 = aBlrrrrllrrrrrllllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3795,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrl_edge : goLeft aBlrrrrllrrrrrllllr 7 3795 = aBlrrrrllrrrrrllllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrl : Tree := .split 2 2409 (.split 1 1419 (.assign 0 1 [497582,497582,302328] [0,0,-195254]) (.split 0 1419 (.assign 0 1 [418646,418218,302328] [0,-428,-116318]) (.split 4 2904 (.assign 0 3 [301900,301900,326580,238761,238761] [-24680,-24680,0,-87819,-87819]) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 3 [301900,301900,340755,211811,211811] [-38855,-38855,0,-128944,-128944]))))) (.assign 2 5 [135851,164649,164649,169755,169755,169755,102360] [-16486,-5106,-5106,0,0,0,-49977])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrl_ok : check table5 aBlrrrrllrrrrrllllrl uBlrrrrllrrrrrllllrl = true := by decide

def aBlrrrrllrrrrrllllrr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrr_edge : goRight aBlrrrrllrrrrrllllr 7 3795 = aBlrrrrllrrrrrllllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrrl : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrl_edge : goLeft aBlrrrrllrrrrrllllrr 5 3597 = aBlrrrrllrrrrrllllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrrll : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrll_edge : goLeft aBlrrrrllrrrrrllllrrl 1 1419 = aBlrrrrllrrrrrllllrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrll : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrll_ok : check table5 aBlrrrrllrrrrrllllrrll uBlrrrrllrrrrrllllrrll = true := by decide

def aBlrrrrllrrrrrllllrrlr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlr_edge : goRight aBlrrrrllrrrrrllllrrl 1 1419 = aBlrrrrllrrrrrllllrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrrlrl : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3597,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrl_edge : goLeft aBlrrrrllrrrrrllllrrlr 8 3993 = aBlrrrrllrrrrrllllrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrlrl : Tree := .assign 2 5 [137345,183151,183151,192105,173603,152415,152415] [-54760,-8954,-8954,0,-18502,-39690,-39690]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrlrl_ok : check table5 aBlrrrrllrrrrrllllrrlrl uBlrrrrllrrrrrllllrrlrl = true := by decide

def aBlrrrrllrrrrrllllrrlrr : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrr_edge : goRight aBlrrrrllrrrrrllllrrlr 8 3993 = aBlrrrrllrrrrrllllrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrrlrrl : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrl_edge : goLeft aBlrrrrllrrrrrllllrrlrr 0 1419 = aBlrrrrllrrrrrllllrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrrlrrll : Box := ⟨fun i => (#[1000,1419,2211,2607,2607,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2409,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrll_edge : goLeft aBlrrrrllrrrrrllllrrlrrl 2 2409 = aBlrrrrllrrrrrllllrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrlrrll : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrlrrll_ok : check table5 aBlrrrrllrrrrrllllrrlrrll uBlrrrrllrrrrrllllrrlrrll = true := by decide

def aBlrrrrllrrrrrllllrrlrrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrlr_edge : goRight aBlrrrrllrrrrrllllrrlrrl 2 2409 = aBlrrrrllrrrrrllllrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrrlrrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2607,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,2904,2904,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrlrl_edge : goLeft aBlrrrrllrrrrrllllrrlrrlr 4 2904 = aBlrrrrllrrrrrllllrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrlrrlrl : Tree := .split 8 4092 (.assign 2 5 [161749,183151,183151,192105,173603,140448,140448] [-30356,-8954,-8954,0,-18502,-51657,-51657]) (.split 7 3993 (.split 6 3597 (.assign 2 5 [158156,186954,186954,183151,183151,143461,103195] [-17321,0,0,-3803,-3803,-43493,-72282]) (.assign 5 7 [91390,106368,116415,125581,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-2269,0,0,0,0,0])) (.split 0 1221 (.split 6 3597 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 4 2739 (.assign 0 3 [226752,291182,277435,257368,257368] [-64430,0,-13747,-33814,-33814]) (.split 6 3498 (.assign 1 4 [123452,218790,223802,223802,186605,186605] [-95338,0,0,0,-32185,-32185]) (.assign 5 7 [91390,99654,123162,125581,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-2269,0,0,0,0,0])))) (.assign 5 7 [91390,106368,123162,125581,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-2269,0,0,0,0,0])) (.assign 0 3 [245889,274716,294677,234042,234042] [-48788,-19961,0,-60635,-60635])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrlrrlrl_ok : check table5 aBlrrrrllrrrrrllllrrlrrlrl uBlrrrrllrrrrrllllrrlrrlrl = true := by decide

def aBlrrrrllrrrrrllllrrlrrlrr : Box := ⟨fun i => (#[1000,1419,2409,2607,2904,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrlrr_edge : goRight aBlrrrrllrrrrrllllrrlrrlr 4 2904 = aBlrrrrllrrrrrllllrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrrlrrlrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2904,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3597,3795,4092,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrlrrl_edge : goLeft aBlrrrrllrrrrrllllrrlrrlrr 8 4092 = aBlrrrrllrrrrrllllrrlrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrlrrlrrl : Tree := .assign 2 5 [146936,168338,186792,186558,173837,140682,140682] [-30590,-9188,0,-234,-12955,-36844,-36844]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrlrrlrrl_ok : check table5 aBlrrrrllrrrrrllllrrlrrlrrl uBlrrrrllrrrrrllllrrlrrlrrl = true := by decide

def aBlrrrrllrrrrrllllrrlrrlrrr : Box := ⟨fun i => (#[1000,1419,2409,2607,2904,3399,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrlrrr_edge : goRight aBlrrrrllrrrrrllllrrlrrlrr 8 4092 = aBlrrrrllrrrrrllllrrlrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrllllrrlrrlrrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,2904,3399,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,2904,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrlrrrl_edge : goLeft aBlrrrrllrrrrrllllrrlrrlrrr 3 2904 = aBlrrrrllrrrrrllllrrlrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrlrrlrrrl : Tree := .split 6 3597 (.split 7 3993 (.assign 2 5 [149993,178791,193768,186558,186558,146868,106602] [-20728,-3407,0,-7210,-7210,-35330,-64119]) (.split 5 3498 (.split 0 1221 (.split 8 4158 (.assign 2 5 [149846,174736,195842,190993,186558,126244,126244] [-28297,-3407,0,-4849,-9284,-51899,-51899]) (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 4 3036 (.split 6 3498 (.assign 2 5 [165341,177716,201453,193011,193011,116066,116066] [-13769,-1394,0,-8442,-8442,-63044,-63044]) (.assign 5 7 [91390,99654,123162,126893,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-957,0,0,0,0,0])) (.split 6 3498 (.assign 2 5 [154796,167171,197417,190993,190993,114672,114672] [-12375,0,0,-6424,-6424,-52499,-52499]) (.assign 5 7 [91390,99654,123162,126893,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-957,0,0,0,0,0])))))) (.split 8 4158 (.assign 2 5 [149846,174736,195842,190993,186558,126244,126244] [-28297,-3407,0,-4849,-9284,-51899,-51899]) (.split 1 1617 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 1 [456146,460088,274716] [-3942,0,-185372])) (.split 3 2739 (.assign 0 2 [265553,278173,277435,244359] [-12620,0,-738,-33814]) (.split 4 3036 (.assign 0 3 [211393,277435,281643,234042,188804] [-48788,-4208,0,-47601,-71377]) (.split 7 4092 (.assign 2 5 [140840,182124,195842,190993,186558,141916,117698] [-31824,-722,0,-4849,-9284,-40930,-54966]) (.split 6 3498 (.split 7 4158 (.assign 2 5 [140353,181637,197417,190993,190993,133922,121849] [-35975,0,0,-6424,-6424,-47715,-54479]) (.assign 5 7 [91390,91390,126893,126893,127850,127850,127850,127850,127850] [-36460,-36460,-957,-957,0,0,0,0,0])) (.assign 5 7 [91390,99654,125581,126893,127850,127850,127850,127850,127850] [-36460,-28196,-2269,-957,0,0,0,0,0])))))))) (.assign 5 7 [99654,99654,123162,125581,127850,127850,127850,127850,127850] [-28196,-28196,-4688,-2269,0,0,0,0,0]))) (.assign 5 7 [91390,106368,116415,125581,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-2269,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrlrrlrrrl_ok : check table5 aBlrrrrllrrrrrllllrrlrrlrrrl uBlrrrrllrrrrrllllrrlrrlrrrl = true := by decide

def aBlrrrrllrrrrrllllrrlrrlrrrr : Box := ⟨fun i => (#[1000,1419,2409,2904,2904,3399,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrlrrrr_edge : goRight aBlrrrrllrrrrrllllrrlrrlrrr 3 2904 = aBlrrrrllrrrrrllllrrlrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrlrrlrrrr : Tree := .split 6 3597 (.assign 2 5 [141233,193768,193768,186558,186558,138409,138409] [-52535,0,0,-7210,-7210,-55359,-55359]) (.assign 5 7 [91390,106368,116415,125581,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-2269,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrlrrlrrrr_ok : check table5 aBlrrrrllrrrrrllllrrlrrlrrrr uBlrrrrllrrrrrllllrrlrrlrrrr = true := by decide

def uBlrrrrllrrrrrllllrrlrrlrrr : Tree := .split 3 2904 uBlrrrrllrrrrrllllrrlrrlrrrl uBlrrrrllrrrrrllllrrlrrlrrrr

theorem uBlrrrrllrrrrrllllrrlrrlrrr_ok : check table5 aBlrrrrllrrrrrllllrrlrrlrrr uBlrrrrllrrrrrllllrrlrrlrrr = true := by
  rw [uBlrrrrllrrrrrllllrrlrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrrlrrlrrrl_edge,aBlrrrrllrrrrrllllrrlrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrrllllrrlrrlrrrl_ok,uBlrrrrllrrrrrllllrrlrrlrrrr_ok⟩

def uBlrrrrllrrrrrllllrrlrrlrr : Tree := .split 8 4092 uBlrrrrllrrrrrllllrrlrrlrrl uBlrrrrllrrrrrllllrrlrrlrrr

theorem uBlrrrrllrrrrrllllrrlrrlrr_ok : check table5 aBlrrrrllrrrrrllllrrlrrlrr uBlrrrrllrrrrrllllrrlrrlrr = true := by
  rw [uBlrrrrllrrrrrllllrrlrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrrlrrlrrl_edge,aBlrrrrllrrrrrllllrrlrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrrllllrrlrrlrrl_ok,uBlrrrrllrrrrrllllrrlrrlrrr_ok⟩

def uBlrrrrllrrrrrllllrrlrrlr : Tree := .split 4 2904 uBlrrrrllrrrrrllllrrlrrlrl uBlrrrrllrrrrrllllrrlrrlrr

theorem uBlrrrrllrrrrrllllrrlrrlr_ok : check table5 aBlrrrrllrrrrrllllrrlrrlr uBlrrrrllrrrrrllllrrlrrlr = true := by
  rw [uBlrrrrllrrrrrllllrrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrrlrrlrl_edge,aBlrrrrllrrrrrllllrrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrrllllrrlrrlrl_ok,uBlrrrrllrrrrrllllrrlrrlrr_ok⟩

def uBlrrrrllrrrrrllllrrlrrl : Tree := .split 2 2409 uBlrrrrllrrrrrllllrrlrrll uBlrrrrllrrrrrllllrrlrrlr

theorem uBlrrrrllrrrrrllllrrlrrl_ok : check table5 aBlrrrrllrrrrrllllrrlrrl uBlrrrrllrrrrrllllrrlrrl = true := by
  rw [uBlrrrrllrrrrrllllrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrrlrrll_edge,aBlrrrrllrrrrrllllrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrrllllrrlrrll_ok,uBlrrrrllrrrrrllllrrlrrlr_ok⟩

def aBlrrrrllrrrrrllllrrlrrr : Box := ⟨fun i => (#[1419,1419,2211,2607,2607,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrlrrr_edge : goRight aBlrrrrllrrrrrllllrrlrr 0 1419 = aBlrrrrllrrrrrllllrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrlrrr : Tree := .split 4 2904 (.assign 0 3 [274716,274716,294677,234042,234042] [-19961,-19961,0,-60635,-60635]) (.split 3 2904 (.split 0 1617 (.split 7 3993 (.split 1 1617 (.split 6 3597 (.split 2 2409 (.assign 0 3 [308064,308064,332744,238761,161340] [-24680,-24680,0,-93983,-171404]) (.assign 2 5 [149993,178791,193768,186558,186558,146868,106602] [-20728,-3407,0,-7210,-7210,-35330,-64119])) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])) (.assign 0 3 [241139,277435,281643,234042,156621] [-19961,-4208,0,-47601,-104479])) (.split 1 1617 (.split 6 3597 (.split 1 1518 (.assign 0 1 [457696,457696,274716] [0,0,-182980]) (.assign 0 3 [256108,277080,287986,234042,156621] [-19961,-10906,0,-53944,-119448])) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])) (.assign 0 3 [241139,277435,281643,234042,156621] [-19961,-4208,0,-47601,-104479]))) (.assign 0 3 [277435,277435,281643,234042,177164] [-4208,-4208,0,-47601,-104479])) (.split 0 1617 (.split 7 3993 (.split 2 2409 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 2 5 [134257,186792,186792,186558,173837,158438,118172] [-32298,0,0,-234,-12955,-28354,-48383])) (.split 2 2409 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 6 3597 (.assign 2 5 [141233,193768,193768,186558,186558,138409,138409] [-52535,0,0,-7210,-7210,-55359,-55359]) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])))) (.assign 0 3 [277435,277435,316290,211811,211811] [-38855,-38855,0,-104479,-104479])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrlrrr_ok : check table5 aBlrrrrllrrrrrllllrrlrrr uBlrrrrllrrrrrllllrrlrrr = true := by decide

def uBlrrrrllrrrrrllllrrlrr : Tree := .split 0 1419 uBlrrrrllrrrrrllllrrlrrl uBlrrrrllrrrrrllllrrlrrr

theorem uBlrrrrllrrrrrllllrrlrr_ok : check table5 aBlrrrrllrrrrrllllrrlrr uBlrrrrllrrrrrllllrrlrr = true := by
  rw [uBlrrrrllrrrrrllllrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrrlrrl_edge,aBlrrrrllrrrrrllllrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrrllllrrlrrl_ok,uBlrrrrllrrrrrllllrrlrrr_ok⟩

def uBlrrrrllrrrrrllllrrlr : Tree := .split 8 3993 uBlrrrrllrrrrrllllrrlrl uBlrrrrllrrrrrllllrrlrr

theorem uBlrrrrllrrrrrllllrrlr_ok : check table5 aBlrrrrllrrrrrllllrrlr uBlrrrrllrrrrrllllrrlr = true := by
  rw [uBlrrrrllrrrrrllllrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrrlrl_edge,aBlrrrrllrrrrrllllrrlrr_edge]
  exact ⟨uBlrrrrllrrrrrllllrrlrl_ok,uBlrrrrllrrrrrllllrrlrr_ok⟩

def uBlrrrrllrrrrrllllrrl : Tree := .split 1 1419 uBlrrrrllrrrrrllllrrll uBlrrrrllrrrrrllllrrlr

theorem uBlrrrrllrrrrrllllrrl_ok : check table5 aBlrrrrllrrrrrllllrrl uBlrrrrllrrrrrllllrrl = true := by
  rw [uBlrrrrllrrrrrllllrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrrll_edge,aBlrrrrllrrrrrllllrrlr_edge]
  exact ⟨uBlrrrrllrrrrrllllrrll_ok,uBlrrrrllrrrrrllllrrlr_ok⟩

def aBlrrrrllrrrrrllllrrr : Box := ⟨fun i => (#[1000,1000,2211,2607,2607,3597,3597,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3201,3201,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllllrrr_edge : goRight aBlrrrrllrrrrrllllrr 5 3597 = aBlrrrrllrrrrrllllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllllrrr : Tree := .assign 5 7 [106368,106368,116415,116415,127850,127850,127850,127850,127850] [-21482,-21482,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllllrrr_ok : check table5 aBlrrrrllrrrrrllllrrr uBlrrrrllrrrrrllllrrr = true := by decide

def uBlrrrrllrrrrrllllrr : Tree := .split 5 3597 uBlrrrrllrrrrrllllrrl uBlrrrrllrrrrrllllrrr

theorem uBlrrrrllrrrrrllllrr_ok : check table5 aBlrrrrllrrrrrllllrr uBlrrrrllrrrrrllllrr = true := by
  rw [uBlrrrrllrrrrrllllrr,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrrl_edge,aBlrrrrllrrrrrllllrrr_edge]
  exact ⟨uBlrrrrllrrrrrllllrrl_ok,uBlrrrrllrrrrrllllrrr_ok⟩

def uBlrrrrllrrrrrllllr : Tree := .split 7 3795 uBlrrrrllrrrrrllllrl uBlrrrrllrrrrrllllrr

theorem uBlrrrrllrrrrrllllr_ok : check table5 aBlrrrrllrrrrrllllr uBlrrrrllrrrrrllllr = true := by
  rw [uBlrrrrllrrrrrllllr,check,Bool.and_eq_true,aBlrrrrllrrrrrllllrl_edge,aBlrrrrllrrrrrllllrr_edge]
  exact ⟨uBlrrrrllrrrrrllllrl_ok,uBlrrrrllrrrrrllllrr_ok⟩

def uBlrrrrllrrrrrllll : Tree := .split 2 2211 uBlrrrrllrrrrrlllll uBlrrrrllrrrrrllllr

theorem uBlrrrrllrrrrrllll_ok : check table5 aBlrrrrllrrrrrllll uBlrrrrllrrrrrllll = true := by
  rw [uBlrrrrllrrrrrllll,check,Bool.and_eq_true,aBlrrrrllrrrrrlllll_edge,aBlrrrrllrrrrrllllr_edge]
  exact ⟨uBlrrrrllrrrrrlllll_ok,uBlrrrrllrrrrrllllr_ok⟩

def aBlrrrrllrrrrrlllr : Box := ⟨fun i => (#[1000,1000,1815,2607,3201,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllr_edge : goRight aBlrrrrllrrrrrlll 4 3201 = aBlrrrrllrrrrrlllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrl : Box := ⟨fun i => (#[1000,1000,1815,2607,3201,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2211,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrl_edge : goLeft aBlrrrrllrrrrrlllr 2 2211 = aBlrrrrllrrrrrlllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrl : Tree := .assign 0 1 [371450,371450,325490] [0,0,-45960]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrl_ok : check table5 aBlrrrrllrrrrrlllrl uBlrrrrllrrrrrlllrl = true := by decide

def aBlrrrrllrrrrrlllrr : Box := ⟨fun i => (#[1000,1000,2211,2607,3201,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrr_edge : goRight aBlrrrrllrrrrrlllr 2 2211 = aBlrrrrllrrrrrlllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrl : Box := ⟨fun i => (#[1000,1000,2211,2607,3201,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3795,3795,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrl_edge : goLeft aBlrrrrllrrrrrlllrr 7 3795 = aBlrrrrllrrrrrlllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrl : Tree := .split 2 2409 (.split 1 1419 (.assign 0 1 [497582,497582,302328] [0,0,-195254]) (.split 0 1419 (.assign 0 1 [418646,418218,302328] [0,-428,-116318]) (.split 3 3003 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716])) (.split 5 3597 (.split 8 3993 (.assign 2 5 [119075,182886,181117,181117,175372,175372,137837] [-40182,0,-1769,-1769,-7514,-7514,-21420]) (.split 2 2310 (.split 7 3597 (.assign 2 4 [168937,188076,183712,183712,183712,183712] [-19139,0,-4364,-4364,-4364,-4364]) (.split 0 1617 (.assign 0 1 [403349,394517,322613] [0,-8832,-80736]) (.split 6 3597 (.split 3 3201 (.assign 2 4 [153586,193768,186558,186558,186558,157175] [-21985,0,-7210,-7210,-7210,-18396]) (.assign 3 9 [118063,118063,142060,142060,157038,173832,123162,123162,123162,123162,123162] [-55769,-55769,-31772,-31772,-16794,0,-50670,-50670,-50670,-50670,-50670])) (.split 7 3696 (.assign 2 4 [156647,186084,182716,182716,180010,180010] [-29437,0,-3368,-3368,-6074,-6074]) (.assign 4 8 [67393,91390,106368,111879,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-11283,0,0,0,0,0,0]))))) (.assign 2 5 [101323,182886,181117,181117,175372,175372,91990] [-30089,0,-1769,-1769,-7514,-7514,-39422]))) (.assign 4 8 [67393,106368,106368,106368,116415,116415,116415,116415,116415,116415] [-49022,-10047,-10047,-10047,0,0,0,0,0,0]))))) (.assign 2 5 [135851,164649,169755,169755,169755,169755,102360] [-16486,-5106,0,0,0,0,-49977])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrl_ok : check table5 aBlrrrrllrrrrrlllrrl uBlrrrrllrrrrrlllrrl = true := by decide

def aBlrrrrllrrrrrlllrrr : Box := ⟨fun i => (#[1000,1000,2211,2607,3201,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrr_edge : goRight aBlrrrrllrrrrrlllrr 7 3795 = aBlrrrrllrrrrrlllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrl : Box := ⟨fun i => (#[1000,1000,2211,2607,3201,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrl_edge : goLeft aBlrrrrllrrrrrlllrrr 4 3498 = aBlrrrrllrrrrrlllrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrll : Box := ⟨fun i => (#[1000,1000,2211,2607,3201,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrll_edge : goLeft aBlrrrrllrrrrrlllrrrl 1 1419 = aBlrrrrllrrrrrlllrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrll : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrll_ok : check table5 aBlrrrrllrrrrrlllrrrll uBlrrrrllrrrrrlllrrrll = true := by decide

def aBlrrrrllrrrrrlllrrrlr : Box := ⟨fun i => (#[1000,1419,2211,2607,3201,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlr_edge : goRight aBlrrrrllrrrrrlllrrrl 1 1419 = aBlrrrrllrrrrrlllrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrl : Box := ⟨fun i => (#[1000,1419,2211,2607,3201,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3498,3795,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrl_edge : goLeft aBlrrrrllrrrrrlllrrrlr 8 3993 = aBlrrrrllrrrrrlllrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrl : Tree := .assign 2 5 [112506,158312,180215,174985,174985,153797,153797] [-56142,-10336,0,-5230,-5230,-14851,-14851]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrl_ok : check table5 aBlrrrrllrrrrrlllrrrlrl uBlrrrrllrrrrrlllrrrlrl = true := by decide

def aBlrrrrllrrrrrlllrrrlrr : Box := ⟨fun i => (#[1000,1419,2211,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrr_edge : goRight aBlrrrrllrrrrrlllrrrlr 8 3993 = aBlrrrrllrrrrrlllrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrrl : Box := ⟨fun i => (#[1000,1419,2211,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrl_edge : goLeft aBlrrrrllrrrrrlllrrrlrr 0 1419 = aBlrrrrllrrrrrlllrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrrll : Box := ⟨fun i => (#[1000,1419,2211,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2409,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrll_edge : goLeft aBlrrrrllrrrrrlllrrrlrrl 2 2409 = aBlrrrrllrrrrrlllrrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrll : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrll_ok : check table5 aBlrrrrllrrrrrlllrrrlrrll uBlrrrrllrrrrrlllrrrlrrll = true := by decide

def aBlrrrrllrrrrrlllrrrlrrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlr_edge : goRight aBlrrrrllrrrrrlllrrrlrrl 2 2409 = aBlrrrrllrrrrrlllrrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlrl_edge : goLeft aBlrrrrllrrrrrlllrrrlrrlr 3 3003 = aBlrrrrllrrrrrlllrrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrrlrll : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3498,3795,3795,4092,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlrll_edge : goLeft aBlrrrrllrrrrrlllrrrlrrlrl 8 4092 = aBlrrrrllrrrrrlllrrrlrrlrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrlrll : Tree := .assign 2 5 [131175,152577,180215,174985,174985,141830,141830] [-31738,-10336,0,-5230,-5230,-21083,-21083]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrlrll_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlrll uBlrrrrllrrrrrlllrrrlrrlrll = true := by decide

def aBlrrrrllrrrrrlllrrrlrrlrlr : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3399,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlrlr_edge : goRight aBlrrrrllrrrrrlllrrrlrrlrl 8 4092 = aBlrrrrllrrrrrlllrrrlrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrrlrlrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3399,3399,3795,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3498,3795,3795,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlrlrl_edge : goLeft aBlrrrrllrrrrrlllrrrlrrlrlr 7 3993 = aBlrrrrllrrrrrlllrrrlrrlrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrlrlrl : Tree := .split 6 3597 (.assign 2 5 [133369,162167,184070,181709,181709,143461,103195] [-17321,0,0,-2361,-2361,-18706,-47495]) (.assign 4 8 [67393,91390,106368,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-19213,-9166,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrlrlrl_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlrlrl uBlrrrrllrrrrrlllrrrlrrlrlrl = true := by decide

def aBlrrrrllrrrrrlllrrrlrrlrlrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3399,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlrlrr_edge : goRight aBlrrrrllrrrrrlllrrrlrrlrlr 7 3993 = aBlrrrrllrrrrrlllrrrlrrlrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrrlrlrrl : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3399,3399,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3498,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlrlrrl_edge : goLeft aBlrrrrllrrrrrlllrrrlrrlrlrr 5 3597 = aBlrrrrllrrrrrlllrrrlrrlrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrlrlrrl : Tree := .split 0 1221 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 6 3597 (.split 4 3333 (.split 3 2805 (.split 7 4092 (.split 0 1122 (.split 2 2508 (.assign 0 1 [456499,474021,289802] [-17522,0,-184219]) (.assign 2 5 [150315,162690,190328,184838,184838,133181,113408] [-11111,-1687,0,-5490,-5490,-31196,-48018])) (.split 2 2508 (.assign 0 1 [443208,450203,289802] [-6995,0,-160401]) (.assign 2 5 [150315,162690,190328,184838,184838,133181,113408] [-11111,-1687,0,-5490,-5490,-31196,-48018]))) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0])) (.split 7 4092 (.assign 2 5 [130010,176281,190328,184838,184838,145085,120867] [-34993,0,0,-5490,-5490,-31196,-44136]) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0]))) (.assign 4 8 [84754,91390,91390,123162,125581,125581,125581,125581,125581,125581] [-40827,-34191,-34191,-2419,0,0,0,0,0,0])) (.assign 4 8 [67393,91390,106368,123162,125581,125581,125581,125581,125581,125581] [-58188,-34191,-19213,-2419,0,0,0,0,0,0]))) (.split 6 3597 (.split 3 2805 (.split 4 3333 (.split 1 1617 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343])) (.split 7 4092 (.split 6 3498 (.split 2 2508 (.assign 0 2 [260595,289802,289802,215622] [-1596,0,0,-46569]) (.assign 2 5 [152524,164899,192537,188553,188553,131494,111721] [-9424,0,0,-3984,-3984,-33405,-50227])) (.assign 4 8 [67393,91390,99654,123162,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-2419,0,0,0,0,0,0])) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0]))) (.assign 4 8 [84754,91390,91390,123162,125581,125581,125581,125581,125581,125581] [-40827,-34191,-34191,-2419,0,0,0,0,0,0])) (.split 7 4092 (.assign 2 5 [123752,170023,184070,181709,181709,145085,120867] [-34993,0,0,-2361,-2361,-24938,-37878]) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0]))) (.assign 4 8 [67393,91390,106368,123162,125581,125581,125581,125581,125581,125581] [-58188,-34191,-19213,-2419,0,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrlrlrrl_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlrlrrl uBlrrrrllrrrrrlllrrrlrrlrlrrl = true := by decide
#print axioms A023393M5.uBlrrrrllrrrrrlllrrrlrrlrlrrl_ok

def aBlrrrrllrrrrrlllrrrlrrlrlrrr : Box := ⟨fun i => (#[1000,1419,2409,2607,3201,3597,3597,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3003,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlrlrrr_edge : goRight aBlrrrrllrrrrrlllrrrlrrlrlrr 5 3597 = aBlrrrrllrrrrrlllrrrlrrlrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrlrlrrr : Tree := .assign 4 8 [67393,106368,106368,123162,125581,125581,125581,125581,125581,125581] [-58188,-19213,-19213,-2419,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrlrlrrr_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlrlrrr uBlrrrrllrrrrrlllrrrlrrlrlrrr = true := by decide

def uBlrrrrllrrrrrlllrrrlrrlrlrr : Tree := .split 5 3597 uBlrrrrllrrrrrlllrrrlrrlrlrrl uBlrrrrllrrrrrlllrrrlrrlrlrrr

theorem uBlrrrrllrrrrrlllrrrlrrlrlrr_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlrlrr uBlrrrrllrrrrrlllrrrlrrlrlrr = true := by
  rw [uBlrrrrllrrrrrlllrrrlrrlrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrrlrlrrl_edge,aBlrrrrllrrrrrlllrrrlrrlrlrrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrrlrlrrl_ok,uBlrrrrllrrrrrlllrrrlrrlrlrrr_ok⟩

def uBlrrrrllrrrrrlllrrrlrrlrlr : Tree := .split 7 3993 uBlrrrrllrrrrrlllrrrlrrlrlrl uBlrrrrllrrrrrlllrrrlrrlrlrr

theorem uBlrrrrllrrrrrlllrrrlrrlrlr_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlrlr uBlrrrrllrrrrrlllrrrlrrlrlr = true := by
  rw [uBlrrrrllrrrrrlllrrrlrrlrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrrlrlrl_edge,aBlrrrrllrrrrrlllrrrlrrlrlrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrrlrlrl_ok,uBlrrrrllrrrrrlllrrrlrrlrlrr_ok⟩

def uBlrrrrllrrrrrlllrrrlrrlrl : Tree := .split 8 4092 uBlrrrrllrrrrrlllrrrlrrlrll uBlrrrrllrrrrrlllrrrlrrlrlr

theorem uBlrrrrllrrrrrlllrrrlrrlrl_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlrl uBlrrrrllrrrrrlllrrrlrrlrl = true := by
  rw [uBlrrrrllrrrrrlllrrrlrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrrlrll_edge,aBlrrrrllrrrrrlllrrrlrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrrlrll_ok,uBlrrrrllrrrrrlllrrrlrrlrlr_ok⟩

def aBlrrrrllrrrrrlllrrrlrrlrr : Box := ⟨fun i => (#[1000,1419,2409,3003,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrlrr_edge : goRight aBlrrrrllrrrrrlllrrrlrrlr 3 3003 = aBlrrrrllrrrrrlllrrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrlrr : Tree := .split 6 3597 (.assign 2 5 [119221,176811,184070,181709,181709,143464,143464] [-57590,0,0,-2361,-2361,-33347,-33347]) (.assign 4 8 [67393,91390,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-6747,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrlrr_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlrr uBlrrrrllrrrrrlllrrrlrrlrr = true := by decide

def uBlrrrrllrrrrrlllrrrlrrlr : Tree := .split 3 3003 uBlrrrrllrrrrrlllrrrlrrlrl uBlrrrrllrrrrrlllrrrlrrlrr

theorem uBlrrrrllrrrrrlllrrrlrrlr_ok : check table5 aBlrrrrllrrrrrlllrrrlrrlr uBlrrrrllrrrrrlllrrrlrrlr = true := by
  rw [uBlrrrrllrrrrrlllrrrlrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrrlrl_edge,aBlrrrrllrrrrrlllrrrlrrlrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrrlrl_ok,uBlrrrrllrrrrrlllrrrlrrlrr_ok⟩

def uBlrrrrllrrrrrlllrrrlrrl : Tree := .split 2 2409 uBlrrrrllrrrrrlllrrrlrrll uBlrrrrllrrrrrlllrrrlrrlr

theorem uBlrrrrllrrrrrlllrrrlrrl_ok : check table5 aBlrrrrllrrrrrlllrrrlrrl uBlrrrrllrrrrrlllrrrlrrl = true := by
  rw [uBlrrrrllrrrrrlllrrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrrll_edge,aBlrrrrllrrrrrlllrrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrrll_ok,uBlrrrrllrrrrrlllrrrlrrlr_ok⟩

def aBlrrrrllrrrrrlllrrrlrrr : Box := ⟨fun i => (#[1419,1419,2211,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrr_edge : goRight aBlrrrrllrrrrrlllrrrlrr 0 1419 = aBlrrrrllrrrrrlllrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrrrl : Box := ⟨fun i => (#[1419,1419,2211,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3498,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrrl_edge : goLeft aBlrrrrllrrrrrlllrrrlrrr 5 3597 = aBlrrrrllrrrrrlllrrrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlllrrrlrrrll : Box := ⟨fun i => (#[1419,1419,2211,2607,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3003,3498,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrrll_edge : goLeft aBlrrrrllrrrrrlllrrrlrrrl 3 3003 = aBlrrrrllrrrrrlllrrrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrrll : Tree := .split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.split 7 3993 (.split 2 2409 (.split 6 3597 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716])) (.assign 4 8 [67393,91390,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-6747,0,0,0,0,0,0])) (.assign 2 5 [125996,172267,183091,181709,174985,157915,117649] [-31775,-3375,0,-1382,-8106,-17727,-40122])) (.split 6 3597 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716])) (.split 7 4092 (.assign 2 5 [123752,170023,184070,181709,181709,145085,120867] [-34993,0,0,-2361,-2361,-24938,-37878]) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0]))) (.assign 4 8 [67393,91390,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrrll_ok : check table5 aBlrrrrllrrrrrlllrrrlrrrll uBlrrrrllrrrrrlllrrrlrrrll = true := by decide

def aBlrrrrllrrrrrlllrrrlrrrlr : Box := ⟨fun i => (#[1419,1419,2211,3003,3201,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3498,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrrlr_edge : goRight aBlrrrrllrrrrrlllrrrlrrrl 3 3003 = aBlrrrrllrrrrrlllrrrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrrlr : Tree := .split 3 3201 (.split 7 3993 (.split 2 2409 (.split 6 3597 (.split 8 4092 (.assign 2 5 [98426,180172,184070,181709,181709,161466,135881] [-63811,0,0,-2361,-2361,-18706,-26356]) (.split 1 1617 (.assign 0 1 [424381,424381,308064] [0,0,-116317]) (.split 6 3498 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 1 1716 (.assign 0 1 [396000,396000,305276] [0,0,-90724]) (.assign 0 5 [125565,152952,211811,225291,190993,190993,190993] [-99726,-72339,-13480,0,-34298,-34298,-34298]))) (.assign 4 8 [67393,91390,99654,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-9166,0,0,0,0,0,0])))) (.assign 4 8 [67393,91390,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-6747,0,0,0,0,0,0])) (.assign 2 5 [121603,179193,183091,181709,174985,161466,121200] [-35326,0,0,-1382,-8106,-17727,-35729])) (.split 6 3597 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 4 3333 (.split 4 3267 (.assign 0 3 [301900,301900,340755,211811,197006] [-38855,-38855,0,-128944,-143749]) (.assign 4 8 [76909,91390,91390,123162,123162,123162,123162,123162,123162,123162] [-46253,-31772,-31772,0,0,0,0,0,0,0])) (.assign 4 8 [84754,91390,91390,123162,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,0,0,0,0,0,0,0]))) (.assign 2 5 [119221,176811,184070,181709,181709,143464,143464] [-57590,0,0,-2361,-2361,-33347,-33347])) (.assign 4 8 [67393,91390,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,0,0,0,0,0,0,0]))) (.assign 3 9 [103430,103430,127427,127427,152452,159199,123162,123162,123162,123162,123162] [-55769,-55769,-31772,-31772,-6747,0,-36037,-36037,-36037,-36037,-36037])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrrlr_ok : check table5 aBlrrrrllrrrrrlllrrrlrrrlr uBlrrrrllrrrrrlllrrrlrrrlr = true := by decide

def uBlrrrrllrrrrrlllrrrlrrrl : Tree := .split 3 3003 uBlrrrrllrrrrrlllrrrlrrrll uBlrrrrllrrrrrlllrrrlrrrlr

theorem uBlrrrrllrrrrrlllrrrlrrrl_ok : check table5 aBlrrrrllrrrrrlllrrrlrrrl uBlrrrrllrrrrrlllrrrlrrrl = true := by
  rw [uBlrrrrllrrrrrlllrrrlrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrrrll_edge,aBlrrrrllrrrrrlllrrrlrrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrrrll_ok,uBlrrrrllrrrrrlllrrrlrrrlr_ok⟩

def aBlrrrrllrrrrrlllrrrlrrrr : Box := ⟨fun i => (#[1419,1419,2211,2607,3201,3597,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3498,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrlrrrr_edge : goRight aBlrrrrllrrrrrlllrrrlrrr 5 3597 = aBlrrrrllrrrrrlllrrrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrlrrrr : Tree := .assign 4 8 [67393,106368,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-16794,-16794,-6747,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrlrrrr_ok : check table5 aBlrrrrllrrrrrlllrrrlrrrr uBlrrrrllrrrrrlllrrrlrrrr = true := by decide

def uBlrrrrllrrrrrlllrrrlrrr : Tree := .split 5 3597 uBlrrrrllrrrrrlllrrrlrrrl uBlrrrrllrrrrrlllrrrlrrrr

theorem uBlrrrrllrrrrrlllrrrlrrr_ok : check table5 aBlrrrrllrrrrrlllrrrlrrr uBlrrrrllrrrrrlllrrrlrrr = true := by
  rw [uBlrrrrllrrrrrlllrrrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrrrl_edge,aBlrrrrllrrrrrlllrrrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrrrl_ok,uBlrrrrllrrrrrlllrrrlrrrr_ok⟩

def uBlrrrrllrrrrrlllrrrlrr : Tree := .split 0 1419 uBlrrrrllrrrrrlllrrrlrrl uBlrrrrllrrrrrlllrrrlrrr

theorem uBlrrrrllrrrrrlllrrrlrr_ok : check table5 aBlrrrrllrrrrrlllrrrlrr uBlrrrrllrrrrrlllrrrlrr = true := by
  rw [uBlrrrrllrrrrrlllrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrrl_edge,aBlrrrrllrrrrrlllrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrrl_ok,uBlrrrrllrrrrrlllrrrlrrr_ok⟩

def uBlrrrrllrrrrrlllrrrlr : Tree := .split 8 3993 uBlrrrrllrrrrrlllrrrlrl uBlrrrrllrrrrrlllrrrlrr

theorem uBlrrrrllrrrrrlllrrrlr_ok : check table5 aBlrrrrllrrrrrlllrrrlr uBlrrrrllrrrrrlllrrrlr = true := by
  rw [uBlrrrrllrrrrrlllrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrlrl_edge,aBlrrrrllrrrrrlllrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrlrl_ok,uBlrrrrllrrrrrlllrrrlrr_ok⟩

def uBlrrrrllrrrrrlllrrrl : Tree := .split 1 1419 uBlrrrrllrrrrrlllrrrll uBlrrrrllrrrrrlllrrrlr

theorem uBlrrrrllrrrrrlllrrrl_ok : check table5 aBlrrrrllrrrrrlllrrrl uBlrrrrllrrrrrlllrrrl = true := by
  rw [uBlrrrrllrrrrrlllrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrll_edge,aBlrrrrllrrrrrlllrrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrll_ok,uBlrrrrllrrrrrlllrrrlr_ok⟩

def aBlrrrrllrrrrrlllrrrr : Box := ⟨fun i => (#[1000,1000,2211,2607,3498,3498,3498,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlllrrrr_edge : goRight aBlrrrrllrrrrrlllrrr 4 3498 = aBlrrrrllrrrrrlllrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlllrrrr : Tree := .assign 4 8 [99654,99654,99654,116415,116415,116415,116415,116415,116415,116415] [-16761,-16761,-16761,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlllrrrr_ok : check table5 aBlrrrrllrrrrrlllrrrr uBlrrrrllrrrrrlllrrrr = true := by decide

def uBlrrrrllrrrrrlllrrr : Tree := .split 4 3498 uBlrrrrllrrrrrlllrrrl uBlrrrrllrrrrrlllrrrr

theorem uBlrrrrllrrrrrlllrrr_ok : check table5 aBlrrrrllrrrrrlllrrr uBlrrrrllrrrrrlllrrr = true := by
  rw [uBlrrrrllrrrrrlllrrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrrl_edge,aBlrrrrllrrrrrlllrrrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrrl_ok,uBlrrrrllrrrrrlllrrrr_ok⟩

def uBlrrrrllrrrrrlllrr : Tree := .split 7 3795 uBlrrrrllrrrrrlllrrl uBlrrrrllrrrrrlllrrr

theorem uBlrrrrllrrrrrlllrr_ok : check table5 aBlrrrrllrrrrrlllrr uBlrrrrllrrrrrlllrr = true := by
  rw [uBlrrrrllrrrrrlllrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrrl_edge,aBlrrrrllrrrrrlllrrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrrl_ok,uBlrrrrllrrrrrlllrrr_ok⟩

def uBlrrrrllrrrrrlllr : Tree := .split 2 2211 uBlrrrrllrrrrrlllrl uBlrrrrllrrrrrlllrr

theorem uBlrrrrllrrrrrlllr_ok : check table5 aBlrrrrllrrrrrlllr uBlrrrrllrrrrrlllr = true := by
  rw [uBlrrrrllrrrrrlllr,check,Bool.and_eq_true,aBlrrrrllrrrrrlllrl_edge,aBlrrrrllrrrrrlllrr_edge]
  exact ⟨uBlrrrrllrrrrrlllrl_ok,uBlrrrrllrrrrrlllrr_ok⟩

def uBlrrrrllrrrrrlll : Tree := .split 4 3201 uBlrrrrllrrrrrllll uBlrrrrllrrrrrlllr

theorem uBlrrrrllrrrrrlll_ok : check table5 aBlrrrrllrrrrrlll uBlrrrrllrrrrrlll = true := by
  rw [uBlrrrrllrrrrrlll,check,Bool.and_eq_true,aBlrrrrllrrrrrllll_edge,aBlrrrrllrrrrrlllr_edge]
  exact ⟨uBlrrrrllrrrrrllll_ok,uBlrrrrllrrrrrlllr_ok⟩

def aBlrrrrllrrrrrllr : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,3399,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,2607,3399,3795,3795,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrllr_edge : goRight aBlrrrrllrrrrrll 6 3795 = aBlrrrrllrrrrrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrllr : Tree := .assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrllr_ok : check table5 aBlrrrrllrrrrrllr uBlrrrrllrrrrrllr = true := by decide

def uBlrrrrllrrrrrll : Tree := .split 6 3795 uBlrrrrllrrrrrlll uBlrrrrllrrrrrllr

theorem uBlrrrrllrrrrrll_ok : check table5 aBlrrrrllrrrrrll uBlrrrrllrrrrrll = true := by
  rw [uBlrrrrllrrrrrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlll_edge,aBlrrrrllrrrrrllr_edge]
  exact ⟨uBlrrrrllrrrrrlll_ok,uBlrrrrllrrrrrllr_ok⟩

def aBlrrrrllrrrrrlr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlr_edge : goRight aBlrrrrllrrrrrl 1 1815 = aBlrrrrllrrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrl_edge : goLeft aBlrrrrllrrrrrlr 6 3795 = aBlrrrrllrrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrll_edge : goLeft aBlrrrrllrrrrrlrl 0 1815 = aBlrrrrllrrrrrlrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlll_edge : goLeft aBlrrrrllrrrrrlrll 5 3597 = aBlrrrrllrrrrrlrlll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrllll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3102,3102,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllll_edge : goLeft aBlrrrrllrrrrrlrlll 4 3102 = aBlrrrrllrrrrrlrllll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3102,3102,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllll_edge : goLeft aBlrrrrllrrrrrlrllll 0 1419 = aBlrrrrllrrrrrlrlllll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrllllll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3102,3102,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllll_edge : goLeft aBlrrrrllrrrrrlrlllll 7 3795 = aBlrrrrllrrrrrlrllllll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllllll : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3102,3102,3597,3597,3597,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllllll_edge : goLeft aBlrrrrllrrrrrlrllllll 7 3597 = aBlrrrrllrrrrrlrlllllll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllllll : Tree := .assign 1 5 [139528,139528,208959,208959,183151,183151,183151] [-69431,-69431,0,0,-25808,-25808,-25808]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllllll_ok : check table5 aBlrrrrllrrrrrlrlllllll uBlrrrrllrrrrrlrlllllll = true := by decide

def aBlrrrrllrrrrrlrllllllr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3102,3102,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllllr_edge : goRight aBlrrrrllrrrrrlrllllll 7 3597 = aBlrrrrllrrrrrlrllllllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrllllllrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3102,3102,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllllrl_edge : goLeft aBlrrrrllrrrrrlrllllllr 2 2211 = aBlrrrrllrrrrrlrllllllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrllllllrl : Tree := .split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 4 2838 (.assign 1 5 [169638,169638,229241,229241,183151,142489,142489] [-37443,-37443,0,0,-46090,-64592,-64592]) (.split 3 2838 (.assign 1 5 [157250,157250,216853,220726,187024,146362,146362] [-41316,-41316,-3873,0,-33702,-52204,-52204]) (.assign 1 5 [141570,141570,208959,208959,187024,146362,146362] [-41316,-41316,0,0,-21935,-36524,-36524])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrllllllrl_ok : check table5 aBlrrrrllrrrrrlrllllllrl uBlrrrrllrrrrrlrllllllrl = true := by decide

def aBlrrrrllrrrrrlrllllllrr : Box := ⟨fun i => (#[1000,1815,2211,2607,2607,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3102,3102,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllllrr_edge : goRight aBlrrrrllrrrrrlrllllllr 2 2211 = aBlrrrrllrrrrrlrllllllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrllllllrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,2607,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,2838,2838,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllllrrl_edge : goLeft aBlrrrrllrrrrrlrllllllrr 4 2838 = aBlrrrrllrrrrrlrllllllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrllllllrrl : Tree := .assign 0 3 [163017,250618,250618,237983,237983] [-87601,0,0,-12635,-12635]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrllllllrrl_ok : check table5 aBlrrrrllrrrrrlrllllllrrl uBlrrrrllrrrrrlrllllllrrl = true := by decide

def aBlrrrrllrrrrrlrllllllrrr : Box := ⟨fun i => (#[1000,1815,2211,2607,2838,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3102,3102,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllllrrr_edge : goRight aBlrrrrllrrrrrlrllllllrr 4 2838 = aBlrrrrllrrrrrlrllllllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrllllllrrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,2838,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3102,3102,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllllrrrl_edge : goLeft aBlrrrrllrrrrrlrllllllrrr 1 2211 = aBlrrrrllrrrrrlrllllllrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrllllllrrrl : Tree := .split 8 3993 (.assign 2 5 [133432,179238,187024,188192,173603,173603,136068] [-38413,-8954,-1168,0,-14589,-14589,-35777]) (.split 3 2838 (.split 6 3597 (.assign 2 4 [161368,190827,194700,187024,187024,157641] [-22451,-3873,0,-7676,-7676,-26178]) (.split 0 1221 (.split 7 3696 (.assign 1 5 [126428,193241,216853,220726,187024,173024,173024] [-89264,-22451,-3873,0,-33702,-42668,-42668]) (.split 2 2409 (.split 8 4092 (.assign 2 5 [119814,179238,187024,188192,173603,173603,110483] [-38413,-8954,-1168,0,-14589,-14589,-47744]) (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 1 5 [157250,187394,216853,220726,187024,157641,157641] [-52595,-22451,-3873,0,-33702,-52204,-52204]))) (.assign 2 5 [150440,179238,187024,188192,173603,173603,106208] [-20334,-8954,-1168,0,-14589,-14589,-64566]))) (.split 2 2409 (.split 1 2013 (.assign 0 3 [199764,297149,293671,247194,154145] [-42422,0,-3478,-49955,-88041]) (.assign 1 5 [157250,187394,216853,220726,187024,157641,157641] [-52595,-22451,-3873,0,-33702,-52204,-52204])) (.assign 2 5 [150440,179238,187024,188192,173603,173603,106208] [-20334,-8954,-1168,0,-14589,-14589,-64566])))) (.split 1 2013 (.split 0 1221 (.split 2 2409 (.split 6 3597 (.assign 2 4 [157455,194700,194700,187024,187024,157641] [-22451,0,0,-7676,-7676,-22265]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [138515,187024,187024,188192,173603,173603,106208] [-20334,-1168,-1168,0,-14589,-14589,-52641])) (.split 4 2970 (.assign 0 3 [208923,273712,274925,229954,229954] [-66002,-1213,0,-44971,-44971]) (.split 6 3597 (.assign 2 4 [157778,195023,195346,187347,187347,157964] [-22774,-323,0,-7999,-7999,-22588]) (.split 6 3696 (.assign 2 4 [153404,190649,190972,187347,180267,164884] [-29694,-323,0,-3625,-10705,-18214]) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0]))))) (.assign 1 5 [141570,171714,208959,208959,187024,157641,157641] [-52595,-22451,0,0,-21935,-36524,-36524])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrllllllrrrl_ok : check table5 aBlrrrrllrrrrrlrllllllrrrl uBlrrrrllrrrrrlrllllllrrrl = true := by decide

def aBlrrrrllrrrrrlrllllllrrrr : Box := ⟨fun i => (#[1000,2211,2211,2607,2838,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3102,3102,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllllrrrr_edge : goRight aBlrrrrllrrrrrlrllllllrrr 1 2211 = aBlrrrrllrrrrrlrllllllrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrllllllrrrr : Tree := .assign 1 5 [179500,179500,208959,212832,187024,157641,157641] [-22451,-22451,-3873,0,-25808,-44310,-44310]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrllllllrrrr_ok : check table5 aBlrrrrllrrrrrlrllllllrrrr uBlrrrrllrrrrrlrllllllrrrr = true := by decide

def uBlrrrrllrrrrrlrllllllrrr : Tree := .split 1 2211 uBlrrrrllrrrrrlrllllllrrrl uBlrrrrllrrrrrlrllllllrrrr

theorem uBlrrrrllrrrrrlrllllllrrr_ok : check table5 aBlrrrrllrrrrrlrllllllrrr uBlrrrrllrrrrrlrllllllrrr = true := by
  rw [uBlrrrrllrrrrrlrllllllrrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrllllllrrrl_edge,aBlrrrrllrrrrrlrllllllrrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrllllllrrrl_ok,uBlrrrrllrrrrrlrllllllrrrr_ok⟩

def uBlrrrrllrrrrrlrllllllrr : Tree := .split 4 2838 uBlrrrrllrrrrrlrllllllrrl uBlrrrrllrrrrrlrllllllrrr

theorem uBlrrrrllrrrrrlrllllllrr_ok : check table5 aBlrrrrllrrrrrlrllllllrr uBlrrrrllrrrrrlrllllllrr = true := by
  rw [uBlrrrrllrrrrrlrllllllrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrllllllrrl_edge,aBlrrrrllrrrrrlrllllllrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrllllllrrl_ok,uBlrrrrllrrrrrlrllllllrrr_ok⟩

def uBlrrrrllrrrrrlrllllllr : Tree := .split 2 2211 uBlrrrrllrrrrrlrllllllrl uBlrrrrllrrrrrlrllllllrr

theorem uBlrrrrllrrrrrlrllllllr_ok : check table5 aBlrrrrllrrrrrlrllllllr uBlrrrrllrrrrrlrllllllr = true := by
  rw [uBlrrrrllrrrrrlrllllllr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrllllllrl_edge,aBlrrrrllrrrrrlrllllllrr_edge]
  exact ⟨uBlrrrrllrrrrrlrllllllrl_ok,uBlrrrrllrrrrrlrllllllrr_ok⟩

def uBlrrrrllrrrrrlrllllll : Tree := .split 7 3597 uBlrrrrllrrrrrlrlllllll uBlrrrrllrrrrrlrllllllr

theorem uBlrrrrllrrrrrlrllllll_ok : check table5 aBlrrrrllrrrrrlrllllll uBlrrrrllrrrrrlrllllll = true := by
  rw [uBlrrrrllrrrrrlrllllll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllllll_edge,aBlrrrrllrrrrrlrllllllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllllll_ok,uBlrrrrllrrrrrlrllllllr_ok⟩

def aBlrrrrllrrrrrlrlllllr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3102,3102,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllllr_edge : goRight aBlrrrrllrrrrrlrlllll 7 3795 = aBlrrrrllrrrrrlrlllllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllllr : Tree := .split 1 2211 (.split 2 2211 (.split 4 2838 (.assign 0 3 [201963,298775,298775,247194,247194] [-96812,0,0,-51581,-51581]) (.split 3 2838 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.assign 0 3 [201390,298775,298775,247194,154145] [-42422,0,0,-51581,-89667])) (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 8 3993 (.split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.assign 0 3 [233726,298775,298775,209108,209108] [-65049,0,0,-89667,-89667])) (.split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.assign 0 3 [233726,298775,298775,209108,209108] [-65049,0,0,-89667,-89667])))))) (.split 8 3993 (.assign 2 5 [137345,183151,183151,192105,173603,152415,152415] [-54760,-8954,-8954,0,-18502,-39690,-39690]) (.split 4 2838 (.assign 0 3 [180134,276946,267735,247194,247194] [-96812,0,-9211,-29752,-29752]) (.split 6 3597 (.split 3 2838 (.split 5 3498 (.assign 1 4 [151896,202749,216853,216853,177513,153666] [-39946,0,0,0,-25236,-38176]) (.assign 5 7 [99654,99654,116415,123162,127850,127850,127850,127850,127850] [-28196,-28196,-11435,-4688,0,0,0,0,0])) (.split 5 3498 (.assign 1 4 [143270,194123,208959,208959,177513,153666] [-39946,0,0,0,-16610,-29550]) (.assign 5 7 [99654,99654,116415,123162,127850,127850,127850,127850,127850] [-28196,-28196,-11435,-4688,0,0,0,0,0]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0]))))) (.assign 1 4 [190381,190381,208959,208959,164573,135190] [0,0,0,0,-25808,-55191])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllllr_ok : check table5 aBlrrrrllrrrrrlrlllllr uBlrrrrllrrrrrlrlllllr = true := by decide

def uBlrrrrllrrrrrlrlllll : Tree := .split 7 3795 uBlrrrrllrrrrrlrllllll uBlrrrrllrrrrrlrlllllr

theorem uBlrrrrllrrrrrlrlllll_ok : check table5 aBlrrrrllrrrrrlrlllll uBlrrrrllrrrrrlrlllll = true := by
  rw [uBlrrrrllrrrrrlrlllll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrllllll_edge,aBlrrrrllrrrrrlrlllllr_edge]
  exact ⟨uBlrrrrllrrrrrlrllllll_ok,uBlrrrrllrrrrrlrlllllr_ok⟩

def aBlrrrrllrrrrrlrllllr : Box := ⟨fun i => (#[1419,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3102,3102,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllllr_edge : goRight aBlrrrrllrrrrrlrllll 0 1419 = aBlrrrrllrrrrrlrllllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrllllr : Tree := .assign 0 3 [207310,250618,250618,209108,209108] [-43308,0,0,-41510,-41510]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrllllr_ok : check table5 aBlrrrrllrrrrrlrllllr uBlrrrrllrrrrrlrllllr = true := by decide

def uBlrrrrllrrrrrlrllll : Tree := .split 0 1419 uBlrrrrllrrrrrlrlllll uBlrrrrllrrrrrlrllllr

theorem uBlrrrrllrrrrrlrllll_ok : check table5 aBlrrrrllrrrrrlrllll uBlrrrrllrrrrrlrllll = true := by
  rw [uBlrrrrllrrrrrlrllll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllll_edge,aBlrrrrllrrrrrlrllllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllll_ok,uBlrrrrllrrrrrlrllllr_ok⟩

def aBlrrrrllrrrrrlrlllr : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllr_edge : goRight aBlrrrrllrrrrrlrlll 4 3102 = aBlrrrrllrrrrrlrlllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrl : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrl_edge : goLeft aBlrrrrllrrrrrlrlllr 7 3795 = aBlrrrrllrrrrrlrlllrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrll : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrll_edge : goLeft aBlrrrrllrrrrrlrlllrl 0 1419 = aBlrrrrllrrrrrlrlllrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrlll : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3597,3597,3597,3597,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlll_edge : goLeft aBlrrrrllrrrrrlrlllrll 7 3597 = aBlrrrrllrrrrrlrlllrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrlll : Tree := .assign 1 5 [117523,117523,186954,183151,183151,183151,183151] [-69431,-69431,0,-3803,-3803,-3803,-3803]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrlll_ok : check table5 aBlrrrrllrrrrrlrlllrlll uBlrrrrllrrrrrlrlllrlll = true := by decide

def aBlrrrrllrrrrrlrlllrllr : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllr_edge : goRight aBlrrrrllrrrrrlrlllrll 7 3597 = aBlrrrrllrrrrrlrlllrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrllrl : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrl_edge : goLeft aBlrrrrllrrrrrlrlllrllr 3 3003 = aBlrrrrllrrrrrlrlllrllrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrllrll : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrll_edge : goLeft aBlrrrrllrrrrrlrlllrllrl 1 2211 = aBlrrrrllrrrrrlrlllrllrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrllrlll : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrlll_edge : goLeft aBlrrrrllrrrrrlrlllrllrll 2 2211 = aBlrrrrllrrrrrlrlllrllrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrlll : Tree := .split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 4 3333 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 3 2805 (.assign 0 2 [262288,298775,298775,214026] [0,0,0,-48262]) (.assign 3 4 [173631,182835,180143,176295,176295,159225] [-4685,0,-2692,-6540,-6540,-19091])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 5 [159417,159417,201831,203518,184838,150793,150793] [-28558,-28558,-1687,0,-18680,-37182,-37182])))) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 3 2805 (.assign 0 2 [262288,298775,298775,214026] [0,0,0,-48262]) (.assign 3 4 [165444,177451,177451,173603,173603,156533] [-1993,0,0,-3848,-3848,-10904])) (.split 6 3597 (.assign 1 5 [149511,149511,186954,183151,183151,183151,142489] [-37443,-37443,0,-3803,-3803,-3803,-44465]) (.assign 4 8 [84754,91390,106368,106368,123162,123162,123162,123162,123162,123162] [-38408,-31772,-16794,-16794,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrlll_ok : check table5 aBlrrrrllrrrrrlrlllrllrlll uBlrrrrllrrrrrlrlllrllrlll = true := by decide

def aBlrrrrllrrrrrlrlllrllrllr : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrllr_edge : goRight aBlrrrrllrrrrrlrlllrllrll 2 2211 = aBlrrrrllrrrrrlrlllrllrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrllrllrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3597,3597,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrllrl_edge : goLeft aBlrrrrllrrrrrlrlllrllrllr 8 3993 = aBlrrrrllrrrrrlrlllrllrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrllrl : Tree := .assign 2 5 [124588,170394,179348,179348,173603,173603,136068] [-38413,-8954,0,0,-5745,-5745,-26933]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrllrl_ok : check table5 aBlrrrrllrrrrrlrlllrllrllrl uBlrrrrllrrrrrlrlllrllrllrl = true := by decide

def aBlrrrrllrrrrrlrlllrllrllrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3597,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrllrr_edge : goRight aBlrrrrllrrrrrlrlllrllrllr 8 3993 = aBlrrrrllrrrrrlrlllrllrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrllrllrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3597,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3333,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrllrrl_edge : goLeft aBlrrrrllrrrrrlrlllrllrllrr 4 3333 = aBlrrrrllrrrrrlrlllrllrllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrllrllrrll : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3597,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3333,3597,3597,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrllrrll_edge : goLeft aBlrrrrllrrrrrlrlllrllrllrrl 6 3597 = aBlrrrrllrrrrrlrlllrllrllrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrllrrll : Tree := .assign 2 4 [159182,188641,190328,184838,184838,155455] [-20265,-1687,0,-5490,-5490,-23992]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrllrrll_ok : check table5 aBlrrrrllrrrrrlrlllrllrllrrll uBlrrrrllrrrrrlrlllrllrllrrll = true := by decide

def aBlrrrrllrrrrrlrlllrllrllrrlr : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3597,3597,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3333,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrllrrlr_edge : goRight aBlrrrrllrrrrrlrlllrllrllrrl 6 3597 = aBlrrrrllrrrrrlrlllrllrllrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrllrrlr : Tree := .split 0 1221 (.split 7 3696 (.assign 1 5 [111406,178219,201831,203518,184838,170838,170838] [-87078,-20265,-1687,0,-18680,-27646,-27646]) (.split 3 2805 (.split 8 4092 (.assign 2 5 [116460,175884,187530,184838,176295,176295,113175] [-41105,-11646,0,-2692,-11235,-11235,-44390]) (.split 2 2409 (.split 1 2013 (.split 4 3201 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 4 8 [67393,91390,106368,111879,125581,125581,125581,125581,125581,125581] [-58188,-34191,-19213,-13702,0,0,0,0,0,0])) (.assign 1 5 [144705,174849,204308,205995,184838,155455,155455] [-50409,-20265,-1687,0,-21157,-39659,-39659])) (.assign 2 5 [147086,175884,187530,184838,176295,176295,108900] [-23026,-11646,0,-2692,-11235,-11235,-61212]))) (.split 6 3696 (.split 2 2409 (.split 4 3201 (.assign 2 4 [152873,189293,189293,186558,179377,163994] [-28804,0,0,-2735,-9916,-17683]) (.assign 4 8 [67393,91390,106368,111879,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-11283,0,0,0,0,0,0])) (.assign 2 5 [138029,184300,188985,184838,180789,173022,105627] [-19753,-1412,0,-4147,-8196,-12690,-52155])) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0])))) (.split 7 3696 (.assign 1 5 [111406,178219,201831,203518,184838,170838,170838] [-87078,-20265,-1687,0,-18680,-27646,-27646]) (.split 3 2805 (.split 8 4092 (.assign 2 5 [116460,175884,187530,184838,176295,176295,113175] [-41105,-11646,0,-2692,-11235,-11235,-44390]) (.split 2 2409 (.split 1 2013 (.assign 0 2 [261557,293671,293671,214026] [0,0,0,-47531]) (.assign 1 5 [144705,174849,204308,205995,184838,155455,155455] [-50409,-20265,-1687,0,-21157,-39659,-39659])) (.assign 2 5 [147086,175884,187530,184838,176295,176295,108900] [-23026,-11646,0,-2692,-11235,-11235,-61212]))) (.split 6 3696 (.split 2 2409 (.split 4 3201 (.assign 2 4 [152873,189293,189293,186558,179377,163994] [-28804,0,0,-2735,-9916,-17683]) (.assign 4 8 [67393,91390,106368,111879,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-11283,0,0,0,0,0,0])) (.assign 2 5 [138029,184300,188985,184838,180789,173022,105627] [-19753,-1412,0,-4147,-8196,-12690,-52155])) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrllrrlr_ok : check table5 aBlrrrrllrrrrrlrlllrllrllrrlr uBlrrrrllrrrrrlrlllrllrllrrlr = true := by decide

def uBlrrrrllrrrrrlrlllrllrllrrl : Tree := .split 6 3597 uBlrrrrllrrrrrlrlllrllrllrrll uBlrrrrllrrrrrlrlllrllrllrrlr

theorem uBlrrrrllrrrrrlrlllrllrllrrl_ok : check table5 aBlrrrrllrrrrrlrlllrllrllrrl uBlrrrrllrrrrrlrlllrllrllrrl = true := by
  rw [uBlrrrrllrrrrrlrlllrllrllrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrllrllrrll_edge,aBlrrrrllrrrrrlrlllrllrllrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrllrllrrll_ok,uBlrrrrllrrrrrlrlllrllrllrrlr_ok⟩

def aBlrrrrllrrrrrlrlllrllrllrrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3333,3399,3399,3597,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrllrrr_edge : goRight aBlrrrrllrrrrrlrlllrllrllrr 4 3333 = aBlrrrrllrrrrrlrlllrllrllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrllrrr : Tree := .split 7 3696 (.assign 1 5 [96529,163342,186954,183151,183151,169151,169151] [-85391,-18578,0,-3803,-3803,-12769,-12769]) (.assign 4 8 [84754,91390,91390,111879,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,-11283,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrllrrr_ok : check table5 aBlrrrrllrrrrrlrlllrllrllrrr uBlrrrrllrrrrrlrlllrllrllrrr = true := by decide

def uBlrrrrllrrrrrlrlllrllrllrr : Tree := .split 4 3333 uBlrrrrllrrrrrlrlllrllrllrrl uBlrrrrllrrrrrlrlllrllrllrrr

theorem uBlrrrrllrrrrrlrlllrllrllrr_ok : check table5 aBlrrrrllrrrrrlrlllrllrllrr uBlrrrrllrrrrrlrlllrllrllrr = true := by
  rw [uBlrrrrllrrrrrlrlllrllrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrllrllrrl_edge,aBlrrrrllrrrrrlrlllrllrllrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrllrllrrl_ok,uBlrrrrllrrrrrlrlllrllrllrrr_ok⟩

def uBlrrrrllrrrrrlrlllrllrllr : Tree := .split 8 3993 uBlrrrrllrrrrrlrlllrllrllrl uBlrrrrllrrrrrlrlllrllrllrr

theorem uBlrrrrllrrrrrlrlllrllrllr_ok : check table5 aBlrrrrllrrrrrlrlllrllrllr uBlrrrrllrrrrrlrlllrllrllr = true := by
  rw [uBlrrrrllrrrrrlrlllrllrllr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrllrllrl_edge,aBlrrrrllrrrrrlrlllrllrllrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrllrllrl_ok,uBlrrrrllrrrrrlrlllrllrllrr_ok⟩

def uBlrrrrllrrrrrlrlllrllrll : Tree := .split 2 2211 uBlrrrrllrrrrrlrlllrllrlll uBlrrrrllrrrrrlrlllrllrllr

theorem uBlrrrrllrrrrrlrlllrllrll_ok : check table5 aBlrrrrllrrrrrlrlllrllrll uBlrrrrllrrrrrlrlllrllrll = true := by
  rw [uBlrrrrllrrrrrlrlllrllrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrllrlll_edge,aBlrrrrllrrrrrlrlllrllrllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrllrlll_ok,uBlrrrrllrrrrrlrlllrllrllr_ok⟩

def aBlrrrrllrrrrrlrlllrllrlr : Box := ⟨fun i => (#[1000,2211,2211,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrlr_edge : goRight aBlrrrrllrrrrrlrlllrllrl 1 2211 = aBlrrrrllrrrrrlrlllrllrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrlr : Tree := .assign 1 5 [157495,157495,186954,183151,183151,153768,153768] [-18578,-18578,0,-3803,-3803,-22305,-22305]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrlr_ok : check table5 aBlrrrrllrrrrrlrlllrllrlr uBlrrrrllrrrrrlrlllrllrlr = true := by decide

def uBlrrrrllrrrrrlrlllrllrl : Tree := .split 1 2211 uBlrrrrllrrrrrlrlllrllrll uBlrrrrllrrrrrlrlllrllrlr

theorem uBlrrrrllrrrrrlrlllrllrl_ok : check table5 aBlrrrrllrrrrrlrlllrllrl uBlrrrrllrrrrrlrlllrllrl = true := by
  rw [uBlrrrrllrrrrrlrlllrllrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrllrll_edge,aBlrrrrllrrrrrlrlllrllrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrllrll_ok,uBlrrrrllrrrrrlrlllrllrlr_ok⟩

def aBlrrrrllrrrrrlrlllrllrr : Box := ⟨fun i => (#[1000,1815,1815,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrr_edge : goRight aBlrrrrllrrrrrlrlllrllr 3 3003 = aBlrrrrllrrrrrlrlllrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrllrrl : Box := ⟨fun i => (#[1000,1815,1815,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrrl_edge : goLeft aBlrrrrllrrrrrlrlllrllrr 1 2211 = aBlrrrrllrrrrrlrlllrllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrllrrll : Box := ⟨fun i => (#[1000,1815,1815,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrrll_edge : goLeft aBlrrrrllrrrrrlrlllrllrrl 2 2211 = aBlrrrrllrrrrrlrlllrllrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrrll : Tree := .split 8 3993 (.assign 3 4 [175173,177451,177451,173603,173603,161466] [0,0,0,-3848,-3848,-13707]) (.split 4 3333 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 6 3597 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.assign 1 5 [154862,154862,193992,193992,184838,184838,144176] [-39130,-39130,0,0,-9154,-9154,-49816])) (.split 7 3696 (.assign 3 4 [183106,187160,183013,180789,180789,143464] [0,0,-4147,-6371,-6371,-39642]) (.split 2 2013 (.assign 0 1 [433445,382197,382197] [0,-51248,-51248]) (.split 8 4092 (.assign 3 4 [179811,182835,180143,176295,176295,154739] [-923,0,-2692,-6540,-6540,-25995]) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 5 [140855,140855,193992,193992,184838,150793,150793] [-28558,-28558,0,0,-9154,-18620,-18620])))))))) (.split 8 4092 (.assign 3 4 [170064,177451,177451,173603,173603,153816] [0,0,0,-3848,-3848,-16248]) (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 6 3597 (.assign 1 5 [150072,150072,188076,183712,183712,183712,143050] [-38004,-38004,0,-4364,-4364,-4364,-45026]) (.assign 4 8 [84754,91390,106368,106368,125581,125581,125581,125581,125581,125581] [-40827,-34191,-19213,-19213,0,0,0,0,0,0]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrrll_ok : check table5 aBlrrrrllrrrrrlrlllrllrrll uBlrrrrllrrrrrlrlllrllrrll = true := by decide

def aBlrrrrllrrrrrlrlllrllrrlr : Box := ⟨fun i => (#[1000,1815,2211,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrrlr_edge : goRight aBlrrrrllrrrrrlrlllrllrrl 2 2211 = aBlrrrrllrrrrrlrlllrllrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrrlr : Tree := .split 8 3993 (.assign 2 5 [119075,182886,181117,181117,175372,175372,137837] [-40182,0,-1769,-1769,-7514,-7514,-21420]) (.split 4 3333 (.split 1 2013 (.split 0 1221 (.split 2 2409 (.split 6 3597 (.assign 2 4 [150146,190328,190328,184838,184838,155455] [-20265,0,0,-5490,-5490,-14956]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [129017,186607,187530,184838,176295,176295,108900] [-23026,-923,0,-2692,-11235,-11235,-43143])) (.split 2 2409 (.split 6 3597 (.assign 2 4 [150146,190328,190328,184838,184838,155455] [-20265,0,0,-5490,-5490,-14956]) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [105044,186607,187530,184838,176295,176295,92913] [-31012,-923,0,-2692,-11235,-11235,-43143]))) (.assign 2 5 [129017,186607,187530,184838,176295,176295,108900] [-23026,-923,0,-2692,-11235,-11235,-43143]))) (.assign 1 5 [123666,153810,193992,193992,184838,155455,155455] [-50409,-20265,0,0,-9154,-18620,-18620])) (.split 7 3696 (.assign 1 5 [91826,158639,188076,183712,183712,169712,169712] [-85952,-19139,0,-4364,-4364,-8066,-8066]) (.assign 4 8 [84754,91390,91390,111879,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,-11283,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrrlr_ok : check table5 aBlrrrrllrrrrrlrlllrllrrlr uBlrrrrllrrrrrlrlllrllrrlr = true := by decide

def uBlrrrrllrrrrrlrlllrllrrl : Tree := .split 2 2211 uBlrrrrllrrrrrlrlllrllrrll uBlrrrrllrrrrrlrlllrllrrlr

theorem uBlrrrrllrrrrrlrlllrllrrl_ok : check table5 aBlrrrrllrrrrrlrlllrllrrl uBlrrrrllrrrrrlrlllrllrrl = true := by
  rw [uBlrrrrllrrrrrlrlllrllrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrllrrll_edge,aBlrrrrllrrrrrlrlllrllrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrllrrll_ok,uBlrrrrllrrrrrlrlllrllrrlr_ok⟩

def aBlrrrrllrrrrrlrlllrllrrr : Box := ⟨fun i => (#[1000,2211,2211,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrllrrr_edge : goRight aBlrrrrllrrrrrlrlllrllrr 1 2211 = aBlrrrrllrrrrrlrlllrllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrllrrr : Tree := .assign 1 5 [147894,147894,188076,183712,183712,154329,154329] [-19139,-19139,0,-4364,-4364,-12704,-12704]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrllrrr_ok : check table5 aBlrrrrllrrrrrlrlllrllrrr uBlrrrrllrrrrrlrlllrllrrr = true := by decide

def uBlrrrrllrrrrrlrlllrllrr : Tree := .split 1 2211 uBlrrrrllrrrrrlrlllrllrrl uBlrrrrllrrrrrlrlllrllrrr

theorem uBlrrrrllrrrrrlrlllrllrr_ok : check table5 aBlrrrrllrrrrrlrlllrllrr uBlrrrrllrrrrrlrlllrllrr = true := by
  rw [uBlrrrrllrrrrrlrlllrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrllrrl_edge,aBlrrrrllrrrrrlrlllrllrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrllrrl_ok,uBlrrrrllrrrrrlrlllrllrrr_ok⟩

def uBlrrrrllrrrrrlrlllrllr : Tree := .split 3 3003 uBlrrrrllrrrrrlrlllrllrl uBlrrrrllrrrrrlrlllrllrr

theorem uBlrrrrllrrrrrlrlllrllr_ok : check table5 aBlrrrrllrrrrrlrlllrllr uBlrrrrllrrrrrlrlllrllr = true := by
  rw [uBlrrrrllrrrrrlrlllrllr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrllrl_edge,aBlrrrrllrrrrrlrlllrllrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrllrl_ok,uBlrrrrllrrrrrlrlllrllrr_ok⟩

def uBlrrrrllrrrrrlrlllrll : Tree := .split 7 3597 uBlrrrrllrrrrrlrlllrlll uBlrrrrllrrrrrlrlllrllr

theorem uBlrrrrllrrrrrlrlllrll_ok : check table5 aBlrrrrllrrrrrlrlllrll uBlrrrrllrrrrrlrlllrll = true := by
  rw [uBlrrrrllrrrrrlrlllrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrlll_edge,aBlrrrrllrrrrrlrlllrllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrlll_ok,uBlrrrrllrrrrrlrlllrllr_ok⟩

def aBlrrrrllrrrrrlrlllrlr : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlr_edge : goRight aBlrrrrllrrrrrlrlllrl 0 1419 = aBlrrrrllrrrrrlrlllrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrlrl : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3597,3597,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrl_edge : goLeft aBlrrrrllrrrrrlrlllrlr 7 3597 = aBlrrrrllrrrrrlrlllrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrlrl : Tree := .assign 1 5 [117523,117523,186954,183151,183151,183151,183151] [-69431,-69431,0,-3803,-3803,-3803,-3803]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrlrl_ok : check table5 aBlrrrrllrrrrrlrlllrlrl uBlrrrrllrrrrrlrlllrlrl = true := by decide

def aBlrrrrllrrrrrlrlllrlrr : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrr_edge : goRight aBlrrrrllrrrrrlrlllrlr 7 3597 = aBlrrrrllrrrrrlrlllrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrlrrl : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrl_edge : goLeft aBlrrrrllrrrrrlrlllrlrr 3 3003 = aBlrrrrllrrrrrlrlllrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrlrrll : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrll_edge : goLeft aBlrrrrllrrrrrlrlllrlrrl 1 2211 = aBlrrrrllrrrrrlrlllrlrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrlrrlll : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrlll_edge : goLeft aBlrrrrllrrrrrlrlllrlrrll 2 2211 = aBlrrrrllrrrrrlrlllrlrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrlrrlll : Tree := .split 0 1617 (.split 4 3333 (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.split 8 3993 (.split 3 2805 (.assign 0 2 [283635,298775,298775,235373] [0,0,0,-48262]) (.assign 3 4 [173631,182835,180143,176295,176295,159225] [-4685,0,-2692,-6540,-6540,-19091])) (.split 2 2112 (.assign 0 2 [275192,313999,313999,191141] [0,0,0,-84051]) (.assign 1 5 [142228,159417,201831,203518,184838,150793,150793] [-45747,-28558,-1687,0,-18680,-37182,-37182])))) (.split 0 1518 (.split 8 3993 (.split 3 2805 (.assign 0 2 [283635,298775,298775,235373] [0,0,0,-48262]) (.assign 3 4 [165444,177451,177451,173603,173603,156533] [-1993,0,0,-3848,-3848,-10904])) (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.split 6 3597 (.assign 1 5 [149511,149511,186954,183151,183151,183151,142489] [-37443,-37443,0,-3803,-3803,-3803,-44465]) (.assign 4 8 [84754,91390,106368,106368,123162,123162,123162,123162,123162,123162] [-38408,-31772,-16794,-16794,0,0,0,0,0,0])))) (.assign 0 2 [277977,298775,298775,203158] [0,0,0,-74819]))) (.assign 0 2 [287003,298775,298775,212184] [0,0,0,-74819])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrlrrlll_ok : check table5 aBlrrrrllrrrrrlrlllrlrrlll uBlrrrrllrrrrrlrlllrlrrlll = true := by decide

def aBlrrrrllrrrrrlrlllrlrrllr : Box := ⟨fun i => (#[1419,1815,2211,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrllr_edge : goRight aBlrrrrllrrrrrlrlllrlrrll 2 2211 = aBlrrrrllrrrrrlrlllrlrrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrlrrllr : Tree := .split 3 2805 (.assign 0 2 [263209,267735,267735,235373] [0,0,0,-27836]) (.split 4 3333 (.split 8 3993 (.assign 2 5 [125960,182845,187530,184838,176295,176295,138760] [-41105,-4685,0,-2692,-11235,-11235,-28305]) (.split 6 3597 (.assign 2 4 [157632,194052,192190,186700,186700,157317] [-22127,0,-1862,-7352,-7352,-22442]) (.split 6 3696 (.split 2 2409 (.split 0 1617 (.split 1 2013 (.split 3 2904 (.assign 0 2 [269657,293671,293671,214081] [0,0,0,-55576]) (.assign 2 4 [150470,189117,189051,184904,180855,165472] [-30282,0,-66,-4213,-8262,-15280])) (.assign 1 5 [144745,174889,203693,201831,186700,172700,150815] [-45769,-22127,0,-1862,-16993,-24316,-39699])) (.assign 0 3 [255267,283794,290888,231050,160896] [-18866,-7094,0,-59838,-113237])) (.assign 2 5 [138029,184300,188985,184838,180789,173022,105627] [-19753,-1412,0,-4147,-8196,-12690,-52155])) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0])))) (.split 6 3597 (.assign 2 4 [157632,194052,186700,186700,186700,157317] [-22127,0,-7352,-7352,-7352,-22442]) (.assign 4 8 [84754,91390,106368,106368,116415,116415,116415,116415,116415,116415] [-31661,-25025,-10047,-10047,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrlrrllr_ok : check table5 aBlrrrrllrrrrrlrlllrlrrllr uBlrrrrllrrrrrlrlllrlrrllr = true := by decide

def uBlrrrrllrrrrrlrlllrlrrll : Tree := .split 2 2211 uBlrrrrllrrrrrlrlllrlrrlll uBlrrrrllrrrrrlrlllrlrrllr

theorem uBlrrrrllrrrrrlrlllrlrrll_ok : check table5 aBlrrrrllrrrrrlrlllrlrrll uBlrrrrllrrrrrlrlllrlrrll = true := by
  rw [uBlrrrrllrrrrrlrlllrlrrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrlrrlll_edge,aBlrrrrllrrrrrlrlllrlrrllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrlrrlll_ok,uBlrrrrllrrrrrlrlllrlrrllr_ok⟩

def aBlrrrrllrrrrrlrlllrlrrlr : Box := ⟨fun i => (#[1419,2211,2211,2607,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3003,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrlr_edge : goRight aBlrrrrllrrrrrlrlllrlrrl 1 2211 = aBlrrrrllrrrrrlrlllrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrlrrlr : Tree := .assign 1 5 [157495,157495,186954,183151,183151,153768,153768] [-18578,-18578,0,-3803,-3803,-22305,-22305]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrlrrlr_ok : check table5 aBlrrrrllrrrrrlrlllrlrrlr uBlrrrrllrrrrrlrlllrlrrlr = true := by decide

def uBlrrrrllrrrrrlrlllrlrrl : Tree := .split 1 2211 uBlrrrrllrrrrrlrlllrlrrll uBlrrrrllrrrrrlrlllrlrrlr

theorem uBlrrrrllrrrrrlrlllrlrrl_ok : check table5 aBlrrrrllrrrrrlrlllrlrrl uBlrrrrllrrrrrlrlllrlrrl = true := by
  rw [uBlrrrrllrrrrrlrlllrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrlrrll_edge,aBlrrrrllrrrrrlrlllrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrlrrll_ok,uBlrrrrllrrrrrlrlllrlrrlr_ok⟩

def aBlrrrrllrrrrrlrlllrlrrr : Box := ⟨fun i => (#[1419,1815,1815,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrr_edge : goRight aBlrrrrllrrrrrlrlllrlrr 3 3003 = aBlrrrrllrrrrrlrlllrlrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrlrrrl : Box := ⟨fun i => (#[1419,1815,1815,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrrl_edge : goLeft aBlrrrrllrrrrrlrlllrlrrr 1 2211 = aBlrrrrllrrrrrlrlllrlrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrlrrrll : Box := ⟨fun i => (#[1419,1815,1815,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrrll_edge : goLeft aBlrrrrllrrrrrlrlllrlrrrl 2 2211 = aBlrrrrllrrrrrlrlllrlrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrlrrrll : Tree := .split 8 3993 (.assign 3 4 [175173,177451,177451,173603,173603,161466] [0,0,0,-3848,-3848,-13707]) (.split 4 3333 (.split 2 2013 (.assign 0 1 [366175,348562,348562] [0,-17613,-17613]) (.split 6 3597 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 3 3168 (.assign 0 3 [284167,312694,323537,209572,171633] [-29603,-10843,0,-113965,-142137]) (.assign 3 4 [184958,184958,182153,182153,176408,149741] [0,0,-2805,-2805,-8550,-35217]))) (.assign 1 5 [154862,154862,193992,193992,184838,184838,144176] [-39130,-39130,0,0,-9154,-9154,-49816])) (.split 7 3696 (.assign 3 4 [183106,187160,183013,180789,180789,143464] [0,0,-4147,-6371,-6371,-39642]) (.split 1 2013 (.split 8 4092 (.assign 3 4 [179811,182835,180143,176295,176295,154739] [-923,0,-2692,-6540,-6540,-25995]) (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 3 3168 (.assign 0 3 [284167,312694,323537,209572,171633] [-29603,-10843,0,-113965,-142137]) (.assign 3 9 [107060,107060,136692,151670,157181,170883,125581,125581,125581,125581,125581] [-63823,-63823,-34191,-19213,-13702,0,-45302,-45302,-45302,-45302,-45302])))) (.split 6 3696 (.assign 1 5 [140134,140134,193992,193992,184838,166061,144176] [-39130,-39130,0,0,-9154,-13203,-35088]) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0])))))) (.split 8 4092 (.assign 3 4 [170064,177451,177451,173603,173603,153816] [0,0,0,-3848,-3848,-16248]) (.split 6 3597 (.split 5 3498 (.assign 3 4 [172682,183091,183091,181709,174985,143464] [0,0,0,-1382,-8106,-29218]) (.assign 4 8 [84754,99654,99654,106368,125581,125581,125581,125581,125581,125581] [-40827,-25927,-25927,-19213,0,0,0,0,0,0])) (.assign 4 8 [84754,91390,106368,106368,125581,125581,125581,125581,125581,125581] [-40827,-34191,-19213,-19213,0,0,0,0,0,0]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrlrrrll_ok : check table5 aBlrrrrllrrrrrlrlllrlrrrll uBlrrrrllrrrrrlrlllrlrrrll = true := by decide

def aBlrrrrllrrrrrlrlllrlrrrlr : Box := ⟨fun i => (#[1419,1815,2211,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrrlr_edge : goRight aBlrrrrllrrrrrlrlllrlrrrl 2 2211 = aBlrrrrllrrrrrlrlllrlrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrlrrrlr : Tree := .split 8 3993 (.assign 2 5 [119075,182886,181117,181117,175372,175372,137837] [-40182,0,-1769,-1769,-7514,-7514,-21420]) (.split 4 3333 (.split 1 2013 (.split 6 3597 (.assign 2 4 [150146,190328,190328,184838,184838,155455] [-20265,0,0,-5490,-5490,-14956]) (.split 6 3696 (.assign 2 4 [148803,188985,188985,184838,180789,165406] [-30216,0,0,-4147,-8196,-13613]) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0]))) (.assign 1 5 [123666,153810,193992,193992,184838,155455,155455] [-50409,-20265,0,0,-9154,-18620,-18620])) (.split 7 3696 (.assign 1 5 [91826,158639,188076,183712,183712,169712,169712] [-85952,-19139,0,-4364,-4364,-8066,-8066]) (.assign 4 8 [84754,91390,91390,111879,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,-11283,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrlrrrlr_ok : check table5 aBlrrrrllrrrrrlrlllrlrrrlr uBlrrrrllrrrrrlrlllrlrrrlr = true := by decide

def uBlrrrrllrrrrrlrlllrlrrrl : Tree := .split 2 2211 uBlrrrrllrrrrrlrlllrlrrrll uBlrrrrllrrrrrlrlllrlrrrlr

theorem uBlrrrrllrrrrrlrlllrlrrrl_ok : check table5 aBlrrrrllrrrrrlrlllrlrrrl uBlrrrrllrrrrrlrlllrlrrrl = true := by
  rw [uBlrrrrllrrrrrlrlllrlrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrlrrrll_edge,aBlrrrrllrrrrrlrlllrlrrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrlrrrll_ok,uBlrrrrllrrrrrlrlllrlrrrlr_ok⟩

def aBlrrrrllrrrrrlrlllrlrrrr : Box := ⟨fun i => (#[1419,2211,2211,3003,3102,3399,3399,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrlrrrr_edge : goRight aBlrrrrllrrrrrlrlllrlrrr 1 2211 = aBlrrrrllrrrrrlrlllrlrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrlrrrr : Tree := .assign 1 5 [147894,147894,188076,183712,183712,154329,154329] [-19139,-19139,0,-4364,-4364,-12704,-12704]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrlrrrr_ok : check table5 aBlrrrrllrrrrrlrlllrlrrrr uBlrrrrllrrrrrlrlllrlrrrr = true := by decide

def uBlrrrrllrrrrrlrlllrlrrr : Tree := .split 1 2211 uBlrrrrllrrrrrlrlllrlrrrl uBlrrrrllrrrrrlrlllrlrrrr

theorem uBlrrrrllrrrrrlrlllrlrrr_ok : check table5 aBlrrrrllrrrrrlrlllrlrrr uBlrrrrllrrrrrlrlllrlrrr = true := by
  rw [uBlrrrrllrrrrrlrlllrlrrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrlrrrl_edge,aBlrrrrllrrrrrlrlllrlrrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrlrrrl_ok,uBlrrrrllrrrrrlrlllrlrrrr_ok⟩

def uBlrrrrllrrrrrlrlllrlrr : Tree := .split 3 3003 uBlrrrrllrrrrrlrlllrlrrl uBlrrrrllrrrrrlrlllrlrrr

theorem uBlrrrrllrrrrrlrlllrlrr_ok : check table5 aBlrrrrllrrrrrlrlllrlrr uBlrrrrllrrrrrlrlllrlrr = true := by
  rw [uBlrrrrllrrrrrlrlllrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrlrrl_edge,aBlrrrrllrrrrrlrlllrlrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrlrrl_ok,uBlrrrrllrrrrrlrlllrlrrr_ok⟩

def uBlrrrrllrrrrrlrlllrlr : Tree := .split 7 3597 uBlrrrrllrrrrrlrlllrlrl uBlrrrrllrrrrrlrlllrlrr

theorem uBlrrrrllrrrrrlrlllrlr_ok : check table5 aBlrrrrllrrrrrlrlllrlr uBlrrrrllrrrrrlrlllrlr = true := by
  rw [uBlrrrrllrrrrrlrlllrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrlrl_edge,aBlrrrrllrrrrrlrlllrlrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrlrl_ok,uBlrrrrllrrrrrlrlllrlrr_ok⟩

def uBlrrrrllrrrrrlrlllrl : Tree := .split 0 1419 uBlrrrrllrrrrrlrlllrll uBlrrrrllrrrrrlrlllrlr

theorem uBlrrrrllrrrrrlrlllrl_ok : check table5 aBlrrrrllrrrrrlrlllrl uBlrrrrllrrrrrlrlllrl = true := by
  rw [uBlrrrrllrrrrrlrlllrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrll_edge,aBlrrrrllrrrrrlrlllrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrll_ok,uBlrrrrllrrrrrlrlllrlr_ok⟩

def aBlrrrrllrrrrrlrlllrr : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrr_edge : goRight aBlrrrrllrrrrrlrlllr 7 3795 = aBlrrrrllrrrrrlrlllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrl : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3597,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrl_edge : goLeft aBlrrrrllrrrrrlrlllrr 0 1419 = aBlrrrrllrrrrrlrlllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrll : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrll_edge : goLeft aBlrrrrllrrrrrlrlllrrl 4 3333 = aBlrrrrllrrrrrlrlllrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrlll : Box := ⟨fun i => (#[1000,1815,1815,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2211,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrlll_edge : goLeft aBlrrrrllrrrrrlrlllrrll 2 2211 = aBlrrrrllrrrrrlrlllrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrlll : Tree := .split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 3 2970 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 6 3597 (.assign 1 6 [119840,119840,188641,190328,184838,184838,103218,103218] [-28558,-28558,-1687,0,-5490,-5490,-45180,-45180]) (.split 3 2772 (.assign 0 2 [268307,298775,298775,223002] [0,0,0,-45305]) (.assign 1 6 [103570,103570,181932,184838,184838,170697,123122,123122] [-48462,-48462,0,0,0,-11235,-28910,-28910])))) (.split 6 3597 (.split 7 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 5 [175499,175499,202370,204057,184838,184838,103218] [-28558,-28558,-1687,0,-19219,-19219,-100839])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 4 [175499,175499,202370,202370,165667,165667] [-9387,-9387,0,0,-19219,-19219]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])))) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 6 [100282,100282,186167,186167,184838,174932,127357,127357] [-52697,-52697,0,0,-1329,-11235,-25622,-25622])) (.split 6 3597 (.split 7 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 5 [165434,165434,193992,193992,184838,184838,103218] [-28558,-28558,0,0,-9154,-9154,-90774])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 4 [165434,165434,193992,193992,157289,157289] [-1009,-1009,0,0,-9154,-9154]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrlll_ok : check table5 aBlrrrrllrrrrrlrlllrrlll uBlrrrrllrrrrrlrlllrrlll = true := by decide

def aBlrrrrllrrrrrlrlllrrllr : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllr_edge : goRight aBlrrrrllrrrrrlrlllrrll 2 2211 = aBlrrrrllrrrrrlrlllrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrllrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3333,3333,3597,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllrl_edge : goLeft aBlrrrrllrrrrrlrlllrrllr 8 3993 = aBlrrrrllrrrrrlrlllrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrllrl : Tree := .assign 2 5 [121441,167247,187530,184838,176295,155107,155107] [-57452,-11646,0,-2692,-11235,-23786,-23786]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrllrl_ok : check table5 aBlrrrrllrrrrrlrlllrrllrl uBlrrrrllrrrrrlrlllrrllrl = true := by decide

def aBlrrrrllrrrrrlrlllrrllrr : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllrr_edge : goRight aBlrrrrllrrrrrlrlllrrllr 8 3993 = aBlrrrrllrrrrrlrlllrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrllrrl : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllrrl_edge : goLeft aBlrrrrllrrrrrlrlllrrllrr 1 2211 = aBlrrrrllrrrrrlrlllrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrllrrll : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3333,3333,3597,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllrrll_edge : goLeft aBlrrrrllrrrrrlrlllrrllrrl 6 3597 = aBlrrrrllrrrrrlrlllrrllrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrllrrlll : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,2970,3333,3597,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllrrlll_edge : goLeft aBlrrrrllrrrrrlrlllrrllrrll 3 2970 = aBlrrrrllrrrrrlrlllrrllrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrllrrlll : Tree := .split 6 3498 (.assign 1 4 [151384,191330,202370,202370,182608,182608] [-45041,-5095,0,0,-13817,-13817]) (.split 7 3993 (.split 1 2013 (.split 0 1221 (.split 2 2409 (.split 3 2772 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 2 [252808,293671,293671,207665] [0,0,0,-45143])) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [141247,170045,190328,184838,184838,145148,104882] [-19008,-1687,0,-5490,-5490,-26584,-55373])) (.split 2 2409 (.split 3 2772 (.assign 0 2 [268145,293671,293671,223002] [0,0,0,-45143]) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 4 3201 (.assign 1 4 [154531,187080,208812,208812,164573,164573] [-32549,0,0,0,-22507,-22507]) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 1 4 [149556,188634,202370,202370,173030,173030] [-41006,-1928,0,0,-17532,-17532]))))) (.assign 2 5 [141247,170045,190328,184838,184838,145148,104882] [-19008,-1687,0,-5490,-5490,-26584,-55373]))) (.assign 1 4 [164927,183792,202370,202370,169668,169668] [-23960,-5095,0,0,-19219,-19219])) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrllrrlll_ok : check table5 aBlrrrrllrrrrrlrlllrrllrrlll uBlrrrrllrrrrrlrlllrrllrrlll = true := by decide

def aBlrrrrllrrrrrlrlllrrllrrllr : Box := ⟨fun i => (#[1000,1815,2211,2970,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3333,3333,3597,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllrrllr_edge : goRight aBlrrrrllrrrrrlrlllrrllrrll 3 2970 = aBlrrrrllrrrrrlrlllrrllrrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrllrrllr : Tree := .split 6 3498 (.assign 1 4 [143006,182952,193992,193992,177513,177513] [-39946,0,0,0,-5439,-5439]) (.split 7 3993 (.split 8 4092 (.assign 2 5 [106572,187129,190328,184838,184838,160545,134960] [-62890,0,0,-5490,-5490,-26584,-34502]) (.split 0 1221 (.split 1 2013 (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 2 5 [131104,187129,190328,184838,184838,160545,120279] [-34405,0,0,-5490,-5490,-26584,-45230])) (.assign 1 4 [154862,173727,193992,193992,164573,164573] [-18865,0,0,0,-9154,-9154])) (.split 1 2013 (.split 2 2409 (.split 3 3135 (.split 4 3201 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 4 [149810,182359,204344,204344,164573,164573] [-32549,0,0,0,-17786,-17786])) (.assign 4 8 [67393,91390,99654,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-9166,0,0,0,0,0,0])) (.assign 3 9 [94622,94622,130715,138979,155740,164906,125581,125581,125581,125581,125581] [-70284,-70284,-34191,-25927,-9166,0,-39325,-39325,-39325,-39325,-39325])) (.assign 2 5 [131104,187129,190328,184838,184838,160545,120279] [-34405,0,0,-5490,-5490,-26584,-45230])) (.assign 1 4 [154862,173727,193992,193992,164573,164573] [-18865,0,0,0,-9154,-9154])))) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrllrrllr_ok : check table5 aBlrrrrllrrrrrlrlllrrllrrllr uBlrrrrllrrrrrlrlllrrllrrllr = true := by decide

def uBlrrrrllrrrrrlrlllrrllrrll : Tree := .split 3 2970 uBlrrrrllrrrrrlrlllrrllrrlll uBlrrrrllrrrrrlrlllrrllrrllr

theorem uBlrrrrllrrrrrlrlllrrllrrll_ok : check table5 aBlrrrrllrrrrrlrlllrrllrrll uBlrrrrllrrrrrlrlllrrllrrll = true := by
  rw [uBlrrrrllrrrrrlrlllrrllrrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrllrrlll_edge,aBlrrrrllrrrrrlrlllrrllrrllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrllrrlll_ok,uBlrrrrllrrrrrlrlllrrllrrllr_ok⟩

def aBlrrrrllrrrrrlrlllrrllrrlr : Box := ⟨fun i => (#[1000,1815,2211,2607,3102,3399,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2211,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllrrlr_edge : goRight aBlrrrrllrrrrrlrlllrrllrrl 6 3597 = aBlrrrrllrrrrrlrlllrrllrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrllrrlr : Tree := .assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrllrrlr_ok : check table5 aBlrrrrllrrrrrlrlllrrllrrlr uBlrrrrllrrrrrlrlllrrllrrlr = true := by decide

def uBlrrrrllrrrrrlrlllrrllrrl : Tree := .split 6 3597 uBlrrrrllrrrrrlrlllrrllrrll uBlrrrrllrrrrrlrlllrrllrrlr

theorem uBlrrrrllrrrrrlrlllrrllrrl_ok : check table5 aBlrrrrllrrrrrlrlllrrllrrl uBlrrrrllrrrrrlrlllrrllrrl = true := by
  rw [uBlrrrrllrrrrrlrlllrrllrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrllrrll_edge,aBlrrrrllrrrrrlrlllrrllrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrllrrll_ok,uBlrrrrllrrrrrlrlllrrllrrlr_ok⟩

def aBlrrrrllrrrrrlrlllrrllrrr : Box := ⟨fun i => (#[1000,2211,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrllrrr_edge : goRight aBlrrrrllrrrrrlrlllrrllrr 1 2211 = aBlrrrrllrrrrrlrlllrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrllrrr : Tree := .split 6 3597 (.assign 1 4 [175414,175414,193992,193992,164573,164573] [0,0,0,0,-10841,-10841]) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrllrrr_ok : check table5 aBlrrrrllrrrrrlrlllrrllrrr uBlrrrrllrrrrrlrlllrrllrrr = true := by decide

def uBlrrrrllrrrrrlrlllrrllrr : Tree := .split 1 2211 uBlrrrrllrrrrrlrlllrrllrrl uBlrrrrllrrrrrlrlllrrllrrr

theorem uBlrrrrllrrrrrlrlllrrllrr_ok : check table5 aBlrrrrllrrrrrlrlllrrllrr uBlrrrrllrrrrrlrlllrrllrr = true := by
  rw [uBlrrrrllrrrrrlrlllrrllrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrllrrl_edge,aBlrrrrllrrrrrlrlllrrllrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrllrrl_ok,uBlrrrrllrrrrrlrlllrrllrrr_ok⟩

def uBlrrrrllrrrrrlrlllrrllr : Tree := .split 8 3993 uBlrrrrllrrrrrlrlllrrllrl uBlrrrrllrrrrrlrlllrrllrr

theorem uBlrrrrllrrrrrlrlllrrllr_ok : check table5 aBlrrrrllrrrrrlrlllrrllr uBlrrrrllrrrrrlrlllrrllr = true := by
  rw [uBlrrrrllrrrrrlrlllrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrllrl_edge,aBlrrrrllrrrrrlrlllrrllrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrllrl_ok,uBlrrrrllrrrrrlrlllrrllrr_ok⟩

def uBlrrrrllrrrrrlrlllrrll : Tree := .split 2 2211 uBlrrrrllrrrrrlrlllrrlll uBlrrrrllrrrrrlrlllrrllr

theorem uBlrrrrllrrrrrlrlllrrll_ok : check table5 aBlrrrrllrrrrrlrlllrrll uBlrrrrllrrrrrlrlllrrll = true := by
  rw [uBlrrrrllrrrrrlrlllrrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrlll_edge,aBlrrrrllrrrrrlrlllrrllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrlll_ok,uBlrrrrllrrrrrlrlllrrllr_ok⟩

def aBlrrrrllrrrrrlrlllrrlr : Box := ⟨fun i => (#[1000,1815,1815,2607,3333,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,2607,3399,3597,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrlr_edge : goRight aBlrrrrllrrrrrlrlllrrl 4 3333 = aBlrrrrllrrrrrlrlllrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrlr : Tree := .assign 4 8 [84754,91390,91390,116415,116415,116415,116415,116415,116415,116415] [-31661,-25025,-25025,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrlr_ok : check table5 aBlrrrrllrrrrrlrlllrrlr uBlrrrrllrrrrrlrlllrrlr = true := by decide

def uBlrrrrllrrrrrlrlllrrl : Tree := .split 4 3333 uBlrrrrllrrrrrlrlllrrll uBlrrrrllrrrrrlrlllrrlr

theorem uBlrrrrllrrrrrlrlllrrl_ok : check table5 aBlrrrrllrrrrrlrlllrrl uBlrrrrllrrrrrlrlllrrl = true := by
  rw [uBlrrrrllrrrrrlrlllrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrll_edge,aBlrrrrllrrrrrlrlllrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrll_ok,uBlrrrrllrrrrrlrlllrrlr_ok⟩

def aBlrrrrllrrrrrlrlllrrr : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrr_edge : goRight aBlrrrrllrrrrrlrlllrr 0 1419 = aBlrrrrllrrrrrlrlllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrrl : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrl_edge : goLeft aBlrrrrllrrrrrlrlllrrr 4 3333 = aBlrrrrllrrrrrlrlllrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrrll : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrll_edge : goLeft aBlrrrrllrrrrrlrlllrrrl 2 2211 = aBlrrrrllrrrrrlrlllrrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrrlll : Box := ⟨fun i => (#[1419,1815,1815,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2013,2013,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlll_edge : goLeft aBlrrrrllrrrrrlrlllrrrll 2 2013 = aBlrrrrllrrrrrlrlllrrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrlll : Tree := .assign 0 1 [366175,348562,348562] [0,-17613,-17613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrlll_ok : check table5 aBlrrrrllrrrrrlrlllrrrlll uBlrrrrllrrrrrlrlllrrrlll = true := by decide

def aBlrrrrllrrrrrlrlllrrrllr : Box := ⟨fun i => (#[1419,1815,2013,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrllr_edge : goRight aBlrrrrllrrrrrlrlllrrrll 2 2013 = aBlrrrrllrrrrrlrlllrrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrrllrl : Box := ⟨fun i => (#[1419,1815,2013,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,2970,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrllrl_edge : goLeft aBlrrrrllrrrrrlrlllrrrllr 3 2970 = aBlrrrrllrrrrrlrlllrrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrllrl : Tree := .split 0 1617 (.split 8 3993 (.split 1 2013 (.assign 0 2 [282962,312694,312694,199009] [0,0,0,-83953]) (.split 6 3597 (.split 1 2112 (.assign 0 2 [271034,305869,305869,199009] [0,0,0,-72025]) (.assign 1 6 [119840,119840,188641,190328,184838,184838,103218,103218] [-28558,-28558,-1687,0,-5490,-5490,-45180,-45180])) (.split 1 2112 (.assign 0 2 [271034,305869,305869,199009] [0,0,0,-72025]) (.split 3 2772 (.assign 0 2 [287494,298775,298775,242189] [0,0,0,-45305]) (.assign 1 6 [103570,103570,181932,184838,184838,170697,123122,123122] [-48462,-48462,0,0,0,-11235,-28910,-28910]))))) (.split 1 2013 (.assign 0 2 [282962,312694,312694,199009] [0,0,0,-83953]) (.split 7 3993 (.split 6 3597 (.split 3 2772 (.assign 0 2 [287494,298775,298775,242189] [0,0,0,-45305]) (.split 1 2112 (.assign 0 2 [271034,305869,305869,199009] [0,0,0,-72025]) (.assign 1 5 [173812,173812,203837,202370,186305,186305,104685] [-30025,-30025,0,-1467,-17532,-17532,-99152]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])) (.split 6 3597 (.split 3 2772 (.assign 0 2 [287494,298775,298775,242189] [0,0,0,-45305]) (.split 1 2112 (.assign 0 2 [271034,305869,305869,199009] [0,0,0,-72025]) (.assign 1 4 [173812,173812,202370,202370,165667,165667] [-9387,-9387,0,0,-17532,-17532]))) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0]))))) (.assign 0 3 [270248,298775,303878,233844,157692] [-15662,-5103,0,-70034,-128218])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrllrl_ok : check table5 aBlrrrrllrrrrrlrlllrrrllrl uBlrrrrllrrrrrlrlllrrrllrl = true := by decide
#print axioms A023393M5.uBlrrrrllrrrrrlrlllrrrllrl_ok

def aBlrrrrllrrrrrlrlllrrrllrr : Box := ⟨fun i => (#[1419,1815,2013,2970,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2211,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrllrr_edge : goRight aBlrrrrllrrrrrlrlllrrrllr 3 2970 = aBlrrrrllrrrrrlrlllrrrllrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrllrr : Tree := .split 8 3993 (.split 6 3597 (.assign 3 4 [173346,176545,179348,179348,163744,163744] [-3199,0,0,0,-12801,-12801]) (.split 6 3696 (.assign 3 4 [171444,174643,176642,176642,163744,163744] [-3199,0,0,0,-10899,-10899]) (.assign 5 7 [91390,111879,116415,116415,127850,127850,127850,127850,127850] [-36460,-15971,-11435,-11435,0,0,0,0,0]))) (.split 7 3993 (.split 6 3597 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 3 3135 (.assign 0 3 [284167,312694,322501,213778,169045] [-27015,-9807,0,-108723,-142137]) (.split 4 3234 (.assign 0 3 [290501,312694,325740,200934,200934] [-35239,-13046,0,-124806,-124806]) (.assign 3 9 [94622,111726,130715,130715,155740,162487,123162,123162,123162,123162,123162] [-67865,-50761,-31772,-31772,-6747,0,-39325,-39325,-39325,-39325,-39325])))) (.split 5 3498 (.assign 1 4 [167898,167898,193992,193992,169117,152366] [-6658,-6658,0,0,-5439,-22190]) (.assign 5 7 [99654,99654,116415,123162,127850,127850,127850,127850,127850] [-28196,-28196,-11435,-4688,0,0,0,0,0]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])) (.split 6 3597 (.split 1 2013 (.split 6 3498 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 5 [116142,162442,187334,193992,193992,161002,161002] [-69735,-23435,-6658,0,0,-24875,-24875])) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0])) (.split 5 3498 (.assign 1 4 [167898,167898,193992,193992,169117,152366] [-6658,-6658,0,0,-5439,-22190]) (.assign 5 7 [99654,99654,123162,123162,127850,127850,127850,127850,127850] [-28196,-28196,-4688,-4688,0,0,0,0,0]))) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrllrr_ok : check table5 aBlrrrrllrrrrrlrlllrrrllrr uBlrrrrllrrrrrlrlllrrrllrr = true := by decide

def uBlrrrrllrrrrrlrlllrrrllr : Tree := .split 3 2970 uBlrrrrllrrrrrlrlllrrrllrl uBlrrrrllrrrrrlrlllrrrllrr

theorem uBlrrrrllrrrrrlrlllrrrllr_ok : check table5 aBlrrrrllrrrrrlrlllrrrllr uBlrrrrllrrrrrlrlllrrrllr = true := by
  rw [uBlrrrrllrrrrrlrlllrrrllr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrrllrl_edge,aBlrrrrllrrrrrlrlllrrrllrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrrllrl_ok,uBlrrrrllrrrrrlrlllrrrllrr_ok⟩

def uBlrrrrllrrrrrlrlllrrrll : Tree := .split 2 2013 uBlrrrrllrrrrrlrlllrrrlll uBlrrrrllrrrrrlrlllrrrllr

theorem uBlrrrrllrrrrrlrlllrrrll_ok : check table5 aBlrrrrllrrrrrlrlllrrrll uBlrrrrllrrrrrlrlllrrrll = true := by
  rw [uBlrrrrllrrrrrlrlllrrrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrrlll_edge,aBlrrrrllrrrrrlrlllrrrllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrrlll_ok,uBlrrrrllrrrrrlrlllrrrllr_ok⟩

def aBlrrrrllrrrrrlrlllrrrlr : Box := ⟨fun i => (#[1419,1815,2211,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlr_edge : goRight aBlrrrrllrrrrrlrlllrrrl 2 2211 = aBlrrrrllrrrrrlrlllrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrrlrl : Box := ⟨fun i => (#[1419,1815,2211,2607,3102,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3333,3333,3597,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlrl_edge : goLeft aBlrrrrllrrrrrlrlllrrrlr 8 3993 = aBlrrrrllrrrrrlrlllrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrlrl : Tree := .assign 2 5 [121441,167247,187530,184838,176295,155107,155107] [-57452,-11646,0,-2692,-11235,-23786,-23786]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrlrl_ok : check table5 aBlrrrrllrrrrrlrlllrrrlrl uBlrrrrllrrrrrlrlllrrrlrl = true := by decide

def aBlrrrrllrrrrrlrlllrrrlrr : Box := ⟨fun i => (#[1419,1815,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlrr_edge : goRight aBlrrrrllrrrrrlrlllrrrlr 8 3993 = aBlrrrrllrrrrrlrlllrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrrlrrl : Box := ⟨fun i => (#[1419,1815,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlrrl_edge : goLeft aBlrrrrllrrrrrlrlllrrrlrr 1 2211 = aBlrrrrllrrrrrlrlllrrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrrlrrll : Box := ⟨fun i => (#[1419,1815,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3333,3333,3597,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlrrll_edge : goLeft aBlrrrrllrrrrrlrlllrrrlrrl 6 3597 = aBlrrrrllrrrrrlrlllrrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlllrrrlrrlll : Box := ⟨fun i => (#[1419,1815,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,2970,3333,3597,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlrrlll_edge : goLeft aBlrrrrllrrrrrlrlllrrrlrrll 3 2970 = aBlrrrrllrrrrrlrlllrrrlrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrlrrlll : Tree := .split 6 3498 (.assign 1 4 [151384,191330,202370,202370,182608,182608] [-45041,-5095,0,0,-13817,-13817]) (.split 7 3993 (.split 0 1617 (.split 2 2409 (.split 4 3201 (.assign 0 3 [227083,283794,288711,233658,171309] [-34649,-4917,0,-55053,-90423]) (.split 1 2013 (.split 3 2772 (.assign 0 2 [287332,293671,293671,242189] [0,0,0,-45143]) (.split 8 4092 (.split 2 2310 (.assign 0 2 [273556,303288,303288,199009] [0,0,0,-74547]) (.assign 2 5 [129128,177986,190328,184838,184838,153022,133523] [-39171,0,0,-5490,-5490,-24964,-34776])) (.assign 4 8 [67393,91390,99654,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-9166,0,0,0,0,0,0]))) (.assign 1 4 [164927,183792,202370,202370,169668,169668] [-23960,-5095,0,0,-19219,-19219]))) (.assign 2 5 [141247,170045,190328,184838,184838,145148,104882] [-19008,-1687,0,-5490,-5490,-26584,-55373])) (.assign 0 3 [239208,267735,268948,229954,153802] [-11772,-1213,0,-38994,-97178])) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrlrrlll_ok : check table5 aBlrrrrllrrrrrlrlllrrrlrrlll uBlrrrrllrrrrrlrlllrrrlrrlll = true := by decide

def aBlrrrrllrrrrrlrlllrrrlrrllr : Box := ⟨fun i => (#[1419,1815,2211,2970,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3333,3333,3597,3597,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlrrllr_edge : goRight aBlrrrrllrrrrrlrlllrrrlrrll 3 2970 = aBlrrrrllrrrrrlrlllrrrlrrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrlrrllr : Tree := .split 6 3498 (.assign 1 4 [143006,182952,193992,193992,177513,177513] [-39946,0,0,0,-5439,-5439]) (.split 7 3993 (.split 8 4092 (.assign 2 5 [106572,187129,190328,184838,184838,160545,134960] [-62890,0,0,-5490,-5490,-26584,-34502]) (.split 2 2409 (.split 1 2013 (.split 0 1617 (.split 3 3135 (.split 4 3201 (.split 6 3531 (.assign 1 4 [144863,188094,204344,204344,173302,173302] [-43231,0,0,0,-14792,-14792]) (.split 7 3894 (.split 7 3828 (.assign 2 4 [151935,194920,194344,187134,187134,152233] [-22561,0,-576,-7786,-7786,-22263]) (.assign 5 7 [91390,102044,117739,125581,127850,127850,127850,127850,127850] [-36460,-25806,-10111,-2269,0,0,0,0,0])) (.assign 5 7 [91390,102044,120136,125581,127850,127850,127850,127850,127850] [-36460,-25806,-7714,-2269,0,0,0,0,0]))) (.assign 4 8 [67393,91390,99654,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-9166,0,0,0,0,0,0])) (.assign 3 9 [94622,94622,130715,138979,155740,164906,125581,125581,125581,125581,125581] [-70284,-70284,-34191,-25927,-9166,0,-39325,-39325,-39325,-39325,-39325])) (.split 3 3135 (.assign 0 3 [265144,293671,308429,218729,173996] [-31966,-14758,0,-89700,-123114]) (.assign 3 9 [94622,94622,130715,138979,155740,164906,125581,125581,125581,125581,125581] [-70284,-70284,-34191,-25927,-9166,0,-39325,-39325,-39325,-39325,-39325]))) (.assign 1 4 [154862,173727,193992,193992,164573,164573] [-18865,0,0,0,-9154,-9154])) (.assign 2 5 [131104,187129,190328,184838,184838,160545,120279] [-34405,0,0,-5490,-5490,-26584,-45230]))) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrlrrllr_ok : check table5 aBlrrrrllrrrrrlrlllrrrlrrllr uBlrrrrllrrrrrlrlllrrrlrrllr = true := by decide

def uBlrrrrllrrrrrlrlllrrrlrrll : Tree := .split 3 2970 uBlrrrrllrrrrrlrlllrrrlrrlll uBlrrrrllrrrrrlrlllrrrlrrllr

theorem uBlrrrrllrrrrrlrlllrrrlrrll_ok : check table5 aBlrrrrllrrrrrlrlllrrrlrrll uBlrrrrllrrrrrlrlllrrrlrrll = true := by
  rw [uBlrrrrllrrrrrlrlllrrrlrrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrrlrrlll_edge,aBlrrrrllrrrrrlrlllrrrlrrllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrrlrrlll_ok,uBlrrrrllrrrrrlrlllrrrlrrllr_ok⟩

def aBlrrrrllrrrrrlrlllrrrlrrlr : Box := ⟨fun i => (#[1419,1815,2211,2607,3102,3399,3597,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2211,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlrrlr_edge : goRight aBlrrrrllrrrrrlrlllrrrlrrl 6 3597 = aBlrrrrllrrrrrlrlllrrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrlrrlr : Tree := .assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrlrrlr_ok : check table5 aBlrrrrllrrrrrlrlllrrrlrrlr uBlrrrrllrrrrrlrlllrrrlrrlr = true := by decide

def uBlrrrrllrrrrrlrlllrrrlrrl : Tree := .split 6 3597 uBlrrrrllrrrrrlrlllrrrlrrll uBlrrrrllrrrrrlrlllrrrlrrlr

theorem uBlrrrrllrrrrrlrlllrrrlrrl_ok : check table5 aBlrrrrllrrrrrlrlllrrrlrrl uBlrrrrllrrrrrlrlllrrrlrrl = true := by
  rw [uBlrrrrllrrrrrlrlllrrrlrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrrlrrll_edge,aBlrrrrllrrrrrlrlllrrrlrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrrlrrll_ok,uBlrrrrllrrrrrlrlllrrrlrrlr_ok⟩

def aBlrrrrllrrrrrlrlllrrrlrrr : Box := ⟨fun i => (#[1419,2211,2211,2607,3102,3399,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3333,3333,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrlrrr_edge : goRight aBlrrrrllrrrrrlrlllrrrlrr 1 2211 = aBlrrrrllrrrrrlrlllrrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrlrrr : Tree := .split 6 3597 (.assign 1 4 [175414,175414,193992,193992,164573,164573] [0,0,0,0,-10841,-10841]) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrlrrr_ok : check table5 aBlrrrrllrrrrrlrlllrrrlrrr uBlrrrrllrrrrrlrlllrrrlrrr = true := by decide

def uBlrrrrllrrrrrlrlllrrrlrr : Tree := .split 1 2211 uBlrrrrllrrrrrlrlllrrrlrrl uBlrrrrllrrrrrlrlllrrrlrrr

theorem uBlrrrrllrrrrrlrlllrrrlrr_ok : check table5 aBlrrrrllrrrrrlrlllrrrlrr uBlrrrrllrrrrrlrlllrrrlrr = true := by
  rw [uBlrrrrllrrrrrlrlllrrrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrrlrrl_edge,aBlrrrrllrrrrrlrlllrrrlrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrrlrrl_ok,uBlrrrrllrrrrrlrlllrrrlrrr_ok⟩

def uBlrrrrllrrrrrlrlllrrrlr : Tree := .split 8 3993 uBlrrrrllrrrrrlrlllrrrlrl uBlrrrrllrrrrrlrlllrrrlrr

theorem uBlrrrrllrrrrrlrlllrrrlr_ok : check table5 aBlrrrrllrrrrrlrlllrrrlr uBlrrrrllrrrrrlrlllrrrlr = true := by
  rw [uBlrrrrllrrrrrlrlllrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrrlrl_edge,aBlrrrrllrrrrrlrlllrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrrlrl_ok,uBlrrrrllrrrrrlrlllrrrlrr_ok⟩

def uBlrrrrllrrrrrlrlllrrrl : Tree := .split 2 2211 uBlrrrrllrrrrrlrlllrrrll uBlrrrrllrrrrrlrlllrrrlr

theorem uBlrrrrllrrrrrlrlllrrrl_ok : check table5 aBlrrrrllrrrrrlrlllrrrl uBlrrrrllrrrrrlrlllrrrl = true := by
  rw [uBlrrrrllrrrrrlrlllrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrrll_edge,aBlrrrrllrrrrrlrlllrrrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrrll_ok,uBlrrrrllrrrrrlrlllrrrlr_ok⟩

def aBlrrrrllrrrrrlrlllrrrr : Box := ⟨fun i => (#[1419,1815,1815,2607,3333,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3597,3597,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlllrrrr_edge : goRight aBlrrrrllrrrrrlrlllrrr 4 3333 = aBlrrrrllrrrrrlrlllrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlllrrrr : Tree := .assign 4 8 [84754,91390,91390,116415,116415,116415,116415,116415,116415,116415] [-31661,-25025,-25025,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlllrrrr_ok : check table5 aBlrrrrllrrrrrlrlllrrrr uBlrrrrllrrrrrlrlllrrrr = true := by decide

def uBlrrrrllrrrrrlrlllrrr : Tree := .split 4 3333 uBlrrrrllrrrrrlrlllrrrl uBlrrrrllrrrrrlrlllrrrr

theorem uBlrrrrllrrrrrlrlllrrr_ok : check table5 aBlrrrrllrrrrrlrlllrrr uBlrrrrllrrrrrlrlllrrr = true := by
  rw [uBlrrrrllrrrrrlrlllrrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrrl_edge,aBlrrrrllrrrrrlrlllrrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrrl_ok,uBlrrrrllrrrrrlrlllrrrr_ok⟩

def uBlrrrrllrrrrrlrlllrr : Tree := .split 0 1419 uBlrrrrllrrrrrlrlllrrl uBlrrrrllrrrrrlrlllrrr

theorem uBlrrrrllrrrrrlrlllrr_ok : check table5 aBlrrrrllrrrrrlrlllrr uBlrrrrllrrrrrlrlllrr = true := by
  rw [uBlrrrrllrrrrrlrlllrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrrl_edge,aBlrrrrllrrrrrlrlllrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrrl_ok,uBlrrrrllrrrrrlrlllrrr_ok⟩

def uBlrrrrllrrrrrlrlllr : Tree := .split 7 3795 uBlrrrrllrrrrrlrlllrl uBlrrrrllrrrrrlrlllrr

theorem uBlrrrrllrrrrrlrlllr_ok : check table5 aBlrrrrllrrrrrlrlllr uBlrrrrllrrrrrlrlllr = true := by
  rw [uBlrrrrllrrrrrlrlllr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlllrl_edge,aBlrrrrllrrrrrlrlllrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlllrl_ok,uBlrrrrllrrrrrlrlllrr_ok⟩

def uBlrrrrllrrrrrlrlll : Tree := .split 4 3102 uBlrrrrllrrrrrlrllll uBlrrrrllrrrrrlrlllr

theorem uBlrrrrllrrrrrlrlll_ok : check table5 aBlrrrrllrrrrrlrlll uBlrrrrllrrrrrlrlll = true := by
  rw [uBlrrrrllrrrrrlrlll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrllll_edge,aBlrrrrllrrrrrlrlllr_edge]
  exact ⟨uBlrrrrllrrrrrlrllll_ok,uBlrrrrllrrrrrlrlllr_ok⟩

def aBlrrrrllrrrrrlrllr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3597,3597,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllr_edge : goRight aBlrrrrllrrrrrlrll 5 3597 = aBlrrrrllrrrrrlrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrllrl : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3597,3597,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3201,3201,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllrl_edge : goLeft aBlrrrrllrrrrrlrllr 4 3201 = aBlrrrrllrrrrrlrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrllrl : Tree := .split 7 3894 (.split 0 1419 (.split 1 2211 (.split 2 2211 (.split 4 2904 (.assign 0 3 [175654,298775,298775,238095,238095] [-123121,0,0,-60680,-60680]) (.split 3 2904 (.split 8 3993 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.assign 0 2 [262561,298775,298775,201881] [0,0,0,-60680]))) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0])) (.split 8 3993 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 7 3729 (.assign 3 4 [184289,184289,178562,178562,178562,158438] [0,0,-5727,-5727,-5727,-25851]) (.assign 5 7 [106368,106368,113491,116415,127850,127850,127850,127850,127850] [-21482,-21482,-14359,-11435,0,0,0,0,0]))) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0])))) (.split 8 3993 (.assign 2 5 [118843,164649,164649,169755,169755,159557,139325] [-41670,-5106,-5106,0,0,-10198,-21188]) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0]))) (.assign 1 5 [172807,172807,202266,202266,164649,164649,147346] [-29459,-29459,0,0,-37617,-37617,-54920])) (.split 1 2211 (.split 2 2211 (.split 3 2904 (.assign 0 3 [242064,298775,298775,238095,160674] [-24014,0,0,-60680,-105404]) (.split 8 3993 (.split 3 3036 (.assign 0 3 [242064,298775,298775,219093,172742] [-36082,0,0,-79682,-105404]) (.assign 3 4 [173581,173581,171668,171668,169234,162304] [0,0,-1913,-1913,-4347,-11277])) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0]))) (.split 8 3993 (.assign 2 5 [118843,164649,164649,169755,169755,159557,139325] [-41670,-5106,-5106,0,0,-10198,-21188]) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0]))) (.assign 1 5 [172807,172807,202266,202266,164649,164649,147346] [-29459,-29459,0,0,-37617,-37617,-54920]))) (.assign 5 7 [106368,106368,120136,120136,127850,127850,127850,127850,127850] [-21482,-21482,-7714,-7714,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrllrl_ok : check table5 aBlrrrrllrrrrrlrllrl uBlrrrrllrrrrrlrllrl = true := by decide

def aBlrrrrllrrrrrlrllrr : Box := ⟨fun i => (#[1000,1815,1815,2607,3201,3597,3597,3597,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrllrr_edge : goRight aBlrrrrllrrrrrlrllr 4 3201 = aBlrrrrllrrrrrlrllrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrllrr : Tree := .assign 4 8 [67393,106368,106368,106368,116415,116415,116415,116415,116415,116415] [-49022,-10047,-10047,-10047,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrllrr_ok : check table5 aBlrrrrllrrrrrlrllrr uBlrrrrllrrrrrlrllrr = true := by decide

def uBlrrrrllrrrrrlrllr : Tree := .split 4 3201 uBlrrrrllrrrrrlrllrl uBlrrrrllrrrrrlrllrr

theorem uBlrrrrllrrrrrlrllr_ok : check table5 aBlrrrrllrrrrrlrllr uBlrrrrllrrrrrlrllr = true := by
  rw [uBlrrrrllrrrrrlrllr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrllrl_edge,aBlrrrrllrrrrrlrllrr_edge]
  exact ⟨uBlrrrrllrrrrrlrllrl_ok,uBlrrrrllrrrrrlrllrr_ok⟩

def uBlrrrrllrrrrrlrll : Tree := .split 5 3597 uBlrrrrllrrrrrlrlll uBlrrrrllrrrrrlrllr

theorem uBlrrrrllrrrrrlrll_ok : check table5 aBlrrrrllrrrrrlrll uBlrrrrllrrrrrlrll = true := by
  rw [uBlrrrrllrrrrrlrll,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlll_edge,aBlrrrrllrrrrrlrllr_edge]
  exact ⟨uBlrrrrllrrrrrlrlll_ok,uBlrrrrllrrrrrlrllr_ok⟩

def aBlrrrrllrrrrrlrlr : Box := ⟨fun i => (#[1815,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlr_edge : goRight aBlrrrrllrrrrrlrl 0 1815 = aBlrrrrllrrrrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlrl : Box := ⟨fun i => (#[1815,1815,1815,2607,2607,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3201,3201,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlrl_edge : goLeft aBlrrrrllrrrrrlrlr 4 3201 = aBlrrrrllrrrrrlrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlrl : Tree := .assign 0 3 [250618,250618,250618,193371,193371] [0,0,0,-57247,-57247]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlrl_ok : check table5 aBlrrrrllrrrrrlrlrl uBlrrrrllrrrrrlrlrl = true := by decide

def aBlrrrrllrrrrrlrlrr : Box := ⟨fun i => (#[1815,1815,1815,2607,3201,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlrr_edge : goRight aBlrrrrllrrrrrlrlr 4 3201 = aBlrrrrllrrrrrlrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrllrrrrrlrlrrl : Box := ⟨fun i => (#[1815,1815,1815,2607,3201,3399,3399,3399,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlrrl_edge : goLeft aBlrrrrllrrrrrlrlrr 7 3795 = aBlrrrrllrrrrrlrlrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlrrl : Tree := .split 7 3597 (.assign 0 6 [117523,117523,117523,186954,183151,183151,183151,183151] [-69431,-69431,-69431,0,-3803,-3803,-3803,-3803]) (.split 3 3003 (.split 1 2211 (.split 2 2211 (.assign 0 2 [298775,298775,298775,223956] [0,0,0,-74819]) (.split 2 2409 (.assign 0 2 [283794,283794,283794,223956] [0,0,0,-59838]) (.assign 2 5 [135851,164649,169755,169755,169755,169755,102360] [-16486,-5106,0,0,0,0,-49977]))) (.assign 1 5 [135190,135190,164649,169755,169755,169755,169755] [-34565,-34565,-5106,0,0,0,0])) (.split 5 3597 (.split 2 2211 (.split 3 3201 (.split 8 3993 (.assign 3 4 [173553,177451,177451,173603,173603,161466] [0,0,0,-3848,-3848,-12087]) (.split 4 3399 (.assign 0 3 [298775,298775,298775,193371,158102] [0,0,0,-105404,-140673]) (.assign 4 8 [91390,91390,91390,106368,123162,123162,123162,123162,123162,123162] [-31772,-31772,-31772,-16794,0,0,0,0,0,0]))) (.assign 3 9 [118063,118063,142060,142060,157038,167085,116415,116415,116415,116415,116415] [-49022,-49022,-25025,-25025,-10047,0,-50670,-50670,-50670,-50670,-50670])) (.split 0 2211 (.split 1 2211 (.split 8 3993 (.assign 2 5 [119075,182886,181117,181117,175372,175372,137837] [-40182,0,-1769,-1769,-7514,-7514,-21420]) (.split 6 3597 (.split 3 3201 (.assign 0 5 [160958,160958,211811,233796,186558,186558,186558] [-72838,-72838,-21985,0,-47238,-47238,-47238]) (.assign 3 9 [118063,118063,142060,142060,157038,173832,123162,123162,123162,123162,123162] [-55769,-55769,-31772,-31772,-16794,0,-50670,-50670,-50670,-50670,-50670])) (.split 7 3696 (.assign 0 6 [102124,102124,168937,188076,183712,183712,153752,153752] [-69992,-69992,-19139,0,-4364,-4364,-18364,-18364]) (.assign 4 8 [67393,91390,106368,111879,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-11283,0,0,0,0,0,0])))) (.assign 0 6 [67981,168937,168937,188076,183712,183712,154329,154329] [-120095,-19139,-19139,0,-4364,-4364,-33747,-33747])) (.assign 0 6 [168937,168937,168937,188076,183712,183712,154329,154329] [-19139,-19139,-19139,0,-4364,-4364,-33747,-33747]))) (.assign 4 8 [67393,106368,106368,106368,116415,116415,116415,116415,116415,116415] [-49022,-10047,-10047,-10047,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlrrl_ok : check table5 aBlrrrrllrrrrrlrlrrl uBlrrrrllrrrrrlrlrrl = true := by decide

def aBlrrrrllrrrrrlrlrrr : Box := ⟨fun i => (#[1815,1815,1815,2607,3201,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrlrrr_edge : goRight aBlrrrrllrrrrrlrlrr 7 3795 = aBlrrrrllrrrrrlrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrlrrr : Tree := .split 0 2211 (.split 3 3003 (.split 4 3498 (.split 2 2211 (.assign 0 3 [298775,298775,298775,223956,137567] [0,0,0,-74819,-161208]) (.split 4 3333 (.assign 0 3 [250618,250618,254516,227854,174455] [-3898,-3898,0,-26662,-80061]) (.assign 4 8 [84754,91390,91390,116415,116415,116415,116415,116415,116415,116415] [-31661,-25025,-25025,0,0,0,0,0,0,0]))) (.assign 4 8 [99654,99654,99654,116415,116415,116415,116415,116415,116415,116415] [-16761,-16761,-16761,0,0,0,0,0,0,0])) (.split 4 3498 (.split 2 2211 (.split 3 3201 (.split 8 3993 (.split 5 3597 (.assign 3 4 [170507,174405,174405,173603,165364,165364] [-3898,0,0,-802,-9041,-9041]) (.assign 4 8 [67393,106368,106368,116415,116415,116415,116415,116415,116415,116415] [-49022,-10047,-10047,0,0,0,0,0,0,0])) (.split 4 3333 (.assign 0 3 [298775,298775,298775,193371,170557] [0,0,0,-105404,-128218]) (.assign 4 8 [84754,91390,91390,116415,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,-6747,0,0,0,0,0,0]))) (.assign 3 9 [103430,103430,127427,127427,152452,152452,116415,116415,116415,116415,116415] [-49022,-49022,-25025,-25025,0,0,-36037,-36037,-36037,-36037,-36037])) (.split 6 3597 (.assign 0 5 [138754,138754,189607,199174,187080,163233,163233] [-49513,-49513,-9567,0,-12094,-25034,-25034]) (.split 1 2211 (.split 8 3993 (.assign 2 5 [112506,176317,180215,174985,174985,161466,161466] [-63811,0,0,-5230,-5230,-14851,-14851]) (.assign 4 8 [67393,91390,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-6747,0,0,0,0,0,0])) (.split 7 3993 (.assign 1 5 [147285,147285,187467,187080,175372,175372,137837] [-40182,-40182,0,-387,-12095,-12095,-49630]) (.assign 4 8 [67393,91390,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,0,0,0,0,0,0,0]))))) (.assign 4 8 [99654,99654,99654,116415,116415,116415,116415,116415,116415,116415] [-16761,-16761,-16761,0,0,0,0,0,0,0]))) (.assign 0 5 [189607,189607,189607,219066,164649,164649,164649] [-29459,-29459,-29459,0,-54417,-54417,-54417])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrlrrr_ok : check table5 aBlrrrrllrrrrrlrlrrr uBlrrrrllrrrrrlrlrrr = true := by decide

def uBlrrrrllrrrrrlrlrr : Tree := .split 7 3795 uBlrrrrllrrrrrlrlrrl uBlrrrrllrrrrrlrlrrr

theorem uBlrrrrllrrrrrlrlrr_ok : check table5 aBlrrrrllrrrrrlrlrr uBlrrrrllrrrrrlrlrr = true := by
  rw [uBlrrrrllrrrrrlrlrr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlrrl_edge,aBlrrrrllrrrrrlrlrrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlrrl_ok,uBlrrrrllrrrrrlrlrrr_ok⟩

def uBlrrrrllrrrrrlrlr : Tree := .split 4 3201 uBlrrrrllrrrrrlrlrl uBlrrrrllrrrrrlrlrr

theorem uBlrrrrllrrrrrlrlr_ok : check table5 aBlrrrrllrrrrrlrlr uBlrrrrllrrrrrlrlr = true := by
  rw [uBlrrrrllrrrrrlrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrlrl_edge,aBlrrrrllrrrrrlrlrr_edge]
  exact ⟨uBlrrrrllrrrrrlrlrl_ok,uBlrrrrllrrrrrlrlrr_ok⟩

def uBlrrrrllrrrrrlrl : Tree := .split 0 1815 uBlrrrrllrrrrrlrll uBlrrrrllrrrrrlrlr

theorem uBlrrrrllrrrrrlrl_ok : check table5 aBlrrrrllrrrrrlrl uBlrrrrllrrrrrlrl = true := by
  rw [uBlrrrrllrrrrrlrl,check,Bool.and_eq_true,aBlrrrrllrrrrrlrll_edge,aBlrrrrllrrrrrlrlr_edge]
  exact ⟨uBlrrrrllrrrrrlrll_ok,uBlrrrrllrrrrrlrlr_ok⟩

def aBlrrrrllrrrrrlrr : Box := ⟨fun i => (#[1000,1815,1815,2607,2607,3399,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,3795,3795,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrlrr_edge : goRight aBlrrrrllrrrrrlr 6 3795 = aBlrrrrllrrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrlrr : Tree := .assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrlrr_ok : check table5 aBlrrrrllrrrrrlrr uBlrrrrllrrrrrlrr = true := by decide

def uBlrrrrllrrrrrlr : Tree := .split 6 3795 uBlrrrrllrrrrrlrl uBlrrrrllrrrrrlrr

theorem uBlrrrrllrrrrrlr_ok : check table5 aBlrrrrllrrrrrlr uBlrrrrllrrrrrlr = true := by
  rw [uBlrrrrllrrrrrlr,check,Bool.and_eq_true,aBlrrrrllrrrrrlrl_edge,aBlrrrrllrrrrrlrr_edge]
  exact ⟨uBlrrrrllrrrrrlrl_ok,uBlrrrrllrrrrrlrr_ok⟩

def uBlrrrrllrrrrrl : Tree := .split 1 1815 uBlrrrrllrrrrrll uBlrrrrllrrrrrlr

theorem uBlrrrrllrrrrrl_ok : check table5 aBlrrrrllrrrrrl uBlrrrrllrrrrrl = true := by
  rw [uBlrrrrllrrrrrl,check,Bool.and_eq_true,aBlrrrrllrrrrrll_edge,aBlrrrrllrrrrrlr_edge]
  exact ⟨uBlrrrrllrrrrrll_ok,uBlrrrrllrrrrrlr_ok⟩

def aBlrrrrllrrrrrr : Box := ⟨fun i => (#[1000,1000,1815,2607,2607,3795,3795,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,3399,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrllrrrrrr_edge : goRight aBlrrrrllrrrrr 5 3795 = aBlrrrrllrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrllrrrrrr : Tree := .assign 5 7 [116415,116415,116415,116415,127850,127850,127850,127850,127850] [-11435,-11435,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrllrrrrrr_ok : check table5 aBlrrrrllrrrrrr uBlrrrrllrrrrrr = true := by decide

def uBlrrrrllrrrrr : Tree := .split 5 3795 uBlrrrrllrrrrrl uBlrrrrllrrrrrr

theorem uBlrrrrllrrrrr_ok : check table5 aBlrrrrllrrrrr uBlrrrrllrrrrr = true := by
  rw [uBlrrrrllrrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrrl_edge,aBlrrrrllrrrrrr_edge]
  exact ⟨uBlrrrrllrrrrrl_ok,uBlrrrrllrrrrrr_ok⟩

def uBlrrrrllrrrr : Tree := .split 5 3399 uBlrrrrllrrrrl uBlrrrrllrrrrr

theorem uBlrrrrllrrrr_ok : check table5 aBlrrrrllrrrr uBlrrrrllrrrr = true := by
  rw [uBlrrrrllrrrr,check,Bool.and_eq_true,aBlrrrrllrrrrl_edge,aBlrrrrllrrrrr_edge]
  exact ⟨uBlrrrrllrrrrl_ok,uBlrrrrllrrrrr_ok⟩

def uBlrrrrllrrr : Tree := .split 8 3795 uBlrrrrllrrrl uBlrrrrllrrrr

theorem uBlrrrrllrrr_ok : check table5 aBlrrrrllrrr uBlrrrrllrrr = true := by
  rw [uBlrrrrllrrr,check,Bool.and_eq_true,aBlrrrrllrrrl_edge,aBlrrrrllrrrr_edge]
  exact ⟨uBlrrrrllrrrl_ok,uBlrrrrllrrrr_ok⟩

def uBlrrrrllrr : Tree := .split 6 3399 uBlrrrrllrrl uBlrrrrllrrr

theorem uBlrrrrllrr_ok : check table5 aBlrrrrllrr uBlrrrrllrr = true := by
  rw [uBlrrrrllrr,check,Bool.and_eq_true,aBlrrrrllrrl_edge,aBlrrrrllrrr_edge]
  exact ⟨uBlrrrrllrrl_ok,uBlrrrrllrrr_ok⟩

def uBlrrrrllr : Tree := .split 2 1815 uBlrrrrllrl uBlrrrrllrr

theorem uBlrrrrllr_ok : check table5 aBlrrrrllr uBlrrrrllr = true := by
  rw [uBlrrrrllr,check,Bool.and_eq_true,aBlrrrrllrl_edge,aBlrrrrllrr_edge]
  exact ⟨uBlrrrrllrl_ok,uBlrrrrllrr_ok⟩

def uBlrrrrll : Tree := .split 7 3399 uBlrrrrlll uBlrrrrllr

theorem uBlrrrrll_ok : check table5 aBlrrrrll uBlrrrrll = true := by
  rw [uBlrrrrll,check,Bool.and_eq_true,aBlrrrrlll_edge,aBlrrrrllr_edge]
  exact ⟨uBlrrrrlll_ok,uBlrrrrllr_ok⟩

def aBlrrrrlr : Box := ⟨fun i => (#[1000,1000,1000,3399,3399,3399,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,2607,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrlr_edge : goRight aBlrrrrl 3 3399 = aBlrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrlr : Tree := .assign 3 9 [152452,152452,152452,152452,152452,152452,91390,91390,91390,91390,91390] [0,0,0,0,0,0,-61062,-61062,-61062,-61062,-61062]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrlr_ok : check table5 aBlrrrrlr uBlrrrrlr = true := by decide

def uBlrrrrl : Tree := .split 3 3399 uBlrrrrll uBlrrrrlr

theorem uBlrrrrl_ok : check table5 aBlrrrrl uBlrrrrl = true := by
  rw [uBlrrrrl,check,Bool.and_eq_true,aBlrrrrll_edge,aBlrrrrlr_edge]
  exact ⟨uBlrrrrll_ok,uBlrrrrlr_ok⟩

def aBlrrrrr : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrr_edge : goRight aBlrrrr 2 2607 = aBlrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrl : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,2607,2607,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,3399,3399,3399,3399,3399,3399,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrl_edge : goLeft aBlrrrrr 6 3399 = aBlrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrl : Tree := .assign 2 5 [190108,190108,190108,190108,190108,114672,114672] [0,0,0,0,0,-75436,-75436]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrl_ok : check table5 aBlrrrrrl uBlrrrrrl = true := by decide

def aBlrrrrrr : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrr_edge : goRight aBlrrrrr 6 3399 = aBlrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrl : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrl_edge : goLeft aBlrrrrrr 1 2607 = aBlrrrrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrll : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,3795,3795,3795,3795,3795,3795,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrll_edge : goLeft aBlrrrrrrl 7 3795 = aBlrrrrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrll : Tree := .assign 2 5 [164649,164649,164649,164649,164649,164649,114672] [0,0,0,0,0,0,-49977]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrll_ok : check table5 aBlrrrrrrll uBlrrrrrrll = true := by decide

def aBlrrrrrrlr : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlr_edge : goRight aBlrrrrrrl 7 3795 = aBlrrrrrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrl : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrl_edge : goLeft aBlrrrrrrlr 5 3399 = aBlrrrrrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrll : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrll_edge : goLeft aBlrrrrrrlrl 0 1815 = aBlrrrrrrlrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlll : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlll_edge : goLeft aBlrrrrrrlrll 1 1815 = aBlrrrrrrlrlll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrllll : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3399,3399,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllll_edge : goLeft aBlrrrrrrlrlll 8 3993 = aBlrrrrrrlrllll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrllll : Tree := .assign 2 5 [190108,190108,190108,190108,143461,143461,143461] [0,0,0,0,-46647,-46647,-46647]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrllll_ok : check table5 aBlrrrrrrlrllll uBlrrrrrrlrllll = true := by decide

def aBlrrrrrrlrlllr : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllr_edge : goRight aBlrrrrrrlrlll 8 3993 = aBlrrrrrrlrlllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrl : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3399,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrl_edge : goLeft aBlrrrrrrlrlllr 6 3795 = aBlrrrrrrlrlllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrl : Tree := .split 5 3003 (.assign 2 5 [216121,216121,216121,216121,164649,114672,114672] [0,0,0,0,-51472,-101449,-101449]) (.split 1 1419 (.split 5 3201 (.assign 2 5 [202266,202266,202266,212989,175372,125395,125395] [-10723,-10723,-10723,0,-37617,-87594,-87594]) (.split 4 3003 (.split 4 2805 (.split 7 3993 (.assign 2 5 [199633,199633,199633,210961,175977,154789,126000] [-11328,-11328,-11328,0,-34984,-56172,-84961]) (.split 0 1221 (.radial) (.assign 0 3 [214026,214026,232063,232063,232063] [-18037,-18037,0,0,0]))) (.assign 2 5 [181045,181045,198518,202885,175977,126000,126000] [-11328,-11328,-4367,0,-26908,-66373,-66373])) (.assign 2 5 [161316,161316,190108,190713,175977,126000,126000] [-11328,-11328,-605,0,-14736,-46644,-46644]))) (.split 5 3201 (.assign 2 5 [202266,202266,202266,212989,175372,125395,125395] [-10723,-10723,-10723,0,-37617,-87594,-87594]) (.split 0 1419 (.split 4 3003 (.split 7 3993 (.assign 2 5 [198518,198518,198518,209846,175977,154789,126000] [-11328,-11328,-11328,0,-33869,-55057,-83846]) (.split 4 2805 (.assign 0 3 [168880,238683,235373,235373,235373] [-69803,0,-3310,-3310,-3310]) (.assign 2 5 [181045,181045,198518,202885,175977,126000,126000] [-11328,-11328,-4367,0,-26908,-66373,-66373]))) (.assign 2 5 [161316,161316,190108,190713,175977,126000,126000] [-11328,-11328,-605,0,-14736,-46644,-46644])) (.split 4 3003 (.split 7 3993 (.assign 2 5 [198518,198518,198518,209846,175977,154789,126000] [-11328,-11328,-11328,0,-33869,-55057,-83846]) (.split 2 2805 (.assign 0 3 [235373,235373,267022,222790,222790] [-31649,-31649,0,-44232,-44232]) (.assign 2 5 [198518,198518,198518,202885,175977,136512,136512] [-4367,-4367,-4367,0,-26908,-66373,-66373]))) (.assign 2 5 [161316,161316,190108,190713,175977,126000,126000] [-11328,-11328,-605,0,-14736,-46644,-46644])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrl_ok : check table5 aBlrrrrrrlrlllrl uBlrrrrrrlrlllrl = true := by decide

def aBlrrrrrrlrlllrr : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrr_edge : goRight aBlrrrrrrlrlllr 6 3795 = aBlrrrrrrlrlllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrl : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrl_edge : goLeft aBlrrrrrrlrlllrr 2 3003 = aBlrrrrrrlrlllrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrll : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrll_edge : goLeft aBlrrrrrrlrlllrrl 1 1419 = aBlrrrrrrlrlllrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlll : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1419,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlll_edge : goLeft aBlrrrrrrlrlllrrll 0 1221 = aBlrrrrrrlrlllrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlll : Tree := .radial

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlll_ok : check table5 aBlrrrrrrlrlllrrlll uBlrrrrrrlrlllrrlll = true := by decide

def aBlrrrrrrlrlllrrllr : Box := ⟨fun i => (#[1221,1221,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrllr_edge : goRight aBlrrrrrrlrlllrrll 0 1221 = aBlrrrrrrlrlllrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrllrl : Box := ⟨fun i => (#[1221,1221,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,3003,3003,3003,3003,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrllrl_edge : goLeft aBlrrrrrrlrlllrrllr 5 3003 = aBlrrrrrrlrlllrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrllrl : Tree := .assign 0 4 [152389,152389,216121,216121,216121,216121] [-63732,-63732,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrllrl_ok : check table5 aBlrrrrrrlrlllrrllrl uBlrrrrrrlrlllrrllrl = true := by decide

def aBlrrrrrrlrlllrrllrr : Box := ⟨fun i => (#[1221,1221,2607,2607,2607,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrllrr_edge : goRight aBlrrrrrrlrlllrrllr 5 3003 = aBlrrrrrrlrlllrrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrllrrl : Box := ⟨fun i => (#[1221,1221,2607,2607,2607,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,3003,3399,3399,3399,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrllrrl_edge : goLeft aBlrrrrrrlrlllrrllrr 7 3993 = aBlrrrrrrlrlllrrllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrllrrl : Tree := .assign 2 5 [190108,190108,190108,208113,161466,161466,132677] [-18005,-18005,-18005,0,-46647,-46647,-75436]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrllrrl_ok : check table5 aBlrrrrrrlrlllrrllrrl uBlrrrrrrlrlllrrllrrl = true := by decide

def aBlrrrrrrlrlllrrllrrr : Box := ⟨fun i => (#[1221,1221,2607,2607,2607,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrllrrr_edge : goRight aBlrrrrrrlrlllrrllrr 7 3993 = aBlrrrrrrlrlllrrllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrllrrrl : Box := ⟨fun i => (#[1221,1221,2607,2607,2607,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,3003,3003,3003,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrllrrrl_edge : goLeft aBlrrrrrrlrlllrrllrrr 4 3003 = aBlrrrrrrlrlllrrllrrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrllrrrl : Tree := .split 8 4092 (.assign 2 5 [198518,198518,198518,220840,153816,153816,153816] [-22322,-22322,-22322,0,-67024,-67024,-67024]) (.split 6 3993 (.split 2 2805 (.split 5 3201 (.split 0 1320 (.radial) (.assign 0 4 [181610,181610,229459,222790,222790,153569] [-47849,-47849,0,-6669,-6669,-75890])) (.split 3 2805 (.split 4 2805 (.assign 0 3 [214026,214026,232063,232063,232063] [-18037,-18037,0,0,0]) (.split 0 1320 (.radial) (.assign 0 3 [226354,226354,232063,232063,180650] [-5709,-5709,0,0,-51413]))) (.assign 2 5 [181045,198518,198518,209342,165364,142969,142969] [-28297,-10824,-10824,0,-43978,-66373,-66373]))) (.assign 2 5 [198518,198518,198518,205444,161466,139071,139071] [-6926,-6926,-6926,0,-43978,-66373,-66373])) (.split 2 2805 (.split 5 3201 (.split 0 1320 (.radial) (.assign 0 4 [181610,181610,229459,222790,222790,153569] [-47849,-47849,0,-6669,-6669,-75890])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])) (.assign 2 5 [198518,198518,198518,209837,143464,143464,143464] [-11319,-11319,-11319,0,-66373,-66373,-66373])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrllrrrl_ok : check table5 aBlrrrrrrlrlllrrllrrrl uBlrrrrrrlrlllrrllrrrl = true := by decide

def aBlrrrrrrlrlllrrllrrrr : Box := ⟨fun i => (#[1221,1221,2607,2607,3003,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1419,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrllrrrr_edge : goRight aBlrrrrrrlrlllrrllrrr 4 3003 = aBlrrrrrrlrlllrrllrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrllrrrr : Tree := .split 2 2805 (.split 3 3003 (.split 8 4092 (.assign 2 5 [167786,167786,190108,190108,153816,153816,153816] [-22322,-22322,0,0,-36292,-36292,-36292]) (.split 6 3993 (.split 7 4092 (.assign 2 5 [167786,167786,190108,190108,161466,149499,132677] [-18005,-18005,0,0,-28642,-36292,-53114]) (.split 5 3201 (.split 7 4158 (.assign 2 5 [176682,176682,202266,202266,161466,140842,132677] [-18005,-18005,0,0,-40800,-53845,-62010]) (.split 3 2805 (.split 6 3894 (.split 5 3102 (.assign 2 5 [180167,180167,208959,208959,168636,128857,128857] [-14185,-14185,0,0,-40323,-65495,-65495]) (.split 4 3102 (.assign 2 5 [176530,176530,205322,206904,170218,130439,130439] [-15767,-15767,-1582,0,-36686,-61858,-61858]) (.assign 2 5 [169420,169420,202266,202266,170218,130439,130439] [-15767,-15767,0,0,-32048,-54748,-54748]))) (.assign 6 6 [120136,126893,126893,127850,127850,127850,127850,127850] [-7714,-957,-957,0,0,0,0,0])) (.assign 2 5 [173474,190947,202266,202266,161466,139071,139071] [-24399,-6926,0,0,-40800,-58802,-58802]))) (.split 8 4158 (.assign 2 5 [164524,164524,190108,194006,165364,144740,144740] [-21903,-21903,-3898,0,-28642,-41687,-41687]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.split 4 3201 (.split 5 3201 (.split 7 4092 (.assign 2 5 [179944,179944,202266,202266,153816,153816,136994] [-22322,-22322,0,0,-48450,-48450,-65272]) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])) (.assign 4 8 [67393,67393,123162,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-2419,-2419,0,0,0,0,0,0])))) (.split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644]))) (.assign 2 5 [178789,178789,190108,190108,143464,143464,143464] [-11319,-11319,0,0,-46644,-46644,-46644])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrllrrrr_ok : check table5 aBlrrrrrrlrlllrrllrrrr uBlrrrrrrlrlllrrllrrrr = true := by decide

def uBlrrrrrrlrlllrrllrrr : Tree := .split 4 3003 uBlrrrrrrlrlllrrllrrrl uBlrrrrrrlrlllrrllrrrr

theorem uBlrrrrrrlrlllrrllrrr_ok : check table5 aBlrrrrrrlrlllrrllrrr uBlrrrrrrlrlllrrllrrr = true := by
  rw [uBlrrrrrrlrlllrrllrrr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrllrrrl_edge,aBlrrrrrrlrlllrrllrrrr_edge]
  exact ⟨uBlrrrrrrlrlllrrllrrrl_ok,uBlrrrrrrlrlllrrllrrrr_ok⟩

def uBlrrrrrrlrlllrrllrr : Tree := .split 7 3993 uBlrrrrrrlrlllrrllrrl uBlrrrrrrlrlllrrllrrr

theorem uBlrrrrrrlrlllrrllrr_ok : check table5 aBlrrrrrrlrlllrrllrr uBlrrrrrrlrlllrrllrr = true := by
  rw [uBlrrrrrrlrlllrrllrr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrllrrl_edge,aBlrrrrrrlrlllrrllrrr_edge]
  exact ⟨uBlrrrrrrlrlllrrllrrl_ok,uBlrrrrrrlrlllrrllrrr_ok⟩

def uBlrrrrrrlrlllrrllr : Tree := .split 5 3003 uBlrrrrrrlrlllrrllrl uBlrrrrrrlrlllrrllrr

theorem uBlrrrrrrlrlllrrllr_ok : check table5 aBlrrrrrrlrlllrrllr uBlrrrrrrlrlllrrllr = true := by
  rw [uBlrrrrrrlrlllrrllr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrllrl_edge,aBlrrrrrrlrlllrrllrr_edge]
  exact ⟨uBlrrrrrrlrlllrrllrl_ok,uBlrrrrrrlrlllrrllrr_ok⟩

def uBlrrrrrrlrlllrrll : Tree := .split 0 1221 uBlrrrrrrlrlllrrlll uBlrrrrrrlrlllrrllr

theorem uBlrrrrrrlrlllrrll_ok : check table5 aBlrrrrrrlrlllrrll uBlrrrrrrlrlllrrll = true := by
  rw [uBlrrrrrrlrlllrrll,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlll_edge,aBlrrrrrrlrlllrrllr_edge]
  exact ⟨uBlrrrrrrlrlllrrlll_ok,uBlrrrrrrlrlllrrllr_ok⟩

def aBlrrrrrrlrlllrrlr : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlr_edge : goRight aBlrrrrrrlrlllrrl 1 1419 = aBlrrrrrrlrlllrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrl : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3003,3003,3003,3003,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrl_edge : goLeft aBlrrrrrrlrlllrrlr 5 3003 = aBlrrrrrrlrlllrrlrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrl : Tree := .assign 1 3 [191141,216121,216121,216121,216121] [-24980,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrl_ok : check table5 aBlrrrrrrlrlllrrlrl uBlrrrrrrlrlllrrlrl = true := by decide

def aBlrrrrrrlrlllrrlrr : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrr_edge : goRight aBlrrrrrrlrlllrrlr 5 3003 = aBlrrrrrrlrlllrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrl : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrl_edge : goLeft aBlrrrrrrlrlllrrlrr 0 1419 = aBlrrrrrrlrlllrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrll : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3399,3399,3399,3993,3993,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrll_edge : goLeft aBlrrrrrrlrlllrrlrrl 7 3993 = aBlrrrrrrlrlllrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrll : Tree := .assign 2 5 [190108,190108,190108,208113,161466,161466,132677] [-18005,-18005,-18005,0,-46647,-46647,-75436]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrll_ok : check table5 aBlrrrrrrlrlllrrlrrll uBlrrrrrrlrlllrrlrrll = true := by decide

def aBlrrrrrrlrlllrrlrrlr : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlr_edge : goRight aBlrrrrrrlrlllrrlrrl 7 3993 = aBlrrrrrrlrlllrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrl : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3003,3003,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrl_edge : goLeft aBlrrrrrrlrlllrrlrrlr 4 3003 = aBlrrrrrrlrlllrrlrrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrll : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3003,3003,3399,4092,4092,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrll_edge : goLeft aBlrrrrrrlrlllrrlrrlrl 8 4092 = aBlrrrrrrlrlllrrlrrlrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrll : Tree := .assign 2 5 [198518,198518,198518,220840,153816,153816,153816] [-22322,-22322,-22322,0,-67024,-67024,-67024]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrll_ok : check table5 aBlrrrrrrlrlllrrlrrlrll uBlrrrrrrlrlllrrlrrlrll = true := by decide

def aBlrrrrrrlrlllrrlrrlrlr : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3003,3003,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrlr_edge : goRight aBlrrrrrrlrlllrrlrrlrl 8 4092 = aBlrrrrrrlrlllrrlrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrlrl : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrlrl_edge : goLeft aBlrrrrrrlrlllrrlrrlrlr 6 3993 = aBlrrrrrrlrlllrrlrrlrlrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrlrll : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrlrll_edge : goLeft aBlrrrrrrlrlllrrlrrlrlrl 2 2805 = aBlrrrrrrlrlllrrlrrlrlrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrlrlll : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1221,1815,2805,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrlrlll_edge : goLeft aBlrrrrrrlrlllrrlrrlrlrll 0 1221 = aBlrrrrrrlrlllrrlrrlrlrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrlrlll : Tree := .split 3 2805 (.split 5 3201 (.split 7 4092 (.assign 2 5 [208004,208004,208004,226009,161466,149499,132677] [-18005,-18005,-18005,0,-64543,-76510,-93332]) (.split 4 2805 (.assign 0 3 [168880,238683,235373,235373,235373] [-69803,0,-3310,-3310,-3310]) (.split 8 4158 (.assign 2 5 [192475,192475,208004,214930,161466,140842,140842] [-18005,-18005,-6926,0,-53464,-69638,-69638]) (.split 1 1617 (.split 6 3894 (.split 0 1122 (.radial) (.split 4 2904 (.assign 2 5 [192818,192818,210291,215574,168636,128857,128857] [-14185,-14185,-5283,0,-46938,-78146,-78146]) (.assign 2 5 [184267,184267,208004,210260,168636,128857,128857] [-14185,-14185,-2256,0,-41624,-69595,-69595]))) (.assign 6 6 [120136,125581,126893,127850,127850,127850,127850,127850] [-7714,-2269,-957,0,0,0,0,0])) (.assign 1 3 [192865,232063,232063,222790,183562] [-10606,0,0,-9273,-19909]))))) (.split 4 2805 (.assign 0 3 [168880,238683,235373,235373,235373] [-69803,0,-3310,-3310,-3310]) (.split 1 1617 (.split 7 4092 (.assign 2 5 [184927,184927,198518,209342,165364,153397,136575] [-21903,-21903,-10824,0,-43978,-53433,-70255]) (.split 0 1122 (.radial) (.split 8 4158 (.assign 2 5 [182989,182989,198518,209342,165364,144740,144740] [-21903,-21903,-10824,0,-43978,-60152,-60152]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.split 7 4092 (.assign 2 5 [184927,184927,198518,209342,165364,153397,136575] [-21903,-21903,-10824,0,-43978,-53433,-70255]) (.split 0 1122 (.split 8 4158 (.assign 2 5 [182989,182989,198518,209342,165364,144740,144740] [-21903,-21903,-10824,0,-43978,-60152,-60152]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])) (.split 8 4158 (.assign 2 5 [182989,182989,198518,209342,165364,144740,144740] [-21903,-21903,-10824,0,-43978,-60152,-60152]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0]))))))) (.assign 2 5 [181045,198518,198518,205444,161466,139071,139071] [-24399,-6926,-6926,0,-43978,-66373,-66373])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrlrlll_ok : check table5 aBlrrrrrrlrlllrrlrrlrlrlll uBlrrrrrrlrlllrrlrrlrlrlll = true := by decide

def aBlrrrrrrlrlllrrlrrlrlrllr : Box := ⟨fun i => (#[1221,1419,2607,2607,2607,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrlrllr_edge : goRight aBlrrrrrrlrlllrrlrrlrlrll 0 1221 = aBlrrrrrrlrlllrrlrrlrlrllr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrlrllr : Tree := .split 3 2805 (.assign 0 3 [199931,238683,235373,235373,173736] [-21347,0,-3310,-3310,-47542]) (.assign 2 5 [181045,198518,198518,205444,161466,139071,139071] [-24399,-6926,-6926,0,-43978,-66373,-66373])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrlrllr_ok : check table5 aBlrrrrrrlrlllrrlrrlrlrllr uBlrrrrrrlrlllrrlrrlrlrllr = true := by decide

def uBlrrrrrrlrlllrrlrrlrlrll : Tree := .split 0 1221 uBlrrrrrrlrlllrrlrrlrlrlll uBlrrrrrrlrlllrrlrrlrlrllr

theorem uBlrrrrrrlrlllrrlrrlrlrll_ok : check table5 aBlrrrrrrlrlllrrlrrlrlrll uBlrrrrrrlrlllrrlrrlrlrll = true := by
  rw [uBlrrrrrrlrlllrrlrrlrlrll,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrlrlll_edge,aBlrrrrrrlrlllrrlrrlrlrllr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrlrlll_ok,uBlrrrrrrlrlllrrlrrlrlrllr_ok⟩

def aBlrrrrrrlrlllrrlrrlrlrlr : Box := ⟨fun i => (#[1000,1419,2805,2805,2805,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3003,3003,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrlrlr_edge : goRight aBlrrrrrrlrlllrrlrrlrlrl 2 2805 = aBlrrrrrrlrlllrrlrrlrlrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrlrlr : Tree := .assign 2 5 [198518,198518,198518,205444,161466,139071,139071] [-6926,-6926,-6926,0,-43978,-66373,-66373]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrlrlr_ok : check table5 aBlrrrrrrlrlllrrlrrlrlrlr uBlrrrrrrlrlllrrlrrlrlrlr = true := by decide

def uBlrrrrrrlrlllrrlrrlrlrl : Tree := .split 2 2805 uBlrrrrrrlrlllrrlrrlrlrll uBlrrrrrrlrlllrrlrrlrlrlr

theorem uBlrrrrrrlrlllrrlrrlrlrl_ok : check table5 aBlrrrrrrlrlllrrlrrlrlrl uBlrrrrrrlrlllrrlrrlrlrl = true := by
  rw [uBlrrrrrrlrlllrrlrrlrlrl,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrlrll_edge,aBlrrrrrrlrlllrrlrrlrlrlr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrlrll_ok,uBlrrrrrrlrlllrrlrrlrlrlr_ok⟩

def aBlrrrrrrlrlllrrlrrlrlrr : Box := ⟨fun i => (#[1000,1419,2607,2607,2607,3003,3993,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3003,3003,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrlrr_edge : goRight aBlrrrrrrlrlllrrlrrlrlr 6 3993 = aBlrrrrrrlrlllrrlrrlrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrlrr : Tree := .split 2 2805 (.split 0 1221 (.split 4 2805 (.assign 0 3 [168880,238683,235373,235373,235373] [-69803,0,-3310,-3310,-3310]) (.split 5 3201 (.split 1 1617 (.split 3 2805 (.split 6 4092 (.split 7 4092 (.split 4 2904 (.assign 2 5 [196700,196700,210291,219022,153816,153816,136994] [-22322,-22322,-8731,0,-65206,-65206,-82028]) (.assign 2 5 [189550,189550,208004,211872,153816,153816,136994] [-22322,-22322,-3868,0,-58056,-58056,-74878])) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0])) (.split 6 4092 (.assign 2 5 [190531,208004,208004,216735,153816,140876,140876] [-26204,-8731,-8731,0,-62919,-75859,-75859]) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0]))) (.assign 1 3 [190261,229459,222790,222790,183562] [-10606,0,-6669,-6669,-17305])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))) (.split 3 2805 (.assign 0 3 [199931,238683,235373,235373,173736] [-21347,0,-3310,-3310,-47542]) (.split 5 3201 (.split 6 4092 (.assign 2 5 [190531,208004,208004,216735,153816,140876,140876] [-26204,-8731,-8731,0,-62919,-75859,-75859]) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])))) (.assign 2 5 [198518,198518,198518,209837,143464,143464,143464] [-11319,-11319,-11319,0,-66373,-66373,-66373])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrlrr_ok : check table5 aBlrrrrrrlrlllrrlrrlrlrr uBlrrrrrrlrlllrrlrrlrlrr = true := by decide

def uBlrrrrrrlrlllrrlrrlrlr : Tree := .split 6 3993 uBlrrrrrrlrlllrrlrrlrlrl uBlrrrrrrlrlllrrlrrlrlrr

theorem uBlrrrrrrlrlllrrlrrlrlr_ok : check table5 aBlrrrrrrlrlllrrlrrlrlr uBlrrrrrrlrlllrrlrrlrlr = true := by
  rw [uBlrrrrrrlrlllrrlrrlrlr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrlrl_edge,aBlrrrrrrlrlllrrlrrlrlrr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrlrl_ok,uBlrrrrrrlrlllrrlrrlrlrr_ok⟩

def uBlrrrrrrlrlllrrlrrlrl : Tree := .split 8 4092 uBlrrrrrrlrlllrrlrrlrll uBlrrrrrrlrlllrrlrrlrlr

theorem uBlrrrrrrlrlllrrlrrlrl_ok : check table5 aBlrrrrrrlrlllrrlrrlrl uBlrrrrrrlrlllrrlrrlrl = true := by
  rw [uBlrrrrrrlrlllrrlrrlrl,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrll_edge,aBlrrrrrrlrlllrrlrrlrlr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrll_ok,uBlrrrrrrlrlllrrlrrlrlr_ok⟩

def aBlrrrrrrlrlllrrlrrlrr : Box := ⟨fun i => (#[1000,1419,2607,2607,3003,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrr_edge : goRight aBlrrrrrrlrlllrrlrrlr 4 3003 = aBlrrrrrrlrlllrrlrrlrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrrl : Box := ⟨fun i => (#[1000,1419,2607,2607,3003,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrrl_edge : goLeft aBlrrrrrrlrlllrrlrrlrr 2 2805 = aBlrrrrrrlrlllrrlrrlrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrrll : Box := ⟨fun i => (#[1000,1419,2607,2607,3003,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3003,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrrll_edge : goLeft aBlrrrrrrlrlllrrlrrlrrl 3 3003 = aBlrrrrrrlrlllrrlrrlrrll :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrrlll : Box := ⟨fun i => (#[1000,1419,2607,2607,3003,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3003,3399,3399,4092,4092,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrrlll_edge : goLeft aBlrrrrrrlrlllrrlrrlrrll 8 4092 = aBlrrrrrrlrlllrrlrrlrrlll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrrlll : Tree := .assign 2 5 [167786,167786,190108,190108,153816,153816,153816] [-22322,-22322,0,0,-36292,-36292,-36292]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrrlll_ok : check table5 aBlrrrrrrlrlllrrlrrlrrlll uBlrrrrrrlrlllrrlrrlrrlll = true := by decide

def aBlrrrrrrlrlllrrlrrlrrllr : Box := ⟨fun i => (#[1000,1419,2607,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3003,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrrllr_edge : goRight aBlrrrrrrlrlllrrlrrlrrll 8 4092 = aBlrrrrrrlrlllrrlrrlrrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrlllrrlrrlrrllrl : Box := ⟨fun i => (#[1000,1419,2607,2607,3003,3003,3795,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3003,3399,3399,3993,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrrllrl_edge : goLeft aBlrrrrrrlrlllrrlrrlrrllr 6 3993 = aBlrrrrrrlrlllrrlrrlrrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrrllrl : Tree := .split 7 4092 (.assign 2 5 [167786,167786,190108,190108,161466,149499,132677] [-18005,-18005,0,0,-28642,-36292,-53114]) (.split 0 1221 (.split 8 4158 (.assign 2 5 [164524,164524,190108,190108,161466,140842,140842] [-18005,-18005,0,0,-28642,-41687,-41687]) (.split 5 3201 (.split 6 3894 (.split 3 2805 (.split 4 3102 (.assign 2 5 [176530,176530,205322,205322,168636,128857,128857] [-14185,-14185,0,0,-36686,-61858,-61858]) (.assign 2 5 [169420,169420,202266,202266,170218,130439,130439] [-15767,-15767,0,0,-32048,-54748,-54748])) (.assign 2 5 [173474,190947,202266,202266,168636,137428,137428] [-22756,-5283,0,0,-33630,-58802,-58802])) (.assign 6 6 [120136,125581,126893,127850,127850,127850,127850,127850] [-7714,-2269,-957,0,0,0,0,0])) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0]))) (.split 8 4158 (.assign 2 5 [164524,164524,190108,190108,161466,140842,140842] [-18005,-18005,0,0,-28642,-41687,-41687]) (.split 5 3201 (.split 6 3894 (.split 3 2805 (.split 4 3102 (.assign 2 5 [176530,176530,205322,205322,168636,128857,128857] [-14185,-14185,0,0,-36686,-61858,-61858]) (.assign 2 5 [169420,169420,202266,202266,170218,130439,130439] [-15767,-15767,0,0,-32048,-54748,-54748])) (.assign 2 5 [173474,190947,202266,202266,168636,137428,137428] [-22756,-5283,0,0,-33630,-58802,-58802])) (.assign 6 6 [120136,125581,126893,127850,127850,127850,127850,127850] [-7714,-2269,-957,0,0,0,0,0])) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrrllrl_ok : check table5 aBlrrrrrrlrlllrrlrrlrrllrl uBlrrrrrrlrlllrrlrrlrrllrl = true := by decide

def aBlrrrrrrlrlllrrlrrlrrllrr : Box := ⟨fun i => (#[1000,1419,2607,2607,3003,3003,3993,3993,4092,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3003,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrrllrr_edge : goRight aBlrrrrrrlrlllrrlrrlrrllr 6 3993 = aBlrrrrrrlrlllrrlrrlrrllrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrrllrr : Tree := .split 4 3201 (.split 0 1221 (.split 5 3201 (.split 3 2805 (.split 7 4092 (.assign 2 5 [179944,179944,202266,202266,153816,153816,136994] [-22322,-22322,0,0,-48450,-48450,-65272]) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.split 6 4092 (.assign 2 5 [173474,190947,202266,202266,153816,140876,140876] [-26204,-8731,0,0,-48450,-58802,-58802]) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])) (.split 5 3201 (.split 3 2805 (.split 7 4092 (.assign 2 5 [179944,179944,202266,202266,153816,153816,136994] [-22322,-22322,0,0,-48450,-48450,-65272]) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.split 6 4092 (.assign 2 5 [173474,190947,202266,202266,153816,140876,140876] [-26204,-8731,0,0,-48450,-58802,-58802]) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))) (.assign 4 8 [67393,67393,123162,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-2419,-2419,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrrllrr_ok : check table5 aBlrrrrrrlrlllrrlrrlrrllrr uBlrrrrrrlrlllrrlrrlrrllrr = true := by decide

def uBlrrrrrrlrlllrrlrrlrrllr : Tree := .split 6 3993 uBlrrrrrrlrlllrrlrrlrrllrl uBlrrrrrrlrlllrrlrrlrrllrr

theorem uBlrrrrrrlrlllrrlrrlrrllr_ok : check table5 aBlrrrrrrlrlllrrlrrlrrllr uBlrrrrrrlrlllrrlrrlrrllr = true := by
  rw [uBlrrrrrrlrlllrrlrrlrrllr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrrllrl_edge,aBlrrrrrrlrlllrrlrrlrrllrr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrrllrl_ok,uBlrrrrrrlrlllrrlrrlrrllrr_ok⟩

def uBlrrrrrrlrlllrrlrrlrrll : Tree := .split 8 4092 uBlrrrrrrlrlllrrlrrlrrlll uBlrrrrrrlrlllrrlrrlrrllr

theorem uBlrrrrrrlrlllrrlrrlrrll_ok : check table5 aBlrrrrrrlrlllrrlrrlrrll uBlrrrrrrlrlllrrlrrlrrll = true := by
  rw [uBlrrrrrrlrlllrrlrrlrrll,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrrlll_edge,aBlrrrrrrlrlllrrlrrlrrllr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrrlll_ok,uBlrrrrrrlrlllrrlrrlrrllr_ok⟩

def aBlrrrrrrlrlllrrlrrlrrlr : Box := ⟨fun i => (#[1000,1419,2607,3003,3003,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,2805,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrrlr_edge : goRight aBlrrrrrrlrlllrrlrrlrrl 3 3003 = aBlrrrrrrlrlllrrlrrlrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrrlr : Tree := .split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrrlr_ok : check table5 aBlrrrrrrlrlllrrlrrlrrlr uBlrrrrrrlrlllrrlrrlrrlr = true := by decide

def uBlrrrrrrlrlllrrlrrlrrl : Tree := .split 3 3003 uBlrrrrrrlrlllrrlrrlrrll uBlrrrrrrlrlllrrlrrlrrlr

theorem uBlrrrrrrlrlllrrlrrlrrl_ok : check table5 aBlrrrrrrlrlllrrlrrlrrl uBlrrrrrrlrlllrrlrrlrrl = true := by
  rw [uBlrrrrrrlrlllrrlrrlrrl,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrrll_edge,aBlrrrrrrlrlllrrlrrlrrlr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrrll_ok,uBlrrrrrrlrlllrrlrrlrrlr_ok⟩

def aBlrrrrrrlrlllrrlrrlrrr : Box := ⟨fun i => (#[1000,1419,2805,2805,3003,3003,3795,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,1815,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrlrrr_edge : goRight aBlrrrrrrlrlllrrlrrlrr 2 2805 = aBlrrrrrrlrlllrrlrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrlrrr : Tree := .assign 2 5 [178789,178789,190108,190108,143464,143464,143464] [-11319,-11319,0,0,-46644,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrlrrr_ok : check table5 aBlrrrrrrlrlllrrlrrlrrr uBlrrrrrrlrlllrrlrrlrrr = true := by decide

def uBlrrrrrrlrlllrrlrrlrr : Tree := .split 2 2805 uBlrrrrrrlrlllrrlrrlrrl uBlrrrrrrlrlllrrlrrlrrr

theorem uBlrrrrrrlrlllrrlrrlrr_ok : check table5 aBlrrrrrrlrlllrrlrrlrr uBlrrrrrrlrlllrrlrrlrr = true := by
  rw [uBlrrrrrrlrlllrrlrrlrr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrrl_edge,aBlrrrrrrlrlllrrlrrlrrr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrrl_ok,uBlrrrrrrlrlllrrlrrlrrr_ok⟩

def uBlrrrrrrlrlllrrlrrlr : Tree := .split 4 3003 uBlrrrrrrlrlllrrlrrlrl uBlrrrrrrlrlllrrlrrlrr

theorem uBlrrrrrrlrlllrrlrrlr_ok : check table5 aBlrrrrrrlrlllrrlrrlr uBlrrrrrrlrlllrrlrrlr = true := by
  rw [uBlrrrrrrlrlllrrlrrlr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrlrl_edge,aBlrrrrrrlrlllrrlrrlrr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrlrl_ok,uBlrrrrrrlrlllrrlrrlrr_ok⟩

def uBlrrrrrrlrlllrrlrrl : Tree := .split 7 3993 uBlrrrrrrlrlllrrlrrll uBlrrrrrrlrlllrrlrrlr

theorem uBlrrrrrrlrlllrrlrrl_ok : check table5 aBlrrrrrrlrlllrrlrrl uBlrrrrrrlrlllrrlrrl = true := by
  rw [uBlrrrrrrlrlllrrlrrl,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrll_edge,aBlrrrrrrlrlllrrlrrlr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrll_ok,uBlrrrrrrlrlllrrlrrlr_ok⟩

def aBlrrrrrrlrlllrrlrrr : Box := ⟨fun i => (#[1419,1419,2607,2607,2607,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrlrrr_edge : goRight aBlrrrrrrlrlllrrlrr 0 1419 = aBlrrrrrrlrlllrrlrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrlrrr : Tree := .split 7 3993 (.assign 2 5 [190108,190108,190108,208113,161466,161466,132677] [-18005,-18005,-18005,0,-46647,-46647,-75436]) (.split 4 3003 (.split 2 2805 (.assign 0 3 [235373,235373,267022,222790,222790] [-31649,-31649,0,-44232,-44232]) (.assign 2 5 [198518,198518,198518,209837,143464,143464,143464] [-11319,-11319,-11319,0,-66373,-66373,-66373])) (.split 2 2805 (.split 3 3003 (.split 8 4092 (.assign 2 5 [167786,167786,190108,190108,153816,153816,153816] [-22322,-22322,0,0,-36292,-36292,-36292]) (.split 6 3993 (.split 7 4092 (.assign 2 5 [167786,167786,190108,190108,161466,149499,132677] [-18005,-18005,0,0,-28642,-36292,-53114]) (.split 5 3201 (.split 3 2805 (.assign 0 4 [156569,156569,232063,232063,136660,136660] [0,0,0,0,-19909,-19909]) (.assign 2 5 [173474,190947,202266,202266,161466,139071,139071] [-24399,-6926,0,0,-40800,-58802,-58802])) (.split 8 4158 (.assign 2 5 [164524,164524,190108,194006,165364,144740,144740] [-21903,-21903,-3898,0,-28642,-41687,-41687]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.split 4 3201 (.split 5 3201 (.split 7 4092 (.assign 2 5 [179944,179944,202266,202266,153816,153816,136994] [-22322,-22322,0,0,-48450,-48450,-65272]) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])) (.assign 4 8 [67393,67393,123162,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-2419,-2419,0,0,0,0,0,0])))) (.split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644]))) (.assign 2 5 [178789,178789,190108,190108,143464,143464,143464] [-11319,-11319,0,0,-46644,-46644,-46644])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrlrrr_ok : check table5 aBlrrrrrrlrlllrrlrrr uBlrrrrrrlrlllrrlrrr = true := by decide

def uBlrrrrrrlrlllrrlrr : Tree := .split 0 1419 uBlrrrrrrlrlllrrlrrl uBlrrrrrrlrlllrrlrrr

theorem uBlrrrrrrlrlllrrlrr_ok : check table5 aBlrrrrrrlrlllrrlrr uBlrrrrrrlrlllrrlrr = true := by
  rw [uBlrrrrrrlrlllrrlrr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrrl_edge,aBlrrrrrrlrlllrrlrrr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrrl_ok,uBlrrrrrrlrlllrrlrrr_ok⟩

def uBlrrrrrrlrlllrrlr : Tree := .split 5 3003 uBlrrrrrrlrlllrrlrl uBlrrrrrrlrlllrrlrr

theorem uBlrrrrrrlrlllrrlr_ok : check table5 aBlrrrrrrlrlllrrlr uBlrrrrrrlrlllrrlr = true := by
  rw [uBlrrrrrrlrlllrrlr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrlrl_edge,aBlrrrrrrlrlllrrlrr_edge]
  exact ⟨uBlrrrrrrlrlllrrlrl_ok,uBlrrrrrrlrlllrrlrr_ok⟩

def uBlrrrrrrlrlllrrl : Tree := .split 1 1419 uBlrrrrrrlrlllrrll uBlrrrrrrlrlllrrlr

theorem uBlrrrrrrlrlllrrl_ok : check table5 aBlrrrrrrlrlllrrl uBlrrrrrrlrlllrrl = true := by
  rw [uBlrrrrrrlrlllrrl,check,Bool.and_eq_true,aBlrrrrrrlrlllrrll_edge,aBlrrrrrrlrlllrrlr_edge]
  exact ⟨uBlrrrrrrlrlllrrll_ok,uBlrrrrrrlrlllrrlr_ok⟩

def aBlrrrrrrlrlllrrr : Box := ⟨fun i => (#[1000,1000,3003,3003,3003,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,1815,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlllrrr_edge : goRight aBlrrrrrrlrlllrr 2 3003 = aBlrrrrrrlrlllrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlllrrr : Tree := .assign 2 5 [190108,190108,190108,190108,143464,143464,143464] [0,0,0,0,-46644,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlllrrr_ok : check table5 aBlrrrrrrlrlllrrr uBlrrrrrrlrlllrrr = true := by decide

def uBlrrrrrrlrlllrr : Tree := .split 2 3003 uBlrrrrrrlrlllrrl uBlrrrrrrlrlllrrr

theorem uBlrrrrrrlrlllrr_ok : check table5 aBlrrrrrrlrlllrr uBlrrrrrrlrlllrr = true := by
  rw [uBlrrrrrrlrlllrr,check,Bool.and_eq_true,aBlrrrrrrlrlllrrl_edge,aBlrrrrrrlrlllrrr_edge]
  exact ⟨uBlrrrrrrlrlllrrl_ok,uBlrrrrrrlrlllrrr_ok⟩

def uBlrrrrrrlrlllr : Tree := .split 6 3795 uBlrrrrrrlrlllrl uBlrrrrrrlrlllrr

theorem uBlrrrrrrlrlllr_ok : check table5 aBlrrrrrrlrlllr uBlrrrrrrlrlllr = true := by
  rw [uBlrrrrrrlrlllr,check,Bool.and_eq_true,aBlrrrrrrlrlllrl_edge,aBlrrrrrrlrlllrr_edge]
  exact ⟨uBlrrrrrrlrlllrl_ok,uBlrrrrrrlrlllrr_ok⟩

def uBlrrrrrrlrlll : Tree := .split 8 3993 uBlrrrrrrlrllll uBlrrrrrrlrlllr

theorem uBlrrrrrrlrlll_ok : check table5 aBlrrrrrrlrlll uBlrrrrrrlrlll = true := by
  rw [uBlrrrrrrlrlll,check,Bool.and_eq_true,aBlrrrrrrlrllll_edge,aBlrrrrrrlrlllr_edge]
  exact ⟨uBlrrrrrrlrllll_ok,uBlrrrrrrlrlllr_ok⟩

def aBlrrrrrrlrllr : Box := ⟨fun i => (#[1000,1815,2607,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllr_edge : goRight aBlrrrrrrlrll 1 1815 = aBlrrrrrrlrllr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrllrl : Box := ⟨fun i => (#[1000,1815,2607,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3399,3399,3399,3399,3993,3993,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllrl_edge : goLeft aBlrrrrrrlrllr 8 3993 = aBlrrrrrrlrllrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrllrl : Tree := .assign 2 5 [190108,190108,190108,190108,143461,143461,143461] [0,0,0,0,-46647,-46647,-46647]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrllrl_ok : check table5 aBlrrrrrrlrllrl uBlrrrrrrlrllrl = true := by decide

def aBlrrrrrrlrllrr : Box := ⟨fun i => (#[1000,1815,2607,2607,2607,2607,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllrr_edge : goRight aBlrrrrrrlrllr 8 3993 = aBlrrrrrrlrllrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrllrrl : Box := ⟨fun i => (#[1000,1815,2607,2607,2607,2607,3399,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3399,3399,3399,3399,3795,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllrrl_edge : goLeft aBlrrrrrrlrllrr 6 3795 = aBlrrrrrrlrllrrl :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrllrrl : Tree := .split 5 3003 (.assign 2 5 [216121,216121,216121,216121,164649,114672,114672] [0,0,0,0,-51472,-101449,-101449]) (.split 0 1419 (.split 5 3201 (.assign 2 5 [202266,202266,202266,212989,175372,125395,125395] [-10723,-10723,-10723,0,-37617,-87594,-87594]) (.split 4 3003 (.split 4 2805 (.assign 0 3 [173406,247735,239899,239899,239899] [-74329,0,-7836,-7836,-7836]) (.assign 2 5 [181045,181045,198518,202885,175977,126000,126000] [-11328,-11328,-4367,0,-26908,-66373,-66373])) (.assign 2 5 [161316,161316,190108,190713,175977,126000,126000] [-11328,-11328,-605,0,-14736,-46644,-46644]))) (.split 4 3003 (.assign 0 3 [198976,231791,223956,223956,223956] [-32815,0,-7835,-7835,-7835]) (.split 3 3003 (.split 4 3201 (.assign 2 5 [166300,166300,195092,195092,175372,125395,125395] [-10723,-10723,0,0,-19720,-51628,-51628]) (.assign 2 5 [154057,154057,190108,190108,175977,126000,126000] [-11328,-11328,0,0,-14131,-39385,-39385])) (.assign 2 5 [161316,190108,190108,190108,175372,143464,143464] [-28792,0,0,0,-14736,-46644,-46644]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrllrrl_ok : check table5 aBlrrrrrrlrllrrl uBlrrrrrrlrllrrl = true := by decide
#print axioms A023393M5.uBlrrrrrrlrllrrl_ok

def aBlrrrrrrlrllrrr : Box := ⟨fun i => (#[1000,1815,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllrrr_edge : goRight aBlrrrrrrlrllrr 6 3795 = aBlrrrrrrlrllrrr :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrllrrrl : Box := ⟨fun i => (#[1000,1815,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllrrrl_edge : goLeft aBlrrrrrrlrllrrr 2 3003 = aBlrrrrrrlrllrrrl :=
  box_congr _ _ (by decide) (by decide)

def aBlrrrrrrlrllrrrll : Box := ⟨fun i => (#[1000,1815,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1419,2607,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllrrrll_edge : goLeft aBlrrrrrrlrllrrrl 0 1419 = aBlrrrrrrlrllrrrll :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrllrrrll : Tree := .split 5 3003 (.assign 1 3 [231791,223956,223956,223956,223956] [0,-7835,-7835,-7835,-7835]) (.split 4 3003 (.split 7 3993 (.assign 2 5 [198518,198518,198518,216523,161466,161466,132677] [-18005,-18005,-18005,0,-55057,-55057,-83846]) (.split 1 2211 (.split 5 3201 (.assign 1 3 [201488,216121,216121,216121,193371] [0,0,0,0,-8117]) (.split 6 3993 (.split 5 3300 (.assign 1 3 [189186,216121,216121,216121,176496] [0,0,0,0,-12690]) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0]))) (.assign 1 3 [207210,216121,216121,216121,189607] [0,0,0,0,-17603]))) (.split 7 3993 (.assign 2 5 [172103,172103,190108,190108,161466,161466,132677] [-18005,-18005,0,0,-28642,-28642,-57431]) (.split 3 3003 (.split 5 3201 (.assign 1 3 [201488,216121,216121,208004,208004] [-14633,0,0,-8117,-8117]) (.split 1 2211 (.split 8 4092 (.assign 2 5 [167786,167786,190108,195424,159132,159132,159132] [-27638,-27638,-5316,0,-36292,-36292,-36292]) (.split 6 3993 (.split 7 4092 (.assign 2 5 [167786,167786,190108,194006,165364,153397,136575] [-21903,-21903,-3898,0,-28642,-36292,-53114]) (.split 0 1221 (.split 8 4158 (.assign 2 5 [164524,164524,190108,194006,165364,144740,144740] [-21903,-21903,-3898,0,-28642,-41687,-41687]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])) (.split 8 4158 (.assign 2 5 [164524,164524,190108,194006,165364,144740,144740] [-21903,-21903,-3898,0,-28642,-41687,-41687]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))) (.split 2 2805 (.assign 1 3 [213879,223905,222790,199633,199633] [-10026,0,-1115,-24272,-24272]) (.assign 2 5 [178789,178789,190108,197367,150723,150723,150723] [-18578,-18578,-7259,0,-46644,-46644,-46644])))) (.split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrllrrrll_ok : check table5 aBlrrrrrrlrllrrrll uBlrrrrrrlrllrrrll = true := by decide

def aBlrrrrrrlrllrrrlr : Box := ⟨fun i => (#[1419,1815,2607,2607,2607,2607,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3003,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllrrrlr_edge : goRight aBlrrrrrrlrllrrrl 0 1419 = aBlrrrrrrlrllrrrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrllrrrlr : Tree := .split 4 3003 (.assign 0 3 [198976,231791,223956,223956,223956] [-32815,0,-7835,-7835,-7835]) (.split 3 3003 (.split 7 3993 (.assign 2 5 [172103,172103,190108,190108,161466,161466,132677] [-18005,-18005,0,0,-28642,-28642,-57431]) (.split 1 2211 (.split 5 3201 (.assign 0 4 [144777,201488,216121,216121,193371,193371] [-56711,0,0,0,-8117,-8117]) (.split 6 3993 (.split 7 4092 (.assign 2 5 [167786,167786,190108,194006,165364,153397,136575] [-21903,-21903,-3898,0,-28642,-36292,-53114]) (.split 4 3201 (.split 3 2805 (.assign 0 3 [212252,268963,250513,250513,151800] [-15140,0,-18450,-18450,-75592]) (.assign 2 5 [166300,183773,195092,198990,165364,142969,142969] [-28297,-10824,-3898,0,-33626,-51628,-51628])) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0]))) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0]))) (.split 2 2805 (.assign 1 3 [213879,223905,222790,199633,199633] [-10026,0,-1115,-24272,-24272]) (.assign 2 5 [178789,178789,190108,190108,143464,143464,143464] [-11319,-11319,0,0,-46644,-46644,-46644])))) (.split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrllrrrlr_ok : check table5 aBlrrrrrrlrllrrrlr uBlrrrrrrlrllrrrlr = true := by decide

def uBlrrrrrrlrllrrrl : Tree := .split 0 1419 uBlrrrrrrlrllrrrll uBlrrrrrrlrllrrrlr

theorem uBlrrrrrrlrllrrrl_ok : check table5 aBlrrrrrrlrllrrrl uBlrrrrrrlrllrrrl = true := by
  rw [uBlrrrrrrlrllrrrl,check,Bool.and_eq_true,aBlrrrrrrlrllrrrll_edge,aBlrrrrrrlrllrrrlr_edge]
  exact ⟨uBlrrrrrrlrllrrrll_ok,uBlrrrrrrlrllrrrlr_ok⟩

def aBlrrrrrrlrllrrrr : Box := ⟨fun i => (#[1000,1815,3003,3003,3003,3003,3795,3795,3993,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[1815,2607,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrllrrrr_edge : goRight aBlrrrrrrlrllrrr 2 3003 = aBlrrrrrrlrllrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrllrrrr : Tree := .assign 2 5 [190108,190108,190108,190108,143464,143464,143464] [0,0,0,0,-46644,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrllrrrr_ok : check table5 aBlrrrrrrlrllrrrr uBlrrrrrrlrllrrrr = true := by decide

def uBlrrrrrrlrllrrr : Tree := .split 2 3003 uBlrrrrrrlrllrrrl uBlrrrrrrlrllrrrr

theorem uBlrrrrrrlrllrrr_ok : check table5 aBlrrrrrrlrllrrr uBlrrrrrrlrllrrr = true := by
  rw [uBlrrrrrrlrllrrr,check,Bool.and_eq_true,aBlrrrrrrlrllrrrl_edge,aBlrrrrrrlrllrrrr_edge]
  exact ⟨uBlrrrrrrlrllrrrl_ok,uBlrrrrrrlrllrrrr_ok⟩

def uBlrrrrrrlrllrr : Tree := .split 6 3795 uBlrrrrrrlrllrrl uBlrrrrrrlrllrrr

theorem uBlrrrrrrlrllrr_ok : check table5 aBlrrrrrrlrllrr uBlrrrrrrlrllrr = true := by
  rw [uBlrrrrrrlrllrr,check,Bool.and_eq_true,aBlrrrrrrlrllrrl_edge,aBlrrrrrrlrllrrr_edge]
  exact ⟨uBlrrrrrrlrllrrl_ok,uBlrrrrrrlrllrrr_ok⟩

def uBlrrrrrrlrllr : Tree := .split 8 3993 uBlrrrrrrlrllrl uBlrrrrrrlrllrr

theorem uBlrrrrrrlrllr_ok : check table5 aBlrrrrrrlrllr uBlrrrrrrlrllr = true := by
  rw [uBlrrrrrrlrllr,check,Bool.and_eq_true,aBlrrrrrrlrllrl_edge,aBlrrrrrrlrllrr_edge]
  exact ⟨uBlrrrrrrlrllrl_ok,uBlrrrrrrlrllrr_ok⟩

def uBlrrrrrrlrll : Tree := .split 1 1815 uBlrrrrrrlrlll uBlrrrrrrlrllr

theorem uBlrrrrrrlrll_ok : check table5 aBlrrrrrrlrll uBlrrrrrrlrll = true := by
  rw [uBlrrrrrrlrll,check,Bool.and_eq_true,aBlrrrrrrlrlll_edge,aBlrrrrrrlrllr_edge]
  exact ⟨uBlrrrrrrlrlll_ok,uBlrrrrrrlrllr_ok⟩

def aBlrrrrrrlrlr : Box := ⟨fun i => (#[1815,1815,2607,2607,2607,2607,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,3399,3399,3399,3399,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrlr_edge : goRight aBlrrrrrrlrl 0 1815 = aBlrrrrrrlrlr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrlr : Tree := .assign 0 4 [158102,158102,190108,190108,190108,190108] [-32006,-32006,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrlr_ok : check table5 aBlrrrrrrlrlr uBlrrrrrrlrlr = true := by decide

def uBlrrrrrrlrl : Tree := .split 0 1815 uBlrrrrrrlrll uBlrrrrrrlrlr

theorem uBlrrrrrrlrl_ok : check table5 aBlrrrrrrlrl uBlrrrrrrlrl = true := by
  rw [uBlrrrrrrlrl,check,Bool.and_eq_true,aBlrrrrrrlrll_edge,aBlrrrrrrlrlr_edge]
  exact ⟨uBlrrrrrrlrll_ok,uBlrrrrrrlrlr_ok⟩

def aBlrrrrrrlrr : Box := ⟨fun i => (#[1000,1000,2607,2607,2607,3399,3399,3795,3795,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,2607,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrlrr_edge : goRight aBlrrrrrrlr 5 3399 = aBlrrrrrrlrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrlrr : Tree := .split 2 3399 (.split 4 3399 (.split 5 3795 (.split 1 1815 (.split 8 3993 (.assign 2 5 [164649,164649,164649,185750,164562,164562,164562] [-21101,-21101,-21101,0,-21188,-21188,-21188]) (.split 6 3795 (.split 6 3597 (.assign 2 5 [186954,186954,186954,183151,183151,114672,114672] [0,0,0,-3803,-3803,-72282,-72282]) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])) (.assign 5 7 [91390,116415,116415,123162,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-4688,0,0,0,0,0]))) (.split 6 3795 (.split 0 1815 (.split 6 3597 (.assign 2 5 [186954,186954,186954,183151,183151,114672,114672] [0,0,0,-3803,-3803,-72282,-72282]) (.split 0 1419 (.split 7 3993 (.assign 2 5 [164649,164649,164649,169755,169755,148567,119778] [-5106,-5106,-5106,0,0,-21188,-49977]) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])) (.split 7 3993 (.assign 2 5 [164649,164649,164649,169755,169755,148567,119778] [-5106,-5106,-5106,0,0,-21188,-49977]) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])))) (.split 6 3597 (.assign 0 5 [120677,120677,190108,190108,190108,145726,145726] [-32006,-32006,0,0,0,-6957,-6957]) (.split 4 3003 (.assign 0 3 [231791,231791,223956,223956,223956] [0,0,-7835,-7835,-7835]) (.split 7 3993 (.assign 2 5 [162984,162984,180989,175372,175372,154184,125395] [-10723,-10723,0,-5617,-5617,-19523,-48312]) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0]))))) (.assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0]))) (.assign 5 7 [116415,116415,116415,116415,127850,127850,127850,127850,127850] [-11435,-11435,-11435,-11435,0,0,0,0,0])) (.assign 4 8 [91390,91390,91390,116415,116415,116415,116415,116415,116415,116415] [-25025,-25025,-25025,0,0,0,0,0,0,0])) (.assign 2 10 [127427,127427,127427,127427,127427,152452,152452,91390,91390,91390,91390,91390] [0,0,0,0,0,0,0,-36037,-36037,-36037,-36037,-36037])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrlrr_ok : check table5 aBlrrrrrrlrr uBlrrrrrrlrr = true := by decide

def uBlrrrrrrlr : Tree := .split 5 3399 uBlrrrrrrlrl uBlrrrrrrlrr

theorem uBlrrrrrrlr_ok : check table5 aBlrrrrrrlr uBlrrrrrrlr = true := by
  rw [uBlrrrrrrlr,check,Bool.and_eq_true,aBlrrrrrrlrl_edge,aBlrrrrrrlrr_edge]
  exact ⟨uBlrrrrrrlrl_ok,uBlrrrrrrlrr_ok⟩

def uBlrrrrrrl : Tree := .split 7 3795 uBlrrrrrrll uBlrrrrrrlr

theorem uBlrrrrrrl_ok : check table5 aBlrrrrrrl uBlrrrrrrl = true := by
  rw [uBlrrrrrrl,check,Bool.and_eq_true,aBlrrrrrrll_edge,aBlrrrrrrlr_edge]
  exact ⟨uBlrrrrrrll_ok,uBlrrrrrrlr_ok⟩

def aBlrrrrrrr : Box := ⟨fun i => (#[1000,2607,2607,2607,2607,2607,3399,3399,3399,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[2607,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBlrrrrrrr_edge : goRight aBlrrrrrr 1 2607 = aBlrrrrrrr :=
  box_congr _ _ (by decide) (by decide)

def uBlrrrrrrr : Tree := .split 6 3795 (.assign 1 6 [164649,164649,164649,164649,164649,164649,114672,114672] [0,0,0,0,0,0,-49977,-49977]) (.split 5 3399 (.assign 1 6 [190108,190108,190108,190108,190108,114672,114672,114672] [0,0,0,0,0,-75436,-75436,-75436]) (.assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBlrrrrrrr_ok : check table5 aBlrrrrrrr uBlrrrrrrr = true := by decide

def uBlrrrrrr : Tree := .split 1 2607 uBlrrrrrrl uBlrrrrrrr

theorem uBlrrrrrr_ok : check table5 aBlrrrrrr uBlrrrrrr = true := by
  rw [uBlrrrrrr,check,Bool.and_eq_true,aBlrrrrrrl_edge,aBlrrrrrrr_edge]
  exact ⟨uBlrrrrrrl_ok,uBlrrrrrrr_ok⟩

def uBlrrrrr : Tree := .split 6 3399 uBlrrrrrl uBlrrrrrr

theorem uBlrrrrr_ok : check table5 aBlrrrrr uBlrrrrr = true := by
  rw [uBlrrrrr,check,Bool.and_eq_true,aBlrrrrrl_edge,aBlrrrrrr_edge]
  exact ⟨uBlrrrrrl_ok,uBlrrrrrr_ok⟩

def uBlrrrr : Tree := .split 2 2607 uBlrrrrl uBlrrrrr

theorem uBlrrrr_ok : check table5 aBlrrrr uBlrrrr = true := by
  rw [uBlrrrr,check,Bool.and_eq_true,aBlrrrrl_edge,aBlrrrrr_edge]
  exact ⟨uBlrrrrl_ok,uBlrrrrr_ok⟩

def uBlrrr : Tree := .split 8 3399 uBlrrrl uBlrrrr

theorem uBlrrr_ok : check table5 aBlrrr uBlrrr = true := by
  rw [uBlrrr,check,Bool.and_eq_true,aBlrrrl_edge,aBlrrrr_edge]
  exact ⟨uBlrrrl_ok,uBlrrrr_ok⟩

def uBlrr : Tree := .split 3 2607 uBlrrl uBlrrr

theorem uBlrr_ok : check table5 aBlrr uBlrr = true := by
  rw [uBlrr,check,Bool.and_eq_true,aBlrrl_edge,aBlrrr_edge]
  exact ⟨uBlrrl_ok,uBlrrr_ok⟩

def uBlr : Tree := .split 4 2607 uBlrl uBlrr

theorem uBlr_ok : check table5 aBlr uBlr = true := by
  rw [uBlr,check,Bool.and_eq_true,aBlrl_edge,aBlrr_edge]
  exact ⟨uBlrl_ok,uBlrr_ok⟩

def uBl : Tree := .split 8 2607 uBll uBlr

theorem uBl_ok : check table5 aBl uBl = true := by
  rw [uBl,check,Bool.and_eq_true,aBll_edge,aBlr_edge]
  exact ⟨uBll_ok,uBlr_ok⟩

def aBr : Box := ⟨fun i => (#[2607,2607,2607,2607,2607,2607,2607,2607,2607,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0,fun i => (#[4216,4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013] : Array ℕ).getD i.val 0⟩
theorem aBr_edge : goRight aB 0 2607 = aBr :=
  box_congr _ _ (by decide) (by decide)

def uBr : Tree := .assign 0 7 [114672,114672,114672,114672,114672,114672,114672,114672,114672] [0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem uBr_ok : check table5 aBr uBr = true := by decide

def uB : Tree := .split 0 2607 uBl uBr

theorem uB_ok : check table5 aB uB = true := by
  rw [uB,check,Bool.and_eq_true,aBl_edge,aBr_edge]
  exact ⟨uBl_ok,uBr_ok⟩

def case5 : Tree := uB
theorem case5_verified : check table5 initialBox5 case5 = true := uB_ok

theorem no_sorted_case5 (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1≤r i) (hm : Monotone r) (hb : initialBox5.Holds r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) : False :=
  certificate_sound table5 case5 table5_verified r θ hr hm hθ hD initialBox5 hb case5_verified

#print axioms A023393M5.table5_verified
#print axioms A023393M5.case5_verified
#print axioms A023393M5.no_sorted_case5

end
end A023393M5


namespace A023393M5
noncomputable section
open A023393AngleTick6

theorem lower_than_nine : ∀ i : Fin 14,
    ¬ i ∈ ({9,10,11,12,13} : Finset (Fin 14)) → i.val < 9 := by decide

theorem high_if_last_five : ∀ i : Fin 14,
    i ∈ ({9,10,11,12,13} : Finset (Fin 14)) ↔ 9 ≤ i.val := by decide

theorem no_case_exactly_five
    (case5_verified : ∀ r θ : Fin 14 → ℝ,
      (∀ i, 1≤r i) → Monotone r → initialBox5.Holds r →
      (∀ i, 0≤θ i ∧ θ i≤Real.pi) →
      (∀ i j, i≠j →
        4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
        4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) → False)
    (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 5) : False := by
  classical
  let R : ℝ := 5013/1000
  let Q : ℝ := 4216/1000
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration r 14 (Fintype.card_fin _)
  let rr (i : Fin 14) := r (e i)
  let tt (i : Fin 14) := θ (e i)
  let S := Finset.univ.filter (fun i => rr i = R)
  let S₀ := Finset.univ.filter (fun i => r i = R)
  let E : Finset (Fin 14) := {9,10,11,12,13}
  have hE : E.card = 5 := by decide
  have hmap : S.map e.toEmbedding = S₀ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hix⟩ := Finset.mem_map.mp hx
      have hEq : rr i = R := (Finset.mem_filter.mp hi).2
      change e i = x at hix
      rw [← hix]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq⟩
    · intro hx
      have hEq : r x = R := (Finset.mem_filter.mp hx).2
      refine Finset.mem_map.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change r (e (e.symm x)) = R
      simpa only [Equiv.apply_symm_apply] using hEq
  have hS : S.card = 5 := by
    rw [← Finset.card_map (f:=e.toEmbedding),hmap]
    exact hc
  have hSub : S ⊆ E := by
    intro i hi
    by_contra hh
    have hiL : i.val < 9 := lower_than_nine i hh
    have hir : rr i = R := (Finset.mem_filter.mp hi).2
    have hu : insert i E ⊆ S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with hc | hE'
      · simpa only [hc] using hi
      · have hjL : 9 ≤ j.val := (high_if_last_five j).1 hE'
        have hjr : rr j = R := by
          refine le_antisymm (hr (e j)).2.1 ?_
          have hij : i ≤ j := le_of_lt (Fin.mk_lt_mk.mpr (hiL.trans_le hjL))
          exact hir.symm.trans_le (he hij)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjr⟩
    have h := Finset.card_le_card hu
    rw [Finset.card_insert_of_notMem hh,hE,hS] at h
    omega
  have hSE : S = E := Finset.eq_of_subset_of_card_le hSub (by rw [hE,hS])
  have hb : initialBox5.Holds rr := by
    intro i
    by_cases h : i.val < 9
    · have hN : ¬ i ∈ E := fun hl => (not_le_of_gt h) ((high_if_last_five i).1 hl)
      have hnr : rr i ≠ R := fun heq =>
        hN (hSE ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩ : i ∈ S))
      have hv := ((hr (e i)).2.2).resolve_right hnr
      simp only [initialBox5,if_pos h]
      exact ⟨by norm_num [rad]; exact (hr (e i)).1, hv.le⟩
    · have hiE : i ∈ E := (high_if_last_five i).2 (le_of_not_gt h)
      have hiS : i ∈ S := hSE.symm ▸ hiE
      have hEq : rr i = R := (Finset.mem_filter.mp hiS).2
      simp only [initialBox5,if_neg h,hEq]
      exact ⟨le_rfl,le_rfl⟩
  exact case5_verified rr tt (fun i => (hr (e i)).1) he hb (fun i => hθ (e i))
    (fun i j hn => hD _ _ (fun hi => hn (e.injective hi)))

#print axioms A023393M5.no_case_exactly_five

end
end A023393M5


namespace A023393M5
open A023393AngleTick6
theorem no_case_exactly_five_unconditional (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 5) : False :=
  no_case_exactly_five no_sorted_case5 r θ hr hθ hD hc
#print axioms A023393M5.no_case_exactly_five_unconditional
end A023393M5
