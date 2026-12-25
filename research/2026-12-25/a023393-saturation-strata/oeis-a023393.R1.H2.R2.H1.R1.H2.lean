import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1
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


end
end A023393Cos6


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

end
end A023393AngleTick6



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

def packedBox (l h : Array ℕ) : Box :=
  ⟨fun i => if i.val < 9 then l[i.val]?.getD 0 else 5013,
   fun i => if i.val < 9 then h[i.val]?.getD 0 else 5013⟩

def aB : Box := initialBox5

def jZ0 : Box := packedBox #[1000,1000,1000,1000,1000,1000,1000,1000,1000] #[2607,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ1 : goLeft aB 0 2607 = jZ0 :=
  box_congr _ _ (by decide) (by decide)

def jZ2 : Box := packedBox #[1000,1000,1000,1000,1000,1000,1000,1000,1000] #[2607,2607,2607,2607,2607,2607,2607,2607,2607]
theorem jZ3 : goLeft jZ0 8 2607 = jZ2 :=
  box_congr _ _ (by decide) (by decide)

def jZ1146 : Tree := .assign 0 7 [240390,240390,240390,240390,240390,240390,240390,240390,240390] [0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1147 : check table5 jZ2 jZ1146 = true := by decide

def jZ4 : Box := packedBox #[1000,1000,1000,1000,1000,1000,1000,1000,2607] #[2607,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ5 : goRight jZ0 8 2607 = jZ4 :=
  box_congr _ _ (by decide) (by decide)

def jZ6 : Box := packedBox #[1000,1000,1000,1000,1000,1000,1000,1000,2607] #[2607,2607,2607,2607,2607,4216,4216,4216,4216]
theorem jZ7 : goLeft jZ4 4 2607 = jZ6 :=
  box_congr _ _ (by decide) (by decide)

def jZ1150 : Tree := .assign 0 3 [240390,240390,240390,240390,240390] [0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1151 : check table5 jZ6 jZ1150 = true := by decide

def jZ8 : Box := packedBox #[1000,1000,1000,1000,2607,2607,2607,2607,2607] #[2607,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ9 : goRight jZ4 4 2607 = jZ8 :=
  box_congr _ _ (by decide) (by decide)

def jZ10 : Box := packedBox #[1000,1000,1000,1000,2607,2607,2607,2607,2607] #[2607,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ11 : goLeft jZ8 3 2607 = jZ10 :=
  box_congr _ _ (by decide) (by decide)

def jZ12 : Box := packedBox #[1000,1000,1000,1000,2607,2607,2607,2607,2607] #[1815,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ13 : goLeft jZ10 0 1815 = jZ12 :=
  box_congr _ _ (by decide) (by decide)

def jZ14 : Box := packedBox #[1000,1000,1000,1000,2607,2607,2607,2607,2607] #[1815,2607,2607,2607,3399,3399,3399,3399,3399]
theorem jZ15 : goLeft jZ12 8 3399 = jZ14 :=
  box_congr _ _ (by decide) (by decide)

def jZ1158 : Tree := .split 2 1815 (.assign 0 2 [371450,371450,371450,240390] [0,0,0,-131060]) (.assign 2 5 [158102,158102,190108,190108,190108,190108,190108] [-32006,-32006,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1159 : check table5 jZ14 jZ1158 = true := by decide

def jZ16 : Box := packedBox #[1000,1000,1000,1000,2607,2607,2607,2607,3399] #[1815,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ17 : goRight jZ12 8 3399 = jZ16 :=
  box_congr _ _ (by decide) (by decide)

def jZ18 : Box := packedBox #[1000,1000,1000,1000,2607,2607,2607,2607,3399] #[1815,1815,1815,2607,4216,4216,4216,4216,4216]
theorem jZ19 : goLeft jZ16 2 1815 = jZ18 :=
  box_congr _ _ (by decide) (by decide)

def jZ1162 : Tree := .assign 0 2 [371450,371450,371450,240390] [0,0,0,-131060]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1163 : check table5 jZ18 jZ1162 = true := by decide

def jZ20 : Box := packedBox #[1000,1000,1815,1815,2607,2607,2607,2607,3399] #[1815,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ21 : goRight jZ16 2 1815 = jZ20 :=
  box_congr _ _ (by decide) (by decide)

def jZ22 : Box := packedBox #[1000,1000,1815,1815,2607,2607,2607,2607,3399] #[1815,2607,2607,2607,3399,3399,3399,3399,4216]
theorem jZ23 : goLeft jZ20 7 3399 = jZ22 :=
  box_congr _ _ (by decide) (by decide)

def jZ1166 : Tree := .assign 2 4 [158102,158102,190108,190108,190108,190108] [-32006,-32006,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1167 : check table5 jZ22 jZ1166 = true := by decide

def jZ24 : Box := packedBox #[1000,1000,1815,1815,2607,2607,2607,3399,3399] #[1815,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ25 : goRight jZ20 7 3399 = jZ24 :=
  box_congr _ _ (by decide) (by decide)

def jZ26 : Box := packedBox #[1000,1000,1815,1815,2607,2607,2607,3399,3399] #[1419,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ27 : goLeft jZ24 0 1419 = jZ26 :=
  box_congr _ _ (by decide) (by decide)

def jZ28 : Box := packedBox #[1000,1000,1815,1815,2607,2607,2607,3399,3399] #[1419,2607,2607,2607,3399,3399,3399,4216,4216]
theorem jZ29 : goLeft jZ26 6 3399 = jZ28 :=
  box_congr _ _ (by decide) (by decide)

def jZ1172 : Tree := .split 2 2211 (.assign 0 2 [298775,298775,298775,240390] [0,0,0,-58385]) (.split 1 1815 (.split 1 1419 (.split 8 3795 (.assign 2 5 [160649,160649,190108,190108,190108,135691,135691] [-501,-501,0,0,0,-25459,-25459]) (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197]))) (.assign 0 2 [264488,298814,274716,274716] [-34326,0,-24098,-24098])) (.assign 1 4 [158102,189607,189607,189607,189607,189607] [-31505,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1173 : check table5 jZ28 jZ1172 = true := by decide

def jZ30 : Box := packedBox #[1000,1000,1815,1815,2607,2607,3399,3399,3399] #[1419,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ31 : goRight jZ26 6 3399 = jZ30 :=
  box_congr _ _ (by decide) (by decide)

def jZ32 : Box := packedBox #[1000,1000,1815,1815,2607,2607,3399,3399,3399] #[1419,2211,2211,2607,4216,4216,4216,4216,4216]
theorem jZ33 : goLeft jZ30 2 2211 = jZ32 :=
  box_congr _ _ (by decide) (by decide)

def jZ1176 : Tree := .assign 0 2 [298775,298775,298775,240390] [0,0,0,-58385]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1177 : check table5 jZ32 jZ1176 = true := by decide

def jZ34 : Box := packedBox #[1000,1000,2211,2211,2607,2607,3399,3399,3399] #[1419,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ35 : goRight jZ30 2 2211 = jZ34 :=
  box_congr _ _ (by decide) (by decide)

def jZ36 : Box := packedBox #[1000,1000,2211,2211,2607,2607,3399,3399,3399] #[1419,2607,2607,2607,3399,3399,4216,4216,4216]
theorem jZ37 : goLeft jZ34 5 3399 = jZ36 :=
  box_congr _ _ (by decide) (by decide)

def jZ1180 : Tree := .split 8 3795 (.assign 2 5 [160649,160649,190108,190108,164649,164649,164649] [-29459,-29459,0,0,-25459,-25459,-25459]) (.split 1 1815 (.split 1 1419 (.split 7 3795 (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197])) (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197]))) (.assign 0 2 [264488,298814,274716,274716] [-34326,0,-24098,-24098])) (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.assign 1 3 [250618,250618,250618,189607,189607] [0,0,0,-61011,-61011])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1181 : check table5 jZ36 jZ1180 = true := by decide

def jZ38 : Box := packedBox #[1000,1000,2211,2211,2607,3399,3399,3399,3399] #[1419,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ39 : goRight jZ34 5 3399 = jZ38 :=
  box_congr _ _ (by decide) (by decide)

def jZ40 : Box := packedBox #[1000,1000,2211,2211,2607,3399,3399,3399,3399] #[1419,2607,2607,2607,3795,3795,4216,4216,4216]
theorem jZ41 : goLeft jZ38 5 3795 = jZ40 :=
  box_congr _ _ (by decide) (by decide)

def jZ42 : Box := packedBox #[1000,1000,2211,2211,2607,3399,3399,3399,3399] #[1419,1815,2607,2607,3795,3795,4216,4216,4216]
theorem jZ43 : goLeft jZ40 1 1815 = jZ42 :=
  box_congr _ _ (by decide) (by decide)

def jZ1186 : Tree := .split 1 1419 (.split 4 3201 (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197])) (.split 0 1221 (.radial) (.assign 0 2 [279012,279012,264815,264815] [0,0,-14197,-14197]))) (.assign 0 2 [264488,298814,274716,274716] [-34326,0,-24098,-24098])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1187 : check table5 jZ42 jZ1186 = true := by decide

def jZ44 : Box := packedBox #[1000,1815,2211,2211,2607,3399,3399,3399,3399] #[1419,2607,2607,2607,3795,3795,4216,4216,4216]
theorem jZ45 : goRight jZ40 1 1815 = jZ44 :=
  box_congr _ _ (by decide) (by decide)

def jZ1188 : Tree := .split 6 3795 (.split 4 3201 (.split 8 3795 (.assign 2 5 [135190,135190,164649,169755,169755,169755,169755] [-34565,-34565,-5106,0,0,0,0]) (.split 7 3795 (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.assign 1 5 [211811,211811,211811,241270,164649,164649,164649] [-29459,-29459,-29459,0,-76621,-76621,-76621])) (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.split 4 2904 (.assign 1 4 [234042,234042,234042,234042,135190,135190] [0,0,0,0,-98852,-98852]) (.split 1 2409 (.assign 0 2 [249719,269276,259947,259947] [-19557,0,-9329,-9329]) (.assign 1 5 [214465,214465,214465,235033,173837,173837,106442] [-20568,-20568,-20568,0,-61196,-61196,-128591])))))) (.split 8 3795 (.assign 2 5 [135190,135190,169755,169755,169755,169755,169755] [-34565,-34565,0,0,0,0,0]) (.split 7 3795 (.split 2 2409 (.assign 0 2 [252953,272510,272510,240390] [0,0,0,-12563]) (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.assign 1 5 [135190,153269,153269,169755,169755,169755,169755] [-34565,-16486,-16486,0,0,0,0]))) (.split 1 2211 (.assign 0 2 [257507,284852,267735,267735] [-27345,0,-17117,-17117]) (.split 4 3498 (.split 1 2409 (.assign 0 2 [249719,269276,259947,259947] [-19557,0,-9329,-9329]) (.assign 1 6 [158499,158499,158499,180215,174985,174985,107590,107590] [-21716,-21716,-21716,0,-5230,-5230,-72625,-72625])) (.assign 4 8 [99654,99654,99654,116415,116415,116415,116415,116415,116415,116415] [-16761,-16761,-16761,0,0,0,0,0,0,0])))))) (.assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1189 : check table5 jZ44 jZ1188 = true := by decide

def jZ1184 : Tree := .split 1 1815 jZ1186 jZ1188

theorem jZ1185 : check table5 jZ40 jZ1184 = true := by
  rw [jZ1184,check,Bool.and_eq_true,jZ43,jZ45]
  exact ⟨jZ1187,jZ1189⟩

def jZ46 : Box := packedBox #[1000,1000,2211,2211,2607,3795,3795,3795,3795] #[1419,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ47 : goRight jZ38 5 3795 = jZ46 :=
  box_congr _ _ (by decide) (by decide)

def jZ1190 : Tree := .assign 5 7 [116415,116415,116415,116415,127850,127850,127850,127850,127850] [-11435,-11435,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1191 : check table5 jZ46 jZ1190 = true := by decide

def jZ1182 : Tree := .split 5 3795 jZ1184 jZ1190

theorem jZ1183 : check table5 jZ38 jZ1182 = true := by
  rw [jZ1182,check,Bool.and_eq_true,jZ41,jZ47]
  exact ⟨jZ1185,jZ1191⟩

def jZ1178 : Tree := .split 5 3399 jZ1180 jZ1182

theorem jZ1179 : check table5 jZ34 jZ1178 = true := by
  rw [jZ1178,check,Bool.and_eq_true,jZ37,jZ39]
  exact ⟨jZ1181,jZ1183⟩

def jZ1174 : Tree := .split 2 2211 jZ1176 jZ1178

theorem jZ1175 : check table5 jZ30 jZ1174 = true := by
  rw [jZ1174,check,Bool.and_eq_true,jZ33,jZ35]
  exact ⟨jZ1177,jZ1179⟩

def jZ1170 : Tree := .split 6 3399 jZ1172 jZ1174

theorem jZ1171 : check table5 jZ26 jZ1170 = true := by
  rw [jZ1170,check,Bool.and_eq_true,jZ29,jZ31]
  exact ⟨jZ1173,jZ1175⟩

def jZ48 : Box := packedBox #[1419,1419,1815,1815,2607,2607,2607,3399,3399] #[1815,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ49 : goRight jZ24 0 1419 = jZ48 :=
  box_congr _ _ (by decide) (by decide)

def jZ1192 : Tree := .assign 0 2 [298814,274716,274716,274716] [0,-24098,-24098,-24098]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1193 : check table5 jZ48 jZ1192 = true := by decide

def jZ1168 : Tree := .split 0 1419 jZ1170 jZ1192

theorem jZ1169 : check table5 jZ24 jZ1168 = true := by
  rw [jZ1168,check,Bool.and_eq_true,jZ27,jZ49]
  exact ⟨jZ1171,jZ1193⟩

def jZ1164 : Tree := .split 7 3399 jZ1166 jZ1168

theorem jZ1165 : check table5 jZ20 jZ1164 = true := by
  rw [jZ1164,check,Bool.and_eq_true,jZ23,jZ25]
  exact ⟨jZ1167,jZ1169⟩

def jZ1160 : Tree := .split 2 1815 jZ1162 jZ1164

theorem jZ1161 : check table5 jZ16 jZ1160 = true := by
  rw [jZ1160,check,Bool.and_eq_true,jZ19,jZ21]
  exact ⟨jZ1163,jZ1165⟩

def jZ1156 : Tree := .split 8 3399 jZ1158 jZ1160

theorem jZ1157 : check table5 jZ12 jZ1156 = true := by
  rw [jZ1156,check,Bool.and_eq_true,jZ15,jZ17]
  exact ⟨jZ1159,jZ1161⟩

def jZ50 : Box := packedBox #[1815,1815,1815,1815,2607,2607,2607,2607,2607] #[2607,2607,2607,2607,4216,4216,4216,4216,4216]
theorem jZ51 : goRight jZ10 0 1815 = jZ50 :=
  box_congr _ _ (by decide) (by decide)

def jZ1194 : Tree := .assign 0 2 [250618,250618,250618,250618] [0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1195 : check table5 jZ50 jZ1194 = true := by decide

def jZ1154 : Tree := .split 0 1815 jZ1156 jZ1194

theorem jZ1155 : check table5 jZ10 jZ1154 = true := by
  rw [jZ1154,check,Bool.and_eq_true,jZ13,jZ51]
  exact ⟨jZ1157,jZ1195⟩

def jZ52 : Box := packedBox #[1000,1000,1000,2607,2607,2607,2607,2607,2607] #[2607,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ53 : goRight jZ8 3 2607 = jZ52 :=
  box_congr _ _ (by decide) (by decide)

def jZ54 : Box := packedBox #[1000,1000,1000,2607,2607,2607,2607,2607,2607] #[2607,3399,3399,3399,3399,3399,3399,3399,3399]
theorem jZ55 : goLeft jZ52 8 3399 = jZ54 :=
  box_congr _ _ (by decide) (by decide)

def jZ1198 : Tree := .assign 3 4 [190108,190108,190108,190108,190108,190108] [0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1199 : check table5 jZ54 jZ1198 = true := by decide

def jZ56 : Box := packedBox #[1000,1000,1000,2607,2607,2607,2607,2607,3399] #[2607,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ57 : goRight jZ52 8 3399 = jZ56 :=
  box_congr _ _ (by decide) (by decide)

def jZ58 : Box := packedBox #[1000,1000,1000,2607,2607,2607,2607,2607,3399] #[2607,2607,2607,4216,4216,4216,4216,4216,4216]
theorem jZ59 : goLeft jZ56 2 2607 = jZ58 :=
  box_congr _ _ (by decide) (by decide)

def jZ60 : Box := packedBox #[1000,1000,1000,2607,2607,2607,2607,2607,3399] #[2607,2607,2607,3399,4216,4216,4216,4216,4216]
theorem jZ61 : goLeft jZ58 3 3399 = jZ60 :=
  box_congr _ _ (by decide) (by decide)

def jZ62 : Box := packedBox #[1000,1000,1000,2607,2607,2607,2607,2607,3399] #[2607,2607,2607,3399,3399,3399,3399,3399,4216]
theorem jZ63 : goLeft jZ60 7 3399 = jZ62 :=
  box_congr _ _ (by decide) (by decide)

def jZ1206 : Tree := .split 2 1815 (.assign 0 1 [371450,371450,371450] [0,0,0]) (.assign 2 4 [158102,190108,190108,190108,190108,190108] [-32006,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1207 : check table5 jZ62 jZ1206 = true := by decide

def jZ64 : Box := packedBox #[1000,1000,1000,2607,2607,2607,2607,3399,3399] #[2607,2607,2607,3399,4216,4216,4216,4216,4216]
theorem jZ65 : goRight jZ60 7 3399 = jZ64 :=
  box_congr _ _ (by decide) (by decide)

def jZ66 : Box := packedBox #[1000,1000,1000,2607,2607,2607,2607,3399,3399] #[1815,1815,1815,3399,4216,4216,4216,4216,4216]
theorem jZ67 : goLeft jZ64 2 1815 = jZ66 :=
  box_congr _ _ (by decide) (by decide)

def jZ1210 : Tree := .assign 0 1 [371450,371450,371450] [0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1211 : check table5 jZ66 jZ1210 = true := by decide

def jZ68 : Box := packedBox #[1000,1000,1815,2607,2607,2607,2607,3399,3399] #[2607,2607,2607,3399,4216,4216,4216,4216,4216]
theorem jZ69 : goRight jZ64 2 1815 = jZ68 :=
  box_congr _ _ (by decide) (by decide)

def jZ70 : Box := packedBox #[1000,1000,1815,2607,2607,2607,2607,3399,3399] #[2607,2607,2607,3399,3399,3399,3399,4216,4216]
theorem jZ71 : goLeft jZ68 6 3399 = jZ70 :=
  box_congr _ _ (by decide) (by decide)

def jZ72 : Box := packedBox #[1000,1000,1815,2607,2607,2607,2607,3399,3399] #[1815,2607,2607,3399,3399,3399,3399,4216,4216]
theorem jZ73 : goLeft jZ70 0 1815 = jZ72 :=
  box_congr _ _ (by decide) (by decide)

def jZ74 : Box := packedBox #[1000,1000,1815,2607,2607,2607,2607,3399,3399] #[1815,1815,2607,3399,3399,3399,3399,4216,4216]
theorem jZ75 : goLeft jZ72 1 1815 = jZ74 :=
  box_congr _ _ (by decide) (by decide)

def jZ76 : Box := packedBox #[1000,1000,1815,2607,2607,2607,2607,3399,3399] #[1815,1815,2211,3399,3399,3399,3399,4216,4216]
theorem jZ77 : goLeft jZ74 2 2211 = jZ76 :=
  box_congr _ _ (by decide) (by decide)

def jZ1220 : Tree := .assign 0 1 [371450,371450,325490] [0,0,-45960]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1221 : check table5 jZ76 jZ1220 = true := by decide

def jZ78 : Box := packedBox #[1000,1000,2211,2607,2607,2607,2607,3399,3399] #[1815,1815,2607,3399,3399,3399,3399,4216,4216]
theorem jZ79 : goRight jZ74 2 2211 = jZ78 :=
  box_congr _ _ (by decide) (by decide)

def jZ80 : Box := packedBox #[1000,1000,2211,2607,2607,2607,2607,3399,3399] #[1815,1815,2607,3399,3399,3399,3399,3795,3795]
theorem jZ81 : goLeft jZ78 8 3795 = jZ80 :=
  box_congr _ _ (by decide) (by decide)

def jZ1224 : Tree := .assign 2 5 [160649,190108,190108,190108,190108,164649,164649] [-29459,0,0,0,0,-25459,-25459]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1225 : check table5 jZ80 jZ1224 = true := by decide

def jZ82 : Box := packedBox #[1000,1000,2211,2607,2607,2607,2607,3399,3795] #[1815,1815,2607,3399,3399,3399,3399,4216,4216]
theorem jZ83 : goRight jZ78 8 3795 = jZ82 :=
  box_congr _ _ (by decide) (by decide)

def jZ84 : Box := packedBox #[1000,1000,2211,2607,2607,2607,2607,3399,3795] #[1815,1815,2607,3399,3399,3399,3399,3795,4216]
theorem jZ85 : goLeft jZ82 7 3795 = jZ84 :=
  box_congr _ _ (by decide) (by decide)

def jZ1228 : Tree := .assign 2 4 [160649,190108,190108,190108,190108,135691] [-501,0,0,0,0,-25459]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1229 : check table5 jZ84 jZ1228 = true := by decide

def jZ86 : Box := packedBox #[1000,1000,2211,2607,2607,2607,2607,3795,3795] #[1815,1815,2607,3399,3399,3399,3399,4216,4216]
theorem jZ87 : goRight jZ82 7 3795 = jZ86 :=
  box_congr _ _ (by decide) (by decide)

def jZ88 : Box := packedBox #[1000,1000,2211,2607,2607,2607,2607,3795,3795] #[1419,1419,2607,3399,3399,3399,3399,4216,4216]
theorem jZ89 : goLeft jZ86 1 1419 = jZ88 :=
  box_congr _ _ (by decide) (by decide)

def jZ1232 : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1233 : check table5 jZ88 jZ1232 = true := by decide

def jZ90 : Box := packedBox #[1000,1419,2211,2607,2607,2607,2607,3795,3795] #[1815,1815,2607,3399,3399,3399,3399,4216,4216]
theorem jZ91 : goRight jZ86 1 1419 = jZ90 :=
  box_congr _ _ (by decide) (by decide)

def jZ1234 : Tree := .split 5 3003 (.assign 1 3 [202874,239587,227854,227854,227854] [-36713,0,-11733,-11733,-11733]) (.split 0 1419 (.split 2 2409 (.assign 0 1 [418646,418218,302328] [0,-428,-116318]) (.split 4 3003 (.assign 2 3 [214012,216121,216121,198518,198518] [-2109,0,0,-17603,-17603]) (.split 3 3003 (.split 8 3993 (.assign 2 5 [154782,172103,190108,190108,190108,143461,143461] [-17321,0,0,0,0,-28642,-28642]) (.split 3 2805 (.split 7 3993 (.assign 2 5 [143305,172103,190108,190108,190108,143461,103195] [-17321,0,0,0,0,-28642,-57431]) (.split 1 1617 (.split 0 1221 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343]))) (.assign 1 4 [133592,205934,209158,199633,199633,199633] [-75566,-3224,0,-9525,-9525,-9525]))) (.assign 2 5 [132518,178789,190108,190108,190108,132145,132145] [-46271,0,0,0,0,-46644,-46644]))) (.assign 2 5 [132518,190108,190108,190108,190108,143464,143464] [-57590,0,0,0,0,-46644,-46644])))) (.split 1 1617 (.split 4 3003 (.assign 0 3 [274716,274716,311429,227854,227854] [-36713,-36713,0,-83575,-83575]) (.split 8 3993 (.assign 2 5 [126297,172103,190108,190108,190108,143461,143461] [-45806,0,0,0,0,-28642,-28642]) (.split 3 3003 (.split 2 2409 (.assign 0 1 [424381,424381,308064] [0,0,-116317]) (.split 7 3993 (.assign 2 5 [143305,172103,190108,190108,190108,143461,103195] [-17321,0,0,0,0,-28642,-57431]) (.split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.assign 2 5 [132518,178789,190108,190108,190108,132145,132145] [-46271,0,0,0,0,-46644,-46644])))) (.split 2 2409 (.assign 0 1 [424381,424381,308064] [0,0,-116317]) (.assign 2 5 [132518,190108,190108,190108,190108,143464,143464] [-57590,0,0,0,0,-46644,-46644]))))) (.assign 1 4 [124067,189607,190108,190108,190108,190108] [-66041,-501,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1235 : check table5 jZ90 jZ1234 = true := by decide

def jZ1230 : Tree := .split 1 1419 jZ1232 jZ1234

theorem jZ1231 : check table5 jZ86 jZ1230 = true := by
  rw [jZ1230,check,Bool.and_eq_true,jZ89,jZ91]
  exact ⟨jZ1233,jZ1235⟩

def jZ1226 : Tree := .split 7 3795 jZ1228 jZ1230

theorem jZ1227 : check table5 jZ82 jZ1226 = true := by
  rw [jZ1226,check,Bool.and_eq_true,jZ85,jZ87]
  exact ⟨jZ1229,jZ1231⟩

def jZ1222 : Tree := .split 8 3795 jZ1224 jZ1226

theorem jZ1223 : check table5 jZ78 jZ1222 = true := by
  rw [jZ1222,check,Bool.and_eq_true,jZ81,jZ83]
  exact ⟨jZ1225,jZ1227⟩

def jZ1218 : Tree := .split 2 2211 jZ1220 jZ1222

theorem jZ1219 : check table5 jZ74 jZ1218 = true := by
  rw [jZ1218,check,Bool.and_eq_true,jZ77,jZ79]
  exact ⟨jZ1221,jZ1223⟩

def jZ92 : Box := packedBox #[1000,1815,1815,2607,2607,2607,2607,3399,3399] #[1815,2607,2607,3399,3399,3399,3399,4216,4216]
theorem jZ93 : goRight jZ72 1 1815 = jZ92 :=
  box_congr _ _ (by decide) (by decide)

def jZ1236 : Tree := .assign 1 4 [158102,158102,190108,190108,190108,190108] [-32006,-32006,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1237 : check table5 jZ92 jZ1236 = true := by decide

def jZ1216 : Tree := .split 1 1815 jZ1218 jZ1236

theorem jZ1217 : check table5 jZ72 jZ1216 = true := by
  rw [jZ1216,check,Bool.and_eq_true,jZ75,jZ93]
  exact ⟨jZ1219,jZ1237⟩

def jZ94 : Box := packedBox #[1815,1815,1815,2607,2607,2607,2607,3399,3399] #[2607,2607,2607,3399,3399,3399,3399,4216,4216]
theorem jZ95 : goRight jZ70 0 1815 = jZ94 :=
  box_congr _ _ (by decide) (by decide)

def jZ1238 : Tree := .assign 0 5 [158102,158102,158102,190108,190108,190108,190108] [-32006,-32006,-32006,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1239 : check table5 jZ94 jZ1238 = true := by decide

def jZ1214 : Tree := .split 0 1815 jZ1216 jZ1238

theorem jZ1215 : check table5 jZ70 jZ1214 = true := by
  rw [jZ1214,check,Bool.and_eq_true,jZ73,jZ95]
  exact ⟨jZ1217,jZ1239⟩

def jZ96 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3399,3399] #[2607,2607,2607,3399,4216,4216,4216,4216,4216]
theorem jZ97 : goRight jZ68 6 3399 = jZ96 :=
  box_congr _ _ (by decide) (by decide)

def jZ98 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3399,3399] #[2607,2607,2607,3399,3795,3795,3795,3795,3795]
theorem jZ99 : goLeft jZ96 8 3795 = jZ98 :=
  box_congr _ _ (by decide) (by decide)

def jZ1242 : Tree := .split 1 1815 (.split 2 2211 (.assign 0 1 [371450,371450,325490] [0,0,-45960]) (.assign 2 5 [135190,164649,164649,164649,164649,164649,164649] [-29459,0,0,0,0,0,0])) (.split 4 3201 (.split 0 1815 (.split 1 2211 (.split 5 3201 (.split 3 2904 (.assign 1 3 [234042,234042,250962,210291,210291] [-16920,-16920,0,-40671,-40671]) (.assign 3 4 [177919,177919,177919,173837,173837,173837] [0,0,0,-4082,-4082,-4082])) (.split 2 2211 (.split 0 1419 (.split 4 2904 (.assign 0 3 [175654,298775,298775,238095,238095] [-123121,0,0,-60680,-60680]) (.assign 3 4 [168731,177919,173837,173837,173837,173837] [-9188,0,-4082,-4082,-4082,-4082])) (.split 3 2904 (.assign 0 3 [242064,298775,298775,238095,160674] [-24014,0,0,-60680,-105404]) (.assign 3 4 [177919,177919,173837,173837,173837,173837] [0,0,-4082,-4082,-4082,-4082]))) (.assign 2 5 [135190,164649,164649,169755,169755,169755,169755] [-34565,-5106,-5106,0,0,0,0]))) (.assign 1 6 [135190,135190,164649,164649,164649,164649,164649,164649] [-29459,-29459,0,0,0,0,0,0])) (.assign 0 3 [250618,250618,250618,193371,193371] [0,0,0,-57247,-57247])) (.assign 3 4 [164649,169755,169755,169755,169755,169755] [-5106,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1243 : check table5 jZ98 jZ1242 = true := by decide

def jZ100 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3399,3795] #[2607,2607,2607,3399,4216,4216,4216,4216,4216]
theorem jZ101 : goRight jZ96 8 3795 = jZ100 :=
  box_congr _ _ (by decide) (by decide)

def jZ102 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3399,3795] #[2607,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ103 : goLeft jZ100 5 3399 = jZ102 :=
  box_congr _ _ (by decide) (by decide)

def jZ104 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3399,3795] #[2607,2607,2607,3399,3399,3399,3795,3795,4216]
theorem jZ105 : goLeft jZ102 7 3795 = jZ104 :=
  box_congr _ _ (by decide) (by decide)

def jZ106 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3399,3795] #[1815,1815,2607,3399,3399,3399,3795,3795,4216]
theorem jZ107 : goLeft jZ104 1 1815 = jZ106 :=
  box_congr _ _ (by decide) (by decide)

def jZ1250 : Tree := .split 2 2211 (.assign 0 1 [371450,371450,325490] [0,0,-45960]) (.split 1 1419 (.split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])) (.split 3 3003 (.split 0 1419 (.split 2 2409 (.assign 0 1 [418646,418218,302328] [0,-428,-116318]) (.assign 2 5 [161310,190108,190108,190108,164649,164649,97254] [-11380,0,0,0,-25459,-25459,-75436])) (.split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.split 5 3102 (.assign 0 4 [181417,181417,227854,227854,202513,202513] [-36713,-36713,0,0,-15617,-15617]) (.split 4 3102 (.assign 2 4 [160592,197012,197012,197012,171610,171610] [-36420,0,0,0,-25402,-25402]) (.split 8 3993 (.assign 2 5 [128856,185741,190108,190108,175977,175977,138442] [-40787,-4367,0,0,-14131,-14131,-31201]) (.split 2 2409 (.split 7 3597 (.assign 2 4 [173957,196084,193096,193096,186700,186700] [-22127,0,-2988,-2988,-9384,-9384]) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716]))) (.assign 2 5 [139470,185741,190108,190108,175977,175977,108582] [-22708,-4367,0,0,-14131,-14131,-53596]))))))) (.assign 2 4 [149926,190108,190108,190108,175372,175372] [-40182,0,0,0,-14736,-14736])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1251 : check table5 jZ106 jZ1250 = true := by decide

def jZ108 : Box := packedBox #[1000,1815,1815,2607,2607,2607,3399,3399,3795] #[2607,2607,2607,3399,3399,3399,3795,3795,4216]
theorem jZ109 : goRight jZ104 1 1815 = jZ108 :=
  box_congr _ _ (by decide) (by decide)

def jZ110 : Box := packedBox #[1000,1815,1815,2607,2607,2607,3399,3399,3795] #[2607,2607,2607,3003,3003,3003,3795,3795,4216]
theorem jZ111 : goLeft jZ108 5 3003 = jZ110 :=
  box_congr _ _ (by decide) (by decide)

def jZ1254 : Tree := .assign 1 3 [231791,231791,223956,223956,223956] [0,0,-7835,-7835,-7835]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1255 : check table5 jZ110 jZ1254 = true := by decide

def jZ112 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3399,3795] #[2607,2607,2607,3399,3399,3399,3795,3795,4216]
theorem jZ113 : goRight jZ108 5 3003 = jZ112 :=
  box_congr _ _ (by decide) (by decide)

def jZ114 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3399,3795] #[1815,2607,2607,3399,3399,3399,3795,3795,4216]
theorem jZ115 : goLeft jZ112 0 1815 = jZ114 :=
  box_congr _ _ (by decide) (by decide)

def jZ116 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3399,3795] #[1815,2211,2607,3399,3399,3399,3795,3795,4216]
theorem jZ117 : goLeft jZ114 1 2211 = jZ116 :=
  box_congr _ _ (by decide) (by decide)

def jZ118 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3399,3795] #[1419,2211,2607,3399,3399,3399,3795,3795,4216]
theorem jZ119 : goLeft jZ116 0 1419 = jZ118 :=
  box_congr _ _ (by decide) (by decide)

def jZ120 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3399,3795] #[1419,2211,2607,3399,3399,3399,3597,3597,4216]
theorem jZ121 : goLeft jZ118 7 3597 = jZ120 :=
  box_congr _ _ (by decide) (by decide)

def jZ1264 : Tree := .assign 1 5 [120677,120677,190108,190108,190108,145726,145726] [-32006,-32006,0,0,0,-6957,-6957]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1265 : check table5 jZ120 jZ1264 = true := by decide

def jZ122 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3597,3795] #[1419,2211,2607,3399,3399,3399,3795,3795,4216]
theorem jZ123 : goRight jZ118 7 3597 = jZ122 :=
  box_congr _ _ (by decide) (by decide)

def jZ124 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3597,3795] #[1419,2211,2607,3003,3003,3399,3795,3795,4216]
theorem jZ125 : goLeft jZ122 4 3003 = jZ124 :=
  box_congr _ _ (by decide) (by decide)

def jZ1268 : Tree := .split 0 1221 (.split 2 2211 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 3 2805 (.assign 1 3 [213458,244963,239899,227854,162000] [-3898,0,-5064,-17109,-55356]) (.assign 2 4 [162098,198518,198518,198518,171610,171610] [-36420,0,0,0,-26908,-26908]))) (.assign 0 3 [196168,267735,267735,223956,223956] [-71567,0,0,-43779,-43779])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1269 : check table5 jZ124 jZ1268 = true := by decide

def jZ126 : Box := packedBox #[1000,1815,1815,2607,3003,3003,3399,3597,3795] #[1419,2211,2607,3399,3399,3399,3795,3795,4216]
theorem jZ127 : goRight jZ122 4 3003 = jZ126 :=
  box_congr _ _ (by decide) (by decide)

def jZ128 : Box := packedBox #[1000,1815,1815,2607,3003,3003,3399,3597,3795] #[1419,2211,2211,3399,3399,3399,3795,3795,4216]
theorem jZ129 : goLeft jZ126 2 2211 = jZ128 :=
  box_congr _ _ (by decide) (by decide)

def jZ1272 : Tree := .split 3 3003 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.assign 1 5 [147325,147325,206928,198518,198518,125804,125804] [-20758,-20758,0,-8410,-8410,-42279,-42279])) (.split 8 3993 (.assign 3 4 [180989,180989,180989,175372,175372,161466] [0,0,0,-5617,-5617,-19523]) (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 6 3597 (.assign 1 5 [152104,152104,190108,190108,190108,158056,117394] [-12348,-12348,0,0,0,-6396,-47058]) (.split 3 3201 (.assign 1 5 [129750,129750,200076,195092,195092,122378,122378] [-17332,-17332,0,-4984,-4984,-24704,-24704]) (.assign 3 9 [118063,118063,118063,157038,157038,173832,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-16794,0,-50670,-50670,-50670,-50670,-50670]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1273 : check table5 jZ128 jZ1272 = true := by decide

def jZ130 : Box := packedBox #[1000,1815,2211,2607,3003,3003,3399,3597,3795] #[1419,2211,2607,3399,3399,3399,3795,3795,4216]
theorem jZ131 : goRight jZ126 2 2211 = jZ130 :=
  box_congr _ _ (by decide) (by decide)

def jZ1274 : Tree := .split 3 3003 (.split 8 3993 (.assign 2 5 [133579,179385,190108,190108,175372,175372,137837] [-40182,-10723,0,0,-14736,-14736,-35924]) (.split 0 1221 (.split 1 2013 (.split 6 3597 (.assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]) (.split 2 2409 (.split 5 3201 (.assign 2 4 [162084,191543,202266,202266,164649,164649] [-29459,0,0,0,-26894,-26894]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [150587,179385,190108,190108,175372,175372,107977] [-22103,-10723,0,0,-14736,-14736,-64713]))) (.assign 1 5 [147325,177469,206928,198518,198518,144101,144101] [-39055,-8911,0,-8410,-8410,-42279,-42279])) (.split 1 2013 (.split 6 3597 (.assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]) (.split 2 2409 (.split 5 3201 (.assign 2 4 [162084,191543,202266,202266,164649,164649] [-29459,0,0,0,-26894,-26894]) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 5 [122755,177469,206928,198518,198518,144101,144101] [-63625,-8911,0,-8410,-8410,-42279,-42279]))) (.assign 2 5 [150587,179385,190108,190108,175372,175372,107977] [-22103,-10723,0,0,-14736,-14736,-64713]))) (.assign 1 5 [147325,177469,206928,198518,198518,144101,144101] [-39055,-8911,0,-8410,-8410,-42279,-42279])))) (.assign 2 4 [149926,190108,190108,190108,175372,175372] [-40182,0,0,0,-14736,-14736])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1275 : check table5 jZ130 jZ1274 = true := by decide

def jZ1270 : Tree := .split 2 2211 jZ1272 jZ1274

theorem jZ1271 : check table5 jZ126 jZ1270 = true := by
  rw [jZ1270,check,Bool.and_eq_true,jZ129,jZ131]
  exact ⟨jZ1273,jZ1275⟩

def jZ1266 : Tree := .split 4 3003 jZ1268 jZ1270

theorem jZ1267 : check table5 jZ122 jZ1266 = true := by
  rw [jZ1266,check,Bool.and_eq_true,jZ125,jZ127]
  exact ⟨jZ1269,jZ1271⟩

def jZ1262 : Tree := .split 7 3597 jZ1264 jZ1266

theorem jZ1263 : check table5 jZ118 jZ1262 = true := by
  rw [jZ1262,check,Bool.and_eq_true,jZ121,jZ123]
  exact ⟨jZ1265,jZ1267⟩

def jZ132 : Box := packedBox #[1419,1815,1815,2607,2607,3003,3399,3399,3795] #[1815,2211,2607,3399,3399,3399,3795,3795,4216]
theorem jZ133 : goRight jZ116 0 1419 = jZ132 :=
  box_congr _ _ (by decide) (by decide)

def jZ134 : Box := packedBox #[1419,1815,1815,2607,2607,3003,3399,3399,3795] #[1815,2211,2607,3003,3003,3399,3795,3795,4216]
theorem jZ135 : goLeft jZ132 4 3003 = jZ134 :=
  box_congr _ _ (by decide) (by decide)

def jZ1278 : Tree := .assign 0 3 [234920,267735,267735,223956,223956] [-32815,0,0,-43779,-43779]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1279 : check table5 jZ134 jZ1278 = true := by decide

def jZ136 : Box := packedBox #[1419,1815,1815,2607,3003,3003,3399,3399,3795] #[1815,2211,2607,3399,3399,3399,3795,3795,4216]
theorem jZ137 : goRight jZ132 4 3003 = jZ136 :=
  box_congr _ _ (by decide) (by decide)

def jZ138 : Box := packedBox #[1419,1815,1815,2607,3003,3003,3399,3399,3795] #[1815,2211,2607,3003,3399,3399,3795,3795,4216]
theorem jZ139 : goLeft jZ136 3 3003 = jZ138 :=
  box_congr _ _ (by decide) (by decide)

def jZ1282 : Tree := .split 3 2805 (.assign 0 2 [263209,267735,267735,235373] [0,0,0,-27836]) (.split 2 2211 (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.assign 1 5 [140364,140364,206928,198518,198518,125804,125804] [-20758,-20758,0,-8410,-8410,-35318,-35318])) (.split 8 3993 (.assign 2 5 [129461,186346,190108,190108,175372,175372,137837] [-40182,-3762,0,0,-14736,-14736,-31806]) (.split 7 3597 (.assign 1 5 [133948,184801,206928,198518,198518,173484,173484] [-59764,-8911,0,-8410,-8410,-20228,-20228]) (.split 0 1617 (.split 6 3597 (.assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]) (.split 1 2013 (.split 5 3201 (.assign 0 4 [156510,213221,227854,227854,197269,197269] [-60609,-3898,0,0,-19850,-19850]) (.split 2 2409 (.split 4 3201 (.assign 2 4 [154910,191330,195092,195092,171610,171610] [-36420,0,0,0,-19720,-19720]) (.split 3 2904 (.assign 0 2 [269657,293671,293671,214081] [0,0,0,-55576]) (.split 8 4092 (.assign 2 5 [110090,187968,190108,190108,175977,175977,112857] [-40787,-2140,0,0,-14131,-14131,-38020]) (.split 4 3300 (.assign 2 4 [151996,190643,192783,192783,173837,173837] [-38647,0,0,0,-16806,-16806]) (.assign 4 8 [81005,81005,106368,106368,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-19213,0,0,0,0,0,0]))))) (.assign 2 5 [140075,186346,190108,190713,175977,175977,108582] [-22708,-4367,-605,0,-14736,-14736,-54201]))) (.assign 1 5 [140364,170508,206928,198518,198518,144101,144101] [-39055,-8911,0,-8410,-8410,-35318,-35318]))) (.assign 0 4 [162314,196349,227854,227854,162000,162000] [-37933,-3898,0,0,-38247,-38247])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1283 : check table5 jZ138 jZ1282 = true := by decide

def jZ140 : Box := packedBox #[1419,1815,1815,3003,3003,3003,3399,3399,3795] #[1815,2211,2607,3399,3399,3399,3795,3795,4216]
theorem jZ141 : goRight jZ136 3 3003 = jZ140 :=
  box_congr _ _ (by decide) (by decide)

def jZ1284 : Tree := .split 5 3201 (.assign 0 4 [136660,193371,193371,193371,193371,193371] [-56711,0,0,0,0,0]) (.split 2 2211 (.split 8 3993 (.assign 3 4 [181594,181594,182199,175977,175977,162071] [-605,-605,0,-6222,-6222,-20128]) (.split 7 3597 (.assign 1 5 [120116,120116,190108,190108,190108,145726,145726] [-32006,-32006,0,0,0,-6396,-6396]) (.split 2 2013 (.assign 0 1 [366175,348562,348562] [0,-17613,-17613]) (.split 6 3597 (.assign 3 4 [185481,185481,185481,183712,175372,143464] [0,0,0,-1769,-10109,-42017]) (.split 3 3201 (.split 4 3201 (.split 4 3102 (.assign 0 3 [255467,298775,307582,217915,217915] [-52115,-8807,0,-89667,-89667]) (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [162362,196397,208318,205292,205292,156403] [-32336,-11921,0,-3026,-3026,-38295])) (.assign 1 5 [131940,131940,202266,202266,195092,122378,122378] [-17332,-17332,0,0,-7174,-26894,-26894]))) (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 0 1716 (.assign 0 1 [375886,357157,331423] [0,-18729,-44463]) (.assign 0 4 [171158,185634,205292,205292,170023,170023] [-26397,-11921,0,0,-27532,-27532]))) (.assign 1 5 [129750,129750,200076,195092,195092,122378,122378] [-17332,-17332,0,-4984,-4984,-24704,-24704]))) (.assign 3 9 [118063,118063,118063,157038,157038,173832,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-16794,0,-50670,-50670,-50670,-50670,-50670])))))) (.assign 2 4 [149926,190108,190108,190108,175372,175372] [-40182,0,0,0,-14736,-14736]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1285 : check table5 jZ140 jZ1284 = true := by decide

def jZ1280 : Tree := .split 3 3003 jZ1282 jZ1284

theorem jZ1281 : check table5 jZ136 jZ1280 = true := by
  rw [jZ1280,check,Bool.and_eq_true,jZ139,jZ141]
  exact ⟨jZ1283,jZ1285⟩

def jZ1276 : Tree := .split 4 3003 jZ1278 jZ1280

theorem jZ1277 : check table5 jZ132 jZ1276 = true := by
  rw [jZ1276,check,Bool.and_eq_true,jZ135,jZ137]
  exact ⟨jZ1279,jZ1281⟩

def jZ1260 : Tree := .split 0 1419 jZ1262 jZ1276

theorem jZ1261 : check table5 jZ116 jZ1260 = true := by
  rw [jZ1260,check,Bool.and_eq_true,jZ119,jZ133]
  exact ⟨jZ1263,jZ1277⟩

def jZ142 : Box := packedBox #[1000,2211,2211,2607,2607,3003,3399,3399,3795] #[1815,2607,2607,3399,3399,3399,3795,3795,4216]
theorem jZ143 : goRight jZ114 1 2211 = jZ142 :=
  box_congr _ _ (by decide) (by decide)

def jZ1286 : Tree := .assign 1 5 [160649,160649,190108,190108,190108,135691,135691] [-501,-501,0,0,0,-25459,-25459]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1287 : check table5 jZ142 jZ1286 = true := by decide

def jZ1258 : Tree := .split 1 2211 jZ1260 jZ1286

theorem jZ1259 : check table5 jZ114 jZ1258 = true := by
  rw [jZ1258,check,Bool.and_eq_true,jZ117,jZ143]
  exact ⟨jZ1261,jZ1287⟩

def jZ144 : Box := packedBox #[1815,1815,1815,2607,2607,3003,3399,3399,3795] #[2607,2607,2607,3399,3399,3399,3795,3795,4216]
theorem jZ145 : goRight jZ112 0 1815 = jZ144 :=
  box_congr _ _ (by decide) (by decide)

def jZ1288 : Tree := .split 3 3003 (.assign 0 4 [223956,223956,223956,223956,158102,158102] [0,0,0,0,-65854,-65854]) (.split 2 2211 (.split 3 3201 (.assign 0 4 [193371,193371,193371,193371,158102,158102] [0,0,0,0,-35269,-35269]) (.assign 3 4 [182199,182199,182199,175977,175977,150723] [0,0,0,-6222,-6222,-31476])) (.assign 0 4 [158102,158102,189607,189607,189607,189607] [-31505,-31505,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1289 : check table5 jZ144 jZ1288 = true := by decide

def jZ1256 : Tree := .split 0 1815 jZ1258 jZ1288

theorem jZ1257 : check table5 jZ112 jZ1256 = true := by
  rw [jZ1256,check,Bool.and_eq_true,jZ115,jZ145]
  exact ⟨jZ1259,jZ1289⟩

def jZ1252 : Tree := .split 5 3003 jZ1254 jZ1256

theorem jZ1253 : check table5 jZ108 jZ1252 = true := by
  rw [jZ1252,check,Bool.and_eq_true,jZ111,jZ113]
  exact ⟨jZ1255,jZ1257⟩

def jZ1248 : Tree := .split 1 1815 jZ1250 jZ1252

theorem jZ1249 : check table5 jZ104 jZ1248 = true := by
  rw [jZ1248,check,Bool.and_eq_true,jZ107,jZ109]
  exact ⟨jZ1251,jZ1253⟩

def jZ146 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3795,3795] #[2607,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ147 : goRight jZ102 7 3795 = jZ146 :=
  box_congr _ _ (by decide) (by decide)

def jZ148 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3795,3795] #[1815,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ149 : goLeft jZ146 1 1815 = jZ148 :=
  box_congr _ _ (by decide) (by decide)

def jZ150 : Box := packedBox #[1000,1000,1815,2607,2607,2607,3399,3795,3795] #[1815,1815,2211,3399,3399,3399,4216,4216,4216]
theorem jZ151 : goLeft jZ148 2 2211 = jZ150 :=
  box_congr _ _ (by decide) (by decide)

def jZ1294 : Tree := .assign 0 1 [371450,371450,325490] [0,0,-45960]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1295 : check table5 jZ150 jZ1294 = true := by decide

def jZ152 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3399,3795,3795] #[1815,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ153 : goRight jZ148 2 2211 = jZ152 :=
  box_congr _ _ (by decide) (by decide)

def jZ154 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3399,3795,3795] #[1815,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ155 : goLeft jZ152 6 3795 = jZ154 :=
  box_congr _ _ (by decide) (by decide)

def jZ156 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3399,3795,3795] #[1815,1815,2607,3399,3399,3399,3795,3993,3993]
theorem jZ157 : goLeft jZ154 8 3993 = jZ156 :=
  box_congr _ _ (by decide) (by decide)

def jZ1300 : Tree := .assign 2 5 [144302,190108,190108,190108,164649,143461,143461] [-45806,0,0,0,-25459,-46647,-46647]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1301 : check table5 jZ156 jZ1300 = true := by decide

def jZ158 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3399,3795,3993] #[1815,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ159 : goRight jZ154 8 3993 = jZ158 :=
  box_congr _ _ (by decide) (by decide)

def jZ160 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3399,3795,3993] #[1419,1419,2607,3399,3399,3399,3795,4216,4216]
theorem jZ161 : goLeft jZ158 1 1419 = jZ160 :=
  box_congr _ _ (by decide) (by decide)

def jZ1304 : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1305 : check table5 jZ160 jZ1304 = true := by decide

def jZ162 : Box := packedBox #[1000,1419,2211,2607,2607,2607,3399,3795,3993] #[1815,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ163 : goRight jZ158 1 1419 = jZ162 :=
  box_congr _ _ (by decide) (by decide)

def jZ164 : Box := packedBox #[1000,1419,2211,2607,2607,2607,3399,3795,3993] #[1815,1815,2607,3003,3003,3003,3795,4216,4216]
theorem jZ165 : goLeft jZ162 5 3003 = jZ164 :=
  box_congr _ _ (by decide) (by decide)

def jZ1308 : Tree := .assign 1 3 [202874,239587,227854,227854,227854] [-36713,0,-11733,-11733,-11733]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1309 : check table5 jZ164 jZ1308 = true := by decide

def jZ166 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3399,3795,3993] #[1815,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ167 : goRight jZ162 5 3003 = jZ166 :=
  box_congr _ _ (by decide) (by decide)

def jZ168 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3399,3795,3993] #[1419,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ169 : goLeft jZ166 0 1419 = jZ168 :=
  box_congr _ _ (by decide) (by decide)

def jZ170 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3399,3795,3993] #[1419,1815,2409,3399,3399,3399,3795,4216,4216]
theorem jZ171 : goLeft jZ168 2 2409 = jZ170 :=
  box_congr _ _ (by decide) (by decide)

def jZ1314 : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1315 : check table5 jZ170 jZ1314 = true := by decide

def jZ172 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3399,3795,3993] #[1419,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ173 : goRight jZ168 2 2409 = jZ172 :=
  box_congr _ _ (by decide) (by decide)

def jZ174 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3399,3795,3993] #[1419,1815,2607,3003,3003,3399,3795,4216,4216]
theorem jZ175 : goLeft jZ172 4 3003 = jZ174 :=
  box_congr _ _ (by decide) (by decide)

def jZ176 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3399,3795,3993] #[1419,1815,2607,2805,2805,3399,3795,4216,4216]
theorem jZ177 : goLeft jZ174 4 2805 = jZ176 :=
  box_congr _ _ (by decide) (by decide)

def jZ1320 : Tree := .assign 0 3 [204913,274716,279242,239899,239899] [-74329,-4526,0,-39343,-39343]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1321 : check table5 jZ176 jZ1320 = true := by decide

def jZ178 : Box := packedBox #[1000,1419,2409,2607,2805,3003,3399,3795,3993] #[1419,1815,2607,3003,3003,3399,3795,4216,4216]
theorem jZ179 : goRight jZ174 4 2805 = jZ178 :=
  box_congr _ _ (by decide) (by decide)

def jZ1322 : Tree := .split 7 3993 (.assign 2 5 [158641,187439,198518,202280,175372,154184,113918] [-28044,-10723,-3762,0,-26908,-43978,-72767]) (.split 8 4092 (.assign 2 5 [163525,184927,198518,202280,175372,142217,142217] [-32125,-10723,-3762,0,-26908,-53433,-53433]) (.split 0 1221 (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 6 3597 (.assign 2 5 [171658,184033,201506,198518,186700,118221,118221] [-15924,-3549,0,-2988,-14806,-69361,-69361]) (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.assign 1 3 [198078,239587,227854,227854,188626] [-15670,0,-11733,-11733,-25122]) (.split 5 3300 (.split 3 2805 (.split 3 2706 (.split 7 4092 (.assign 2 5 [177465,189840,203431,208371,176550,143395,123622] [-21325,-11901,-4940,0,-31821,-58346,-75168]) (.split 0 1122 (.split 6 3696 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [206103,247744,245426,227854,174076] [-8901,0,-2318,-19890,-40928])) (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [206103,247744,245426,227854,174076] [-8901,0,-2318,-19890,-40928]))) (.assign 0 3 [201011,294665,277435,262656,153292] [-34762,0,-17230,-32009,-82481]))) (.assign 2 5 [173583,195666,203431,208371,176550,132340,132340] [-30043,-7960,-4940,0,-31821,-71286,-71286])) (.assign 2 5 [173583,203431,203431,208371,176550,137085,137085] [-34788,-4940,-4940,0,-31821,-71286,-71286])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])))))) (.split 1 1617 (.split 6 3597 (.split 3 2805 (.assign 0 3 [235964,274716,279242,239899,178262] [-25873,-4526,0,-39343,-83575]) (.assign 2 5 [155235,201506,201506,198518,186700,132145,132145] [-46271,0,0,-2988,-14806,-69361,-69361])) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 3 [258516,274716,311429,227854,227854] [-52913,-36713,0,-83575,-83575]))) (.assign 0 3 [217640,277435,293105,227854,227854] [-75465,-15670,0,-65251,-65251]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1323 : check table5 jZ178 jZ1322 = true := by decide

def jZ1318 : Tree := .split 4 2805 jZ1320 jZ1322

theorem jZ1319 : check table5 jZ174 jZ1318 = true := by
  rw [jZ1318,check,Bool.and_eq_true,jZ177,jZ179]
  exact ⟨jZ1321,jZ1323⟩

def jZ180 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3399,3795,3993] #[1419,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ181 : goRight jZ172 4 3003 = jZ180 :=
  box_congr _ _ (by decide) (by decide)

def jZ182 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3399,3795,3993] #[1419,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ183 : goLeft jZ180 3 3003 = jZ182 :=
  box_congr _ _ (by decide) (by decide)

def jZ184 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3399,3795,3993] #[1419,1815,2607,3003,3399,3399,3795,3993,4216]
theorem jZ185 : goLeft jZ182 7 3993 = jZ184 :=
  box_congr _ _ (by decide) (by decide)

def jZ1328 : Tree := .split 4 3201 (.assign 2 5 [148289,177087,195092,195092,175372,154184,113918] [-28044,-10723,0,0,-19720,-33626,-62415]) (.assign 2 5 [139407,168205,190108,190108,175977,154789,114523] [-28649,-11328,0,0,-14131,-24744,-53533])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1329 : check table5 jZ184 jZ1328 = true := by decide

def jZ186 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3399,3993,3993] #[1419,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ187 : goRight jZ182 7 3993 = jZ186 :=
  box_congr _ _ (by decide) (by decide)

def jZ188 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3399,3993,3993] #[1419,1815,2607,3003,3399,3399,3795,4092,4092]
theorem jZ189 : goLeft jZ186 8 4092 = jZ188 :=
  box_congr _ _ (by decide) (by decide)

def jZ1332 : Tree := .assign 2 5 [146384,167786,190108,190108,175372,142217,142217] [-32125,-10723,0,0,-14736,-36292,-36292]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1333 : check table5 jZ188 jZ1332 = true := by decide

def jZ190 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3399,3993,4092] #[1419,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ191 : goRight jZ186 8 4092 = jZ190 :=
  box_congr _ _ (by decide) (by decide)

def jZ192 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3399,3993,4092] #[1221,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ193 : goLeft jZ190 0 1221 = jZ192 :=
  box_congr _ _ (by decide) (by decide)

def jZ194 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3399,3993,4092] #[1221,1815,2508,3003,3399,3399,3795,4216,4216]
theorem jZ195 : goLeft jZ192 2 2508 = jZ194 :=
  box_congr _ _ (by decide) (by decide)

def jZ1338 : Tree := .assign 0 1 [443208,460730,289802] [-17522,0,-170928]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1339 : check table5 jZ194 jZ1338 = true := by decide

def jZ196 : Box := packedBox #[1000,1419,2508,2607,3003,3003,3399,3993,4092] #[1221,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ197 : goRight jZ192 2 2508 = jZ196 :=
  box_congr _ _ (by decide) (by decide)

def jZ198 : Box := packedBox #[1000,1419,2508,2607,3003,3003,3399,3993,4092] #[1221,1815,2607,3003,3399,3399,3597,4216,4216]
theorem jZ199 : goLeft jZ196 6 3597 = jZ198 :=
  box_congr _ _ (by decide) (by decide)

def jZ1342 : Tree := .split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.assign 2 5 [161099,173474,202266,202266,186558,118079,118079] [-15782,-3407,0,0,-15708,-58802,-58802]) (.split 3 2805 (.split 4 3201 (.split 7 4092 (.assign 2 5 [163241,175616,197938,195092,186558,134901,115128] [-12831,-3407,0,-2846,-11380,-44122,-60944]) (.split 0 1122 (.split 2 2541 (.assign 0 1 [456499,480313,285712] [-23814,0,-194601]) (.assign 2 5 [161257,169146,197938,195092,186558,118079,118079] [-11296,-3407,0,-2846,-11380,-54474,-54474])) (.split 3 2706 (.assign 0 2 [259903,281143,277435,249134] [-21240,0,-3708,-32009]) (.assign 2 5 [156771,178854,197938,195092,186558,125648,125648] [-23351,-1268,0,-2846,-11380,-54474,-54474])))) (.split 4 3300 (.split 7 4092 (.assign 2 5 [154394,166769,194407,192783,185336,133679,113906] [-11609,-2185,0,-1624,-9071,-35275,-52097]) (.split 3 2706 (.split 0 1122 (.split 2 2541 (.assign 0 1 [456499,480313,285712] [-23814,0,-194601]) (.assign 2 5 [150467,158356,194407,192783,185336,116857,116857] [-10074,-2185,0,-1624,-9071,-43684,-43684])) (.assign 0 2 [259903,281143,277435,249134] [-21240,0,-3708,-32009])) (.assign 2 5 [145981,168064,194407,192783,185336,124426,124426] [-22129,-46,0,-1624,-9071,-43684,-43684]))) (.assign 4 8 [81005,81005,91390,123162,125581,125581,125581,125581,125581,125581] [-44576,-44576,-34191,-2419,0,0,0,0,0,0]))) (.assign 2 5 [148941,178789,190108,190108,183712,132145,132145] [-29848,0,0,0,-6396,-46644,-46644])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1343 : check table5 jZ198 jZ1342 = true := by decide

def jZ200 : Box := packedBox #[1000,1419,2508,2607,3003,3003,3597,3993,4092] #[1221,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ201 : goRight jZ196 6 3597 = jZ200 :=
  box_congr _ _ (by decide) (by decide)

def jZ202 : Box := packedBox #[1000,1419,2508,2607,3003,3003,3597,3993,4092] #[1221,1617,2607,3003,3399,3399,3795,4216,4216]
theorem jZ203 : goLeft jZ200 1 1617 = jZ202 :=
  box_congr _ _ (by decide) (by decide)

def jZ1346 : Tree := .assign 0 1 [491244,525570,274716] [-34326,0,-250854]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1347 : check table5 jZ202 jZ1346 = true := by decide

def jZ204 : Box := packedBox #[1000,1617,2508,2607,3003,3003,3597,3993,4092] #[1221,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ205 : goRight jZ200 1 1617 = jZ204 :=
  box_congr _ _ (by decide) (by decide)

def jZ1348 : Tree := .split 5 3201 (.split 3 2805 (.assign 1 3 [200701,242210,239899,214465,214465] [-41509,0,-2311,-27745,-27745]) (.assign 2 5 [161099,190947,202266,202266,175372,135907,135907] [-33610,-3762,0,0,-26894,-58802,-58802])) (.split 5 3300 (.split 3 2805 (.split 7 4092 (.assign 2 5 [161298,173673,195995,197173,176550,143395,123622] [-21325,-11901,-1178,0,-20623,-42179,-59001]) (.split 4 3135 (.split 5 3234 (.assign 1 3 [196728,243131,239899,219082,198014] [-32319,0,-3232,-24049,-31033]) (.split 0 1122 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [201490,243131,239899,219082,187728] [-22553,0,-3232,-24049,-36315])) (.split 1 1716 (.assign 0 1 [466694,488678,278179] [-21984,0,-210499]) (.assign 1 3 [201490,243131,239899,219082,187728] [-22553,0,-3232,-24049,-36315])))) (.split 3 2706 (.split 0 1122 (.split 2 2541 (.assign 0 1 [456499,480313,285712] [-23814,0,-194601]) (.split 6 3696 (.assign 2 5 [154104,161993,195995,195995,181110,121597,121597] [-14814,-6925,0,0,-14885,-47321,-47321]) (.split 3 2640 (.assign 0 2 [257686,294731,277435,266221] [-37045,0,-17296,-28510]) (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.split 4 3201 (.assign 2 5 [156961,168338,198852,198924,176550,128635,128635] [-21852,-10475,-72,0,-22374,-50178,-50178]) (.split 8 4158 (.assign 2 5 [157149,167175,195995,195995,176550,136399,136399] [-20501,-10475,0,0,-19445,-41251,-41251]) (.split 7 4158 (.assign 2 5 [155798,167175,195995,195995,176550,136399,127284] [-20501,-10475,0,0,-19445,-41251,-49015]) (.assign 4 8 [67393,67393,111879,126893,126893,126893,126893,126893,126893,126893] [-59500,-59500,-15014,0,0,0,0,0,0,0])))))))) (.assign 0 2 [259903,281143,277435,249134] [-21240,0,-3708,-32009])) (.assign 2 5 [149618,171701,195995,196067,176550,132340,132340] [-30043,-7960,-72,0,-19517,-47321,-47321])))) (.assign 2 5 [154828,184676,195995,197173,176550,137085,137085] [-34788,-4940,-1178,0,-20623,-52531,-52531])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1349 : check table5 jZ204 jZ1348 = true := by decide

def jZ1344 : Tree := .split 1 1617 jZ1346 jZ1348

theorem jZ1345 : check table5 jZ200 jZ1344 = true := by
  rw [jZ1344,check,Bool.and_eq_true,jZ203,jZ205]
  exact ⟨jZ1347,jZ1349⟩

def jZ1340 : Tree := .split 6 3597 jZ1342 jZ1344

theorem jZ1341 : check table5 jZ196 jZ1340 = true := by
  rw [jZ1340,check,Bool.and_eq_true,jZ199,jZ201]
  exact ⟨jZ1343,jZ1345⟩

def jZ1336 : Tree := .split 2 2508 jZ1338 jZ1340

theorem jZ1337 : check table5 jZ192 jZ1336 = true := by
  rw [jZ1336,check,Bool.and_eq_true,jZ195,jZ197]
  exact ⟨jZ1339,jZ1341⟩

def jZ206 : Box := packedBox #[1221,1419,2409,2607,3003,3003,3399,3993,4092] #[1419,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ207 : goRight jZ190 0 1221 = jZ206 :=
  box_congr _ _ (by decide) (by decide)

def jZ208 : Box := packedBox #[1221,1419,2409,2607,3003,3003,3399,3993,4092] #[1419,1815,2508,3003,3399,3399,3795,4216,4216]
theorem jZ209 : goLeft jZ206 2 2508 = jZ208 :=
  box_congr _ _ (by decide) (by decide)

def jZ210 : Box := packedBox #[1221,1419,2409,2607,3003,3003,3399,3993,4092] #[1419,1815,2508,3003,3399,3399,3597,4216,4216]
theorem jZ211 : goLeft jZ208 6 3597 = jZ210 :=
  box_congr _ _ (by decide) (by decide)

def jZ1354 : Tree := .split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.assign 0 4 [127423,194659,229707,229707,190479,190479] [-84759,-17523,0,0,-21703,-21703])) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 4 3201 (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.assign 2 5 [140348,186619,197938,195092,186558,132145,132145] [-46271,0,0,-2846,-11380,-54474,-54474])) (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.split 7 4092 (.assign 2 5 [129790,176061,190108,190108,183712,145085,120867] [-34993,0,0,0,-6396,-30976,-43916]) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1355 : check table5 jZ210 jZ1354 = true := by decide

def jZ212 : Box := packedBox #[1221,1419,2409,2607,3003,3003,3597,3993,4092] #[1419,1815,2508,3003,3399,3399,3795,4216,4216]
theorem jZ213 : goRight jZ208 6 3597 = jZ212 :=
  box_congr _ _ (by decide) (by decide)

def jZ1356 : Tree := .split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.assign 0 4 [127423,194659,229707,229707,190479,190479] [-84759,-17523,0,0,-21703,-21703])) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 4 3201 (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.split 7 4092 (.assign 2 5 [140090,186361,195092,195697,175977,149452,125234] [-39360,-4367,-605,0,-19720,-41276,-54216]) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])))) (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.split 7 4092 (.assign 2 5 [129790,176061,190108,190108,175977,149452,125234] [-39360,-4367,0,0,-14131,-30976,-43916]) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1357 : check table5 jZ212 jZ1356 = true := by decide

def jZ1352 : Tree := .split 6 3597 jZ1354 jZ1356

theorem jZ1353 : check table5 jZ208 jZ1352 = true := by
  rw [jZ1352,check,Bool.and_eq_true,jZ211,jZ213]
  exact ⟨jZ1355,jZ1357⟩

def jZ214 : Box := packedBox #[1221,1419,2508,2607,3003,3003,3399,3993,4092] #[1419,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ215 : goRight jZ206 2 2508 = jZ214 :=
  box_congr _ _ (by decide) (by decide)

def jZ1358 : Tree := .split 6 3597 (.split 3 2805 (.split 5 3201 (.assign 2 5 [161099,173474,202266,202266,186558,118079,118079] [-15782,-3407,0,0,-15708,-58802,-58802]) (.split 3 2706 (.assign 0 2 [269555,279456,274716,250166] [-9901,0,-4740,-29290]) (.assign 2 5 [148941,171024,190108,190108,183712,124380,124380] [-22083,0,0,0,-6396,-46644,-46644]))) (.assign 2 5 [148941,178789,190108,190108,183712,132145,132145] [-29848,0,0,0,-6396,-46644,-46644])) (.split 3 2805 (.split 5 3201 (.split 3 2706 (.assign 0 2 [269555,279456,274716,250166] [-9901,0,-4740,-29290]) (.assign 2 5 [161099,183182,202266,202266,175372,131162,131162] [-28865,-6782,0,0,-26894,-58802,-58802])) (.split 3 2706 (.assign 0 2 [269555,279456,274716,250166] [-9901,0,-4740,-29290]) (.split 4 3201 (.split 4 3102 (.assign 2 5 [155845,177928,197012,197617,175977,131767,131767] [-29470,-7387,-605,0,-21640,-53548,-53548]) (.assign 2 5 [150189,172272,195410,195092,176295,132085,132085] [-29788,-7705,0,-318,-19115,-47892,-47892])) (.split 5 3300 (.assign 2 5 [147569,169652,195995,195995,176550,132340,132340] [-30043,-7960,0,0,-19445,-45272,-45272]) (.assign 4 8 [67393,81005,106368,123162,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-2419,0,0,0,0,0,0]))))) (.assign 2 5 [148941,178789,190108,190108,175372,135907,135907] [-33610,-3762,0,0,-14736,-46644,-46644]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1359 : check table5 jZ214 jZ1358 = true := by decide

def jZ1350 : Tree := .split 2 2508 jZ1352 jZ1358

theorem jZ1351 : check table5 jZ206 jZ1350 = true := by
  rw [jZ1350,check,Bool.and_eq_true,jZ209,jZ215]
  exact ⟨jZ1353,jZ1359⟩

def jZ1334 : Tree := .split 0 1221 jZ1336 jZ1350

theorem jZ1335 : check table5 jZ190 jZ1334 = true := by
  rw [jZ1334,check,Bool.and_eq_true,jZ193,jZ207]
  exact ⟨jZ1337,jZ1351⟩

def jZ1330 : Tree := .split 8 4092 jZ1332 jZ1334

theorem jZ1331 : check table5 jZ186 jZ1330 = true := by
  rw [jZ1330,check,Bool.and_eq_true,jZ189,jZ191]
  exact ⟨jZ1333,jZ1335⟩

def jZ1326 : Tree := .split 7 3993 jZ1328 jZ1330

theorem jZ1327 : check table5 jZ182 jZ1326 = true := by
  rw [jZ1326,check,Bool.and_eq_true,jZ185,jZ187]
  exact ⟨jZ1329,jZ1331⟩

def jZ216 : Box := packedBox #[1000,1419,2409,3003,3003,3003,3399,3795,3993] #[1419,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ217 : goRight jZ180 3 3003 = jZ216 :=
  box_congr _ _ (by decide) (by decide)

def jZ1360 : Tree := .split 7 3993 (.assign 2 5 [132518,190108,190108,190108,175372,161466,121200] [-35326,0,0,0,-14736,-28642,-46644]) (.split 4 3201 (.assign 2 5 [137502,195092,195092,195092,175372,143464,143464] [-57590,0,0,0,-19720,-51628,-51628]) (.assign 2 5 [125259,182849,190108,190108,175977,144069,144069] [-58195,-605,0,0,-14131,-39385,-39385]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1361 : check table5 jZ216 jZ1360 = true := by decide

def jZ1324 : Tree := .split 3 3003 jZ1326 jZ1360

theorem jZ1325 : check table5 jZ180 jZ1324 = true := by
  rw [jZ1324,check,Bool.and_eq_true,jZ183,jZ217]
  exact ⟨jZ1327,jZ1361⟩

def jZ1316 : Tree := .split 4 3003 jZ1318 jZ1324

theorem jZ1317 : check table5 jZ172 jZ1316 = true := by
  rw [jZ1316,check,Bool.and_eq_true,jZ175,jZ181]
  exact ⟨jZ1319,jZ1325⟩

def jZ1312 : Tree := .split 2 2409 jZ1314 jZ1316

theorem jZ1313 : check table5 jZ168 jZ1312 = true := by
  rw [jZ1312,check,Bool.and_eq_true,jZ171,jZ173]
  exact ⟨jZ1315,jZ1317⟩

def jZ218 : Box := packedBox #[1419,1419,2211,2607,2607,3003,3399,3795,3993] #[1815,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ219 : goRight jZ166 0 1419 = jZ218 :=
  box_congr _ _ (by decide) (by decide)

def jZ220 : Box := packedBox #[1419,1419,2211,2607,2607,3003,3399,3795,3993] #[1815,1815,2607,3003,3003,3399,3795,4216,4216]
theorem jZ221 : goLeft jZ218 4 3003 = jZ220 :=
  box_congr _ _ (by decide) (by decide)

def jZ1364 : Tree := .assign 0 3 [274716,274716,311429,227854,227854] [-36713,-36713,0,-83575,-83575]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1365 : check table5 jZ220 jZ1364 = true := by decide

def jZ222 : Box := packedBox #[1419,1419,2211,2607,3003,3003,3399,3795,3993] #[1815,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ223 : goRight jZ218 4 3003 = jZ222 :=
  box_congr _ _ (by decide) (by decide)

def jZ224 : Box := packedBox #[1419,1419,2211,2607,3003,3003,3399,3795,3993] #[1815,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ225 : goLeft jZ222 3 3003 = jZ224 :=
  box_congr _ _ (by decide) (by decide)

def jZ226 : Box := packedBox #[1419,1419,2211,2607,3003,3003,3399,3795,3993] #[1815,1815,2607,2805,3399,3399,3795,4216,4216]
theorem jZ227 : goLeft jZ224 3 2805 = jZ226 :=
  box_congr _ _ (by decide) (by decide)

def jZ1370 : Tree := .assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1371 : check table5 jZ226 jZ1370 = true := by decide

def jZ228 : Box := packedBox #[1419,1419,2211,2805,3003,3003,3399,3795,3993] #[1815,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ229 : goRight jZ224 3 2805 = jZ228 :=
  box_congr _ _ (by decide) (by decide)

def jZ230 : Box := packedBox #[1419,1419,2211,2805,3003,3003,3399,3795,3993] #[1815,1815,2607,3003,3399,3399,3795,3993,4216]
theorem jZ231 : goLeft jZ228 7 3993 = jZ230 :=
  box_congr _ _ (by decide) (by decide)

def jZ1374 : Tree := .split 2 2409 (.split 6 3597 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716])) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716]))) (.assign 2 5 [136911,183182,190108,190108,175372,158302,118036] [-32162,-3762,0,0,-14736,-28642,-51037])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1375 : check table5 jZ230 jZ1374 = true := by decide

def jZ232 : Box := packedBox #[1419,1419,2211,2805,3003,3003,3399,3993,3993] #[1815,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ233 : goRight jZ228 7 3993 = jZ232 :=
  box_congr _ _ (by decide) (by decide)

def jZ234 : Box := packedBox #[1419,1419,2211,2805,3003,3003,3399,3993,3993] #[1815,1815,2607,3003,3201,3201,3795,4216,4216]
theorem jZ235 : goLeft jZ232 5 3201 = jZ234 :=
  box_congr _ _ (by decide) (by decide)

def jZ1378 : Tree := .assign 0 4 [156510,156510,227854,227854,173373,173373] [-36713,-36713,0,0,-19850,-19850]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1379 : check table5 jZ234 jZ1378 = true := by decide

def jZ236 : Box := packedBox #[1419,1419,2211,2805,3003,3201,3399,3993,3993] #[1815,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ237 : goRight jZ232 5 3201 = jZ236 :=
  box_congr _ _ (by decide) (by decide)

def jZ238 : Box := packedBox #[1419,1419,2211,2805,3003,3201,3399,3993,3993] #[1815,1815,2607,3003,3399,3399,3597,4216,4216]
theorem jZ239 : goLeft jZ236 6 3597 = jZ238 :=
  box_congr _ _ (by decide) (by decide)

def jZ1382 : Tree := .split 2 2409 (.split 4 3201 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [196002,196002,231050,231050,191822,142933] [-18866,-18866,0,0,-23046,-71935])) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716]))) (.split 4 3201 (.assign 2 5 [140348,186619,197938,195092,186558,132145,132145] [-46271,0,0,-2846,-11380,-54474,-54474]) (.split 7 4092 (.assign 2 5 [129790,176061,190108,190108,183712,145085,120867] [-34993,0,0,0,-6396,-30976,-43916]) (.split 1 1617 (.split 2 2508 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 2 5 [141682,171530,190108,190108,183712,132145,132145] [-29848,0,0,0,-6396,-39385,-39385])) (.split 4 3300 (.split 0 1617 (.split 2 2508 (.split 6 3498 (.assign 2 5 [130082,176353,194931,192783,189228,132145,132145] [-46271,0,0,-2148,-5703,-44208,-44208]) (.split 3 2904 (.assign 0 2 [274049,289802,289802,214081] [0,0,0,-59968]) (.assign 2 5 [129558,182093,194407,192783,185336,138409,138409] [-52535,0,0,-1624,-9071,-43684,-43684]))) (.assign 2 5 [145981,175829,194407,192783,185336,132145,132145] [-29848,0,0,-1624,-9071,-43684,-43684])) (.assign 0 4 [174704,174704,227854,227854,165951,139737] [-15670,-15670,0,0,-24423,-50637])) (.assign 4 8 [81005,81005,91390,125581,125581,125581,125581,125581,125581,125581] [-44576,-44576,-34191,0,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1383 : check table5 jZ238 jZ1382 = true := by decide

def jZ240 : Box := packedBox #[1419,1419,2211,2805,3003,3201,3597,3993,3993] #[1815,1815,2607,3003,3399,3399,3795,4216,4216]
theorem jZ241 : goRight jZ236 6 3597 = jZ240 :=
  box_congr _ _ (by decide) (by decide)

def jZ1384 : Tree := .split 2 2409 (.split 4 3201 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [196002,196002,231050,231050,191822,142933] [-18866,-18866,0,0,-23046,-71935])) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716]))) (.split 4 3201 (.split 2 2508 (.split 1 1617 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 0 3 [253506,289802,307325,229707,175226] [-38566,-17523,0,-77618,-116846])) (.assign 2 5 [153925,183773,195092,195697,175977,136512,136512] [-34215,-4367,-605,0,-19720,-51628,-51628])) (.split 5 3300 (.split 1 1617 (.split 2 2508 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 2 5 [147569,177417,195995,195995,176550,137085,137085] [-34788,-4940,0,0,-19445,-45272,-45272])) (.split 0 1617 (.split 8 4092 (.assign 2 5 [146955,181948,195995,195995,176550,150025,150025] [-39933,-4940,0,0,-19445,-36863,-36863]) (.split 5 3234 (.assign 0 4 [146979,187031,227854,227854,181365,181365] [-55722,-15670,0,0,-21336,-21336]) (.split 7 4092 (.assign 2 5 [135677,181948,195995,195995,176550,150025,125807] [-39933,-4940,0,0,-19445,-36863,-49803]) (.split 5 3267 (.split 6 3696 (.split 2 2508 (.assign 0 4 [138379,182865,229707,229707,175674,175674] [-62009,-17523,0,0,-24714,-24714]) (.assign 2 5 [149615,179463,198041,198041,181384,134152,134152] [-31855,-2007,0,0,-16657,-47318,-47318])) (.assign 4 8 [67393,72401,111879,125581,125581,125581,125581,125581,125581,125581] [-58188,-53180,-13702,0,0,0,0,0,0,0])) (.assign 4 8 [67393,76909,106368,125581,125581,125581,125581,125581,125581,125581] [-58188,-48672,-19213,0,0,0,0,0,0,0]))))) (.assign 0 4 [174704,174704,227854,227854,165951,165951] [-15670,-15670,0,0,-24423,-24423]))) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1385 : check table5 jZ240 jZ1384 = true := by decide

def jZ1380 : Tree := .split 6 3597 jZ1382 jZ1384

theorem jZ1381 : check table5 jZ236 jZ1380 = true := by
  rw [jZ1380,check,Bool.and_eq_true,jZ239,jZ241]
  exact ⟨jZ1383,jZ1385⟩

def jZ1376 : Tree := .split 5 3201 jZ1378 jZ1380

theorem jZ1377 : check table5 jZ232 jZ1376 = true := by
  rw [jZ1376,check,Bool.and_eq_true,jZ235,jZ237]
  exact ⟨jZ1379,jZ1381⟩

def jZ1372 : Tree := .split 7 3993 jZ1374 jZ1376

theorem jZ1373 : check table5 jZ228 jZ1372 = true := by
  rw [jZ1372,check,Bool.and_eq_true,jZ231,jZ233]
  exact ⟨jZ1375,jZ1377⟩

def jZ1368 : Tree := .split 3 2805 jZ1370 jZ1372

theorem jZ1369 : check table5 jZ224 jZ1368 = true := by
  rw [jZ1368,check,Bool.and_eq_true,jZ227,jZ229]
  exact ⟨jZ1371,jZ1373⟩

def jZ242 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3399,3795,3993] #[1815,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ243 : goRight jZ222 3 3003 = jZ242 :=
  box_congr _ _ (by decide) (by decide)

def jZ244 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3399,3795,3993] #[1815,1815,2409,3399,3399,3399,3795,4216,4216]
theorem jZ245 : goLeft jZ242 2 2409 = jZ244 :=
  box_congr _ _ (by decide) (by decide)

def jZ246 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3399,3795,3993] #[1815,1815,2409,3399,3399,3399,3795,3993,4216]
theorem jZ247 : goLeft jZ244 7 3993 = jZ246 :=
  box_congr _ _ (by decide) (by decide)

def jZ1390 : Tree := .split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 6 3597 (.split 2 2310 (.split 5 3201 (.assign 0 5 [182501,182501,221356,211811,211811,211811,76112] [-38855,-38855,0,-9545,-9545,-9545,-145244]) (.split 0 1716 (.assign 0 1 [387585,382936,318430] [0,-4649,-69155]) (.assign 0 5 [143626,143626,189607,190108,190108,190108,133824] [-46482,-46482,-501,0,0,0,-56284]))) (.assign 2 5 [108545,190108,190108,190108,183712,161466,109516] [-47615,0,0,0,-6396,-28642,-46644])) (.split 3 3201 (.split 5 3201 (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545]) (.split 5 3300 (.assign 0 4 [163240,163240,211811,211811,189136,189136] [-38855,-38855,0,0,-12959,-12959]) (.split 4 3201 (.assign 0 4 [182501,182501,221356,211811,211811,162922] [-38855,-38855,0,-9545,-9545,-58434]) (.split 8 4092 (.assign 2 5 [104464,186210,190108,190108,175977,162071,136486] [-64416,-605,0,0,-14131,-24744,-32394]) (.split 7 3894 (.split 2 2310 (.split 6 3696 (.split 3 3102 (.assign 0 2 [313781,313781,313781,193363] [0,0,0,-120418]) (.assign 3 9 [87896,107623,121235,146598,156645,165811,125581,125581,125581,125581,125581] [-77915,-58188,-44576,-19213,-9166,0,-40230,-40230,-40230,-40230,-40230])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])) (.assign 2 5 [105979,187542,190108,190108,175977,169241,100640] [-38739,-605,0,0,-14131,-18906,-44078])) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0])))))) (.assign 3 9 [106718,106718,106718,145693,155740,162487,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-6747,0,-39325,-39325,-39325,-39325,-39325])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1391 : check table5 jZ246 jZ1390 = true := by decide

def jZ248 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3399,3993,3993] #[1815,1815,2409,3399,3399,3399,3795,4216,4216]
theorem jZ249 : goRight jZ244 7 3993 = jZ248 :=
  box_congr _ _ (by decide) (by decide)

def jZ1392 : Tree := .split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 6 3597 (.split 0 1716 (.split 5 3201 (.assign 0 5 [182501,182501,221356,211811,211811,211811,76112] [-38855,-38855,0,-9545,-9545,-9545,-145244]) (.split 4 3201 (.assign 0 4 [182501,182501,221356,211811,211811,162922] [-38855,-38855,0,-9545,-9545,-58434]) (.split 3 3201 (.split 8 4092 (.assign 2 5 [103046,184792,190108,190108,183712,153816,153816] [-81746,0,0,0,-6396,-30976,-30976]) (.split 7 4092 (.split 1 1716 (.assign 0 1 [396000,396000,305276] [0,0,-90724]) (.split 6 3498 (.assign 0 5 [138443,165830,211811,217296,195092,195092,162292] [-71025,-51466,-5485,0,-22204,-22204,-47176]) (.split 4 3300 (.assign 0 4 [158575,178134,211811,211811,192464,166250] [-42183,-27289,0,0,-12959,-34508]) (.assign 4 8 [81005,81005,99654,123162,125581,125581,125581,125581,125581,125581] [-44576,-44576,-25927,-2419,0,0,0,0,0,0])))) (.split 1 1716 (.assign 0 1 [396000,396000,305276] [0,0,-90724]) (.split 6 3498 (.assign 0 5 [138443,165830,211811,217296,195092,195092,162292] [-71025,-51466,-5485,0,-22204,-22204,-47176]) (.split 4 3300 (.assign 0 4 [158575,178134,211811,211811,192464,166250] [-42183,-27289,0,0,-12959,-34508]) (.assign 4 8 [81005,81005,99654,125581,125581,125581,125581,125581,125581,125581] [-44576,-44576,-25927,0,0,0,0,0,0,0])))))) (.split 5 3300 (.assign 0 4 [155290,155290,206013,201004,201004,201004] [-50723,-50723,0,-5009,-5009,-5009]) (.assign 3 9 [96683,96683,110295,120680,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-42157,-31772,0,0,-29290,-29290,-29290,-29290,-29290]))))) (.assign 0 5 [143626,143626,189607,190108,190108,190108,133824] [-46482,-46482,-501,0,0,0,-56284])) (.split 3 3201 (.split 5 3201 (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545]) (.split 5 3300 (.assign 0 4 [163240,163240,211811,211811,189136,189136] [-38855,-38855,0,0,-12959,-12959]) (.split 4 3201 (.assign 0 4 [182501,182501,221356,211811,211811,162922] [-38855,-38855,0,-9545,-9545,-58434]) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])))) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1393 : check table5 jZ248 jZ1392 = true := by decide

def jZ1388 : Tree := .split 7 3993 jZ1390 jZ1392

theorem jZ1389 : check table5 jZ244 jZ1388 = true := by
  rw [jZ1388,check,Bool.and_eq_true,jZ247,jZ249]
  exact ⟨jZ1391,jZ1393⟩

def jZ250 : Box := packedBox #[1419,1419,2409,3003,3003,3003,3399,3795,3993] #[1815,1815,2607,3399,3399,3399,3795,4216,4216]
theorem jZ251 : goRight jZ242 2 2409 = jZ250 :=
  box_congr _ _ (by decide) (by decide)

def jZ1394 : Tree := .split 7 3993 (.assign 2 5 [132518,190108,190108,190108,175372,161466,121200] [-35326,0,0,0,-14736,-28642,-46644]) (.split 4 3201 (.assign 2 5 [137502,195092,195092,195092,175372,143464,143464] [-57590,0,0,0,-19720,-51628,-51628]) (.assign 2 5 [125259,182849,190108,190108,175977,144069,144069] [-58195,-605,0,0,-14131,-39385,-39385]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1395 : check table5 jZ250 jZ1394 = true := by decide

def jZ1386 : Tree := .split 2 2409 jZ1388 jZ1394

theorem jZ1387 : check table5 jZ242 jZ1386 = true := by
  rw [jZ1386,check,Bool.and_eq_true,jZ245,jZ251]
  exact ⟨jZ1389,jZ1395⟩

def jZ1366 : Tree := .split 3 3003 jZ1368 jZ1386

theorem jZ1367 : check table5 jZ222 jZ1366 = true := by
  rw [jZ1366,check,Bool.and_eq_true,jZ225,jZ243]
  exact ⟨jZ1369,jZ1387⟩

def jZ1362 : Tree := .split 4 3003 jZ1364 jZ1366

theorem jZ1363 : check table5 jZ218 jZ1362 = true := by
  rw [jZ1362,check,Bool.and_eq_true,jZ221,jZ223]
  exact ⟨jZ1365,jZ1367⟩

def jZ1310 : Tree := .split 0 1419 jZ1312 jZ1362

theorem jZ1311 : check table5 jZ166 jZ1310 = true := by
  rw [jZ1310,check,Bool.and_eq_true,jZ169,jZ219]
  exact ⟨jZ1313,jZ1363⟩

def jZ1306 : Tree := .split 5 3003 jZ1308 jZ1310

theorem jZ1307 : check table5 jZ162 jZ1306 = true := by
  rw [jZ1306,check,Bool.and_eq_true,jZ165,jZ167]
  exact ⟨jZ1309,jZ1311⟩

def jZ1302 : Tree := .split 1 1419 jZ1304 jZ1306

theorem jZ1303 : check table5 jZ158 jZ1302 = true := by
  rw [jZ1302,check,Bool.and_eq_true,jZ161,jZ163]
  exact ⟨jZ1305,jZ1307⟩

def jZ1298 : Tree := .split 8 3993 jZ1300 jZ1302

theorem jZ1299 : check table5 jZ154 jZ1298 = true := by
  rw [jZ1298,check,Bool.and_eq_true,jZ157,jZ159]
  exact ⟨jZ1301,jZ1303⟩

def jZ252 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3795,3795,3795] #[1815,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ253 : goRight jZ152 6 3795 = jZ252 :=
  box_congr _ _ (by decide) (by decide)

def jZ254 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3795,3795,3795] #[1815,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ255 : goLeft jZ252 6 3993 = jZ254 :=
  box_congr _ _ (by decide) (by decide)

def jZ256 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3795,3795,3795] #[1419,1419,2607,3399,3399,3399,3993,4216,4216]
theorem jZ257 : goLeft jZ254 1 1419 = jZ256 :=
  box_congr _ _ (by decide) (by decide)

def jZ1400 : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1401 : check table5 jZ256 jZ1400 = true := by decide

def jZ258 : Box := packedBox #[1000,1419,2211,2607,2607,2607,3795,3795,3795] #[1815,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ259 : goRight jZ254 1 1419 = jZ258 :=
  box_congr _ _ (by decide) (by decide)

def jZ260 : Box := packedBox #[1000,1419,2211,2607,2607,2607,3795,3795,3795] #[1815,1815,2607,3003,3003,3003,3993,4216,4216]
theorem jZ261 : goLeft jZ258 5 3003 = jZ260 :=
  box_congr _ _ (by decide) (by decide)

def jZ1404 : Tree := .assign 1 3 [202874,239587,227854,227854,227854] [-36713,0,-11733,-11733,-11733]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1405 : check table5 jZ260 jZ1404 = true := by decide

def jZ262 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3795,3795,3795] #[1815,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ263 : goRight jZ258 5 3003 = jZ262 :=
  box_congr _ _ (by decide) (by decide)

def jZ264 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3795,3795,3795] #[1419,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ265 : goLeft jZ262 0 1419 = jZ264 :=
  box_congr _ _ (by decide) (by decide)

def jZ266 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3795,3795,3795] #[1419,1815,2409,3399,3399,3399,3993,4216,4216]
theorem jZ267 : goLeft jZ264 2 2409 = jZ266 :=
  box_congr _ _ (by decide) (by decide)

def jZ1410 : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1411 : check table5 jZ266 jZ1410 = true := by decide

def jZ268 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3795,3795,3795] #[1419,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ269 : goRight jZ264 2 2409 = jZ268 :=
  box_congr _ _ (by decide) (by decide)

def jZ270 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3795,3795,3795] #[1419,1815,2607,3003,3003,3399,3993,4216,4216]
theorem jZ271 : goLeft jZ268 4 3003 = jZ270 :=
  box_congr _ _ (by decide) (by decide)

def jZ272 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3795,3795,3795] #[1419,1815,2607,3003,3003,3399,3993,3993,3993]
theorem jZ273 : goLeft jZ270 8 3993 = jZ272 :=
  box_congr _ _ (by decide) (by decide)

def jZ1416 : Tree := .assign 2 5 [181197,198518,198518,216523,161466,161466,161466] [-35326,-18005,-18005,0,-55057,-55057,-55057]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1417 : check table5 jZ272 jZ1416 = true := by decide

def jZ274 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3795,3795,3993] #[1419,1815,2607,3003,3003,3399,3993,4216,4216]
theorem jZ275 : goRight jZ270 8 3993 = jZ274 :=
  box_congr _ _ (by decide) (by decide)

def jZ276 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3795,3795,3993] #[1419,1815,2607,3003,3003,3399,3993,3993,4216]
theorem jZ277 : goLeft jZ274 7 3993 = jZ276 :=
  box_congr _ _ (by decide) (by decide)

def jZ1420 : Tree := .split 7 3894 (.assign 2 5 [169720,198518,198518,212703,168636,168636,114145] [-28271,-14185,-14185,0,-44067,-44067,-83846]) (.split 0 1221 (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 5 3201 (.assign 2 5 [195629,208004,208004,226009,161466,161466,127983] [-25686,-18005,-18005,0,-64543,-64543,-93332]) (.split 4 2805 (.assign 0 3 [204913,274716,279242,239899,239899] [-74329,-4526,0,-39343,-39343]) (.assign 2 5 [175064,187439,198518,209342,165364,165364,131881] [-29584,-21903,-10824,0,-43978,-43978,-72767])))) (.split 1 1617 (.split 5 3201 (.split 3 2805 (.assign 0 3 [235964,274716,279242,239899,178262] [-25873,-4526,0,-39343,-83575]) (.assign 2 5 [161733,208004,208004,214930,161466,161466,121200] [-35326,-6926,-6926,0,-53464,-53464,-75859])) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 3 [258516,274716,311429,227854,227854] [-52913,-36713,0,-83575,-83575]))) (.assign 0 3 [217640,277435,293105,227854,227854] [-75465,-15670,0,-65251,-65251])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1421 : check table5 jZ276 jZ1420 = true := by decide

def jZ278 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3795,3993,3993] #[1419,1815,2607,3003,3003,3399,3993,4216,4216]
theorem jZ279 : goRight jZ274 7 3993 = jZ278 :=
  box_congr _ _ (by decide) (by decide)

def jZ280 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3795,3993,3993] #[1419,1815,2607,2805,2805,3399,3993,4216,4216]
theorem jZ281 : goLeft jZ278 4 2805 = jZ280 :=
  box_congr _ _ (by decide) (by decide)

def jZ1424 : Tree := .assign 0 3 [204913,274716,279242,239899,239899] [-74329,-4526,0,-39343,-39343]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1425 : check table5 jZ280 jZ1424 = true := by decide

def jZ282 : Box := packedBox #[1000,1419,2409,2607,2805,3003,3795,3993,3993] #[1419,1815,2607,3003,3003,3399,3993,4216,4216]
theorem jZ283 : goRight jZ278 4 2805 = jZ282 :=
  box_congr _ _ (by decide) (by decide)

def jZ284 : Box := packedBox #[1000,1419,2409,2607,2805,3003,3795,3993,3993] #[1221,1815,2607,3003,3003,3399,3993,4216,4216]
theorem jZ285 : goLeft jZ282 0 1221 = jZ284 :=
  box_congr _ _ (by decide) (by decide)

def jZ1428 : Tree := .split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.assign 1 3 [198078,239587,227854,227854,188626] [-15670,0,-11733,-11733,-25122]) (.split 8 4092 (.assign 2 5 [163525,184927,198518,209342,165364,153397,153397] [-43305,-21903,-10824,0,-43978,-53433,-53433]) (.split 3 2805 (.split 0 1122 (.split 7 4092 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.split 6 3894 (.split 2 2508 (.assign 0 1 [456499,474021,289802] [-17522,0,-184219]) (.assign 2 5 [172552,184927,198518,206367,171202,148245,128472] [-26175,-16751,-7849,0,-35165,-53433,-70255])) (.assign 5 7 [67393,120136,123162,125581,127850,127850,127850,127850,127850] [-60457,-7714,-4688,-2269,0,0,0,0,0]))) (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.split 6 3894 (.split 5 3300 (.assign 1 3 [204433,244963,239899,227854,174076] [-8901,0,-5064,-17109,-39258]) (.assign 5 7 [81005,116415,125581,125581,127850,127850,127850,127850,127850] [-46845,-11435,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])))) (.assign 0 3 [190473,284127,277435,246591,168120] [-49590,0,-6692,-37536,-71943])) (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 7 4092 (.assign 2 5 [168670,198518,198518,209342,165364,155909,136136] [-33839,-10824,-10824,0,-43978,-53433,-66373]) (.split 6 3894 (.assign 2 5 [168670,198518,198518,206367,171202,139994,139994] [-37697,-7849,-7849,0,-35165,-66373,-66373]) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1429 : check table5 jZ284 jZ1428 = true := by decide

def jZ286 : Box := packedBox #[1221,1419,2409,2607,2805,3003,3795,3993,3993] #[1419,1815,2607,3003,3003,3399,3993,4216,4216]
theorem jZ287 : goRight jZ282 0 1221 = jZ286 :=
  box_congr _ _ (by decide) (by decide)

def jZ1430 : Tree := .split 1 1617 (.split 5 3201 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 4 [171934,202874,239587,227854,227854,158633] [-52913,-36713,0,-11733,-11733,-66214])) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 3 [258516,274716,311429,227854,227854] [-52913,-36713,0,-83575,-83575]))) (.assign 0 3 [217640,277435,293105,227854,227854] [-75465,-15670,0,-65251,-65251])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1431 : check table5 jZ286 jZ1430 = true := by decide

def jZ1426 : Tree := .split 0 1221 jZ1428 jZ1430

theorem jZ1427 : check table5 jZ282 jZ1426 = true := by
  rw [jZ1426,check,Bool.and_eq_true,jZ285,jZ287]
  exact ⟨jZ1429,jZ1431⟩

def jZ1422 : Tree := .split 4 2805 jZ1424 jZ1426

theorem jZ1423 : check table5 jZ278 jZ1422 = true := by
  rw [jZ1422,check,Bool.and_eq_true,jZ281,jZ283]
  exact ⟨jZ1425,jZ1427⟩

def jZ1418 : Tree := .split 7 3993 jZ1420 jZ1422

theorem jZ1419 : check table5 jZ274 jZ1418 = true := by
  rw [jZ1418,check,Bool.and_eq_true,jZ277,jZ279]
  exact ⟨jZ1421,jZ1423⟩

def jZ1414 : Tree := .split 8 3993 jZ1416 jZ1418

theorem jZ1415 : check table5 jZ270 jZ1414 = true := by
  rw [jZ1414,check,Bool.and_eq_true,jZ273,jZ275]
  exact ⟨jZ1417,jZ1419⟩

def jZ288 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3795,3795] #[1419,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ289 : goRight jZ268 4 3003 = jZ288 :=
  box_congr _ _ (by decide) (by decide)

def jZ290 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3795,3795] #[1419,1815,2607,3399,3399,3399,3993,3993,3993]
theorem jZ291 : goLeft jZ288 8 3993 = jZ290 :=
  box_congr _ _ (by decide) (by decide)

def jZ1434 : Tree := .assign 2 5 [154782,172103,190108,190108,161466,161466,161466] [-35326,-18005,0,0,-28642,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1435 : check table5 jZ290 jZ1434 = true := by decide

def jZ292 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3795,3993] #[1419,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ293 : goRight jZ288 8 3993 = jZ292 :=
  box_congr _ _ (by decide) (by decide)

def jZ294 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3795,3993] #[1419,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ295 : goLeft jZ292 3 3003 = jZ294 :=
  box_congr _ _ (by decide) (by decide)

def jZ296 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3795,3993] #[1419,1815,2607,3003,3399,3399,3993,4092,4092]
theorem jZ297 : goLeft jZ294 8 4092 = jZ296 :=
  box_congr _ _ (by decide) (by decide)

def jZ1440 : Tree := .split 0 1221 (.split 4 3201 (.assign 2 5 [151368,172770,195092,195092,161466,149499,149499] [-39407,-18005,0,0,-33626,-41276,-41276]) (.assign 2 5 [141068,162470,190108,190108,165364,153397,153397] [-43305,-21903,0,0,-24744,-30976,-30976])) (.split 4 3201 (.assign 2 5 [151368,172770,195092,195092,161466,149499,149499] [-39407,-18005,0,0,-33626,-41276,-41276]) (.assign 2 5 [141068,162470,190108,190108,165364,153397,153397] [-43305,-21903,0,0,-24744,-30976,-30976]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1441 : check table5 jZ296 jZ1440 = true := by decide

def jZ298 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3795,4092] #[1419,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ299 : goRight jZ294 8 4092 = jZ298 :=
  box_congr _ _ (by decide) (by decide)

def jZ300 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3795,4092] #[1419,1815,2607,3003,3399,3399,3993,3993,4216]
theorem jZ301 : goLeft jZ298 7 3993 = jZ300 :=
  box_congr _ _ (by decide) (by decide)

def jZ1444 : Tree := .split 2 2508 (.split 0 1221 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.assign 0 4 [127423,194659,229707,229707,190479,190479] [-84759,-17523,0,0,-21703,-21703])) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 4 3201 (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.assign 2 5 [141895,188166,195092,198990,165364,165364,125098] [-39224,-10824,-3898,0,-33626,-33626,-56021])) (.split 3 2805 (.assign 0 2 [272923,289802,289802,226354] [0,0,0,-46569]) (.assign 2 5 [133013,179284,190108,190108,165364,165364,125098] [-39224,-10824,0,0,-24744,-24744,-47139]))))))) (.assign 2 5 [159728,172103,190108,190108,161466,161466,127983] [-25686,-18005,0,0,-28642,-28642,-57431])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1445 : check table5 jZ300 jZ1444 = true := by decide

def jZ302 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3993,4092] #[1419,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ303 : goRight jZ298 7 3993 = jZ302 :=
  box_congr _ _ (by decide) (by decide)

def jZ304 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3993,4092] #[1419,1815,2607,3003,3201,3399,3993,4216,4216]
theorem jZ305 : goLeft jZ302 4 3201 = jZ304 :=
  box_congr _ _ (by decide) (by decide)

def jZ306 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3795,3993,4092] #[1221,1815,2607,3003,3201,3399,3993,4216,4216]
theorem jZ307 : goLeft jZ304 0 1221 = jZ306 :=
  box_congr _ _ (by decide) (by decide)

def jZ1450 : Tree := .split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.split 3 2805 (.assign 1 3 [200701,242210,239899,214465,214465] [-41509,0,-2311,-27745,-27745]) (.split 7 4092 (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.assign 2 5 [163687,193535,202266,202266,161466,152011,132238] [-29941,-6926,0,0,-40800,-48450,-61390])) (.split 1 1716 (.split 0 1122 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 0 1 [466694,488678,278179] [-21984,0,-210499])) (.assign 1 3 [204372,234315,227854,214465,214465] [-29943,0,-6461,-19850,-19850])))) (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 3 2805 (.split 5 3300 (.split 7 4092 (.split 6 3894 (.assign 2 5 [164155,176530,198852,201418,171202,148245,128472] [-26175,-16751,-2566,0,-30216,-45036,-61858]) (.assign 5 7 [67393,120136,123162,125581,127850,127850,127850,127850,127850] [-60457,-7714,-4688,-2269,0,0,0,0,0])) (.split 5 3234 (.split 0 1122 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [208383,242210,239899,214465,208214] [-29943,0,-2311,-27745,-30112])) (.split 1 1716 (.assign 0 1 [466694,488678,278179] [-21984,0,-210499]) (.assign 1 3 [208383,242210,239899,214465,208214] [-29943,0,-2311,-27745,-30112]))) (.assign 5 7 [72401,116415,125581,125581,127850,127850,127850,127850,127850] [-55449,-11435,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [81005,116415,123162,125581,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-2269,0,0,0,0,0])) (.split 6 3894 (.assign 2 5 [153925,183773,195092,197658,171202,139994,139994] [-37697,-7849,-2566,0,-26456,-51628,-51628]) (.assign 5 7 [67393,120136,123162,125581,127850,127850,127850,127850,127850] [-60457,-7714,-4688,-2269,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1451 : check table5 jZ306 jZ1450 = true := by decide

def jZ308 : Box := packedBox #[1221,1419,2409,2607,3003,3003,3795,3993,4092] #[1419,1815,2607,3003,3201,3399,3993,4216,4216]
theorem jZ309 : goRight jZ304 0 1221 = jZ308 :=
  box_congr _ _ (by decide) (by decide)

def jZ310 : Box := packedBox #[1221,1419,2409,2607,3003,3003,3795,3993,4092] #[1419,1815,2508,3003,3201,3399,3993,4216,4216]
theorem jZ311 : goLeft jZ308 2 2508 = jZ310 :=
  box_congr _ _ (by decide) (by decide)

def jZ1454 : Tree := .split 5 3201 (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 3 2805 (.assign 0 2 [280783,289802,289802,226354] [0,0,0,-54429]) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.assign 0 4 [127423,194659,229707,229707,190479,190479] [-84759,-17523,0,0,-21703,-21703])))) (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 3 2805 (.assign 0 2 [280783,289802,289802,226354] [0,0,0,-54429]) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 7 4092 (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1455 : check table5 jZ310 jZ1454 = true := by decide

def jZ312 : Box := packedBox #[1221,1419,2508,2607,3003,3003,3795,3993,4092] #[1419,1815,2607,3003,3201,3399,3993,4216,4216]
theorem jZ313 : goRight jZ308 2 2508 = jZ312 :=
  box_congr _ _ (by decide) (by decide)

def jZ314 : Box := packedBox #[1221,1419,2508,2607,3003,3003,3795,3993,4092] #[1419,1815,2607,3003,3201,3201,3993,4216,4216]
theorem jZ315 : goLeft jZ312 5 3201 = jZ314 :=
  box_congr _ _ (by decide) (by decide)

def jZ1458 : Tree := .split 5 3102 (.assign 0 4 [127340,181417,227854,227854,202513,202513] [-90790,-36713,0,0,-15617,-15617]) (.split 3 2805 (.split 1 1617 (.split 7 4092 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343])) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343]))) (.assign 1 3 [200701,242210,239899,214465,214465] [-41509,0,-2311,-27745,-27745])) (.split 7 4092 (.assign 2 5 [163687,193535,202266,204544,163744,154289,134516] [-32219,-9204,-2278,0,-40800,-48450,-61390]) (.split 1 1617 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 1 [456146,460088,274716] [-3942,0,-185372])) (.split 3 2904 (.assign 1 3 [196707,238216,234042,214465,214465] [-41509,0,-4174,-23751,-23751]) (.assign 2 5 [161099,197211,202266,204544,163744,143715,143715] [-41418,-5306,-2278,0,-40800,-58802,-58802])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1459 : check table5 jZ314 jZ1458 = true := by decide

def jZ316 : Box := packedBox #[1221,1419,2508,2607,3003,3201,3795,3993,4092] #[1419,1815,2607,3003,3201,3399,3993,4216,4216]
theorem jZ317 : goRight jZ312 5 3201 = jZ316 :=
  box_congr _ _ (by decide) (by decide)

def jZ1460 : Tree := .split 5 3300 (.split 3 2805 (.split 0 1320 (.split 1 1617 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.split 5 3234 (.split 7 4092 (.split 3 2706 (.assign 1 3 [199928,246331,245426,214465,207204] [-41509,0,-905,-31866,-34233]) (.assign 2 5 [164295,186378,201167,205065,165364,154774,135001] [-32704,-15747,-3898,0,-39701,-47351,-61998])) (.split 1 1716 (.split 6 3894 (.split 8 4158 (.assign 2 5 [164731,175583,201167,203733,171202,139588,139588] [-27603,-16751,-2566,0,-32531,-52746,-52746]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])) (.assign 1 3 [208383,242210,239899,214465,208214] [-29943,0,-2311,-27745,-30112]))) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0]))) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343])) (.split 6 3894 (.assign 2 5 [157685,187533,198852,201418,171202,139994,139994] [-37697,-7849,-2566,0,-30216,-55388,-55388]) (.assign 5 7 [67393,120136,123162,125581,127850,127850,127850,127850,127850] [-60457,-7714,-4688,-2269,0,0,0,0,0]))) (.assign 5 7 [81005,116415,123162,125581,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-2269,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1461 : check table5 jZ316 jZ1460 = true := by decide

def jZ1456 : Tree := .split 5 3201 jZ1458 jZ1460

theorem jZ1457 : check table5 jZ312 jZ1456 = true := by
  rw [jZ1456,check,Bool.and_eq_true,jZ315,jZ317]
  exact ⟨jZ1459,jZ1461⟩

def jZ1452 : Tree := .split 2 2508 jZ1454 jZ1456

theorem jZ1453 : check table5 jZ308 jZ1452 = true := by
  rw [jZ1452,check,Bool.and_eq_true,jZ311,jZ313]
  exact ⟨jZ1455,jZ1457⟩

def jZ1448 : Tree := .split 0 1221 jZ1450 jZ1452

theorem jZ1449 : check table5 jZ304 jZ1448 = true := by
  rw [jZ1448,check,Bool.and_eq_true,jZ307,jZ309]
  exact ⟨jZ1451,jZ1453⟩

def jZ318 : Box := packedBox #[1000,1419,2409,2607,3201,3201,3795,3993,4092] #[1419,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ319 : goRight jZ302 4 3201 = jZ318 :=
  box_congr _ _ (by decide) (by decide)

def jZ320 : Box := packedBox #[1000,1419,2409,2607,3201,3201,3795,3993,4092] #[1221,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ321 : goLeft jZ318 0 1221 = jZ320 :=
  box_congr _ _ (by decide) (by decide)

def jZ1464 : Tree := .split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 3 2805 (.split 7 4092 (.split 0 1122 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.split 6 3894 (.split 2 2508 (.assign 0 1 [456499,474021,289802] [-17522,0,-184219]) (.assign 2 5 [150095,162470,190108,190108,171202,148245,128472] [-26175,-16751,0,0,-18906,-30976,-47798])) (.assign 4 8 [67393,67393,120136,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-2419,0,0,0,0,0,0]))) (.split 1 1716 (.assign 0 1 [466694,488678,278179] [-21984,0,-210499]) (.split 6 3894 (.split 2 2508 (.assign 0 1 [443208,450203,289802] [-6995,0,-160401]) (.assign 2 5 [150095,162470,190108,190108,171202,148245,128472] [-26175,-16751,0,0,-18906,-30976,-47798])) (.assign 4 8 [67393,67393,120136,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-2419,0,0,0,0,0,0])))) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0])) (.split 7 4092 (.split 0 1122 (.split 2 2508 (.assign 0 1 [456499,474021,289802] [-17522,0,-184219]) (.assign 2 5 [146213,176061,190108,190108,165364,155909,136136] [-33839,-10824,0,0,-24744,-30976,-43916])) (.split 2 2508 (.assign 0 1 [443208,450203,289802] [-6995,0,-160401]) (.assign 2 5 [146213,176061,190108,190108,165364,155909,136136] [-33839,-10824,0,0,-24744,-30976,-43916]))) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1465 : check table5 jZ320 jZ1464 = true := by decide

def jZ322 : Box := packedBox #[1221,1419,2409,2607,3201,3201,3795,3993,4092] #[1419,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ323 : goRight jZ318 0 1221 = jZ322 :=
  box_congr _ _ (by decide) (by decide)

def jZ1466 : Tree := .split 7 4092 (.split 3 2805 (.split 0 1320 (.split 1 1617 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.split 2 2508 (.assign 0 2 [260595,289802,289802,215622] [-1596,0,0,-46569]) (.split 6 3894 (.assign 2 5 [150095,162470,190108,190108,171202,148245,128472] [-26175,-16751,0,0,-18906,-30976,-47798]) (.assign 4 8 [67393,67393,120136,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-2419,0,0,0,0,0,0])))) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343])) (.split 8 4158 (.assign 2 5 [135642,176061,190108,190108,165364,155909,143764] [-45817,-10824,0,0,-24744,-30976,-37695]) (.assign 4 8 [67393,67393,116415,123162,126893,126893,126893,126893,126893,126893] [-59500,-59500,-10478,-3731,0,0,0,0,0,0]))) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1467 : check table5 jZ322 jZ1466 = true := by decide

def jZ1462 : Tree := .split 0 1221 jZ1464 jZ1466

theorem jZ1463 : check table5 jZ318 jZ1462 = true := by
  rw [jZ1462,check,Bool.and_eq_true,jZ321,jZ323]
  exact ⟨jZ1465,jZ1467⟩

def jZ1446 : Tree := .split 4 3201 jZ1448 jZ1462

theorem jZ1447 : check table5 jZ302 jZ1446 = true := by
  rw [jZ1446,check,Bool.and_eq_true,jZ305,jZ319]
  exact ⟨jZ1449,jZ1463⟩

def jZ1442 : Tree := .split 7 3993 jZ1444 jZ1446

theorem jZ1443 : check table5 jZ298 jZ1442 = true := by
  rw [jZ1442,check,Bool.and_eq_true,jZ301,jZ303]
  exact ⟨jZ1445,jZ1447⟩

def jZ1438 : Tree := .split 8 4092 jZ1440 jZ1442

theorem jZ1439 : check table5 jZ294 jZ1438 = true := by
  rw [jZ1438,check,Bool.and_eq_true,jZ297,jZ299]
  exact ⟨jZ1441,jZ1443⟩

def jZ324 : Box := packedBox #[1000,1419,2409,3003,3003,3003,3795,3795,3993] #[1419,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ325 : goRight jZ292 3 3003 = jZ324 :=
  box_congr _ _ (by decide) (by decide)

def jZ1468 : Tree := .split 7 3993 (.assign 2 5 [132518,190108,190108,190108,161466,161466,121200] [-35326,0,0,0,-28642,-28642,-46644]) (.split 0 1221 (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.assign 2 5 [148941,190108,190108,190108,161466,143464,143464] [-41167,0,0,0,-28642,-46644,-46644])) (.split 2 2508 (.split 5 3201 (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 1 1716 (.assign 0 1 [436859,437208,291902] [-349,0,-145306]) (.assign 0 4 [118005,196807,226836,214551,214551,214551] [-108831,-30029,0,-12285,-12285,-12285])))) (.split 0 1320 (.assign 0 1 [430498,432094,289802] [-1596,0,-142292]) (.split 4 3201 (.split 1 1617 (.assign 0 1 [456146,457875,293282] [-1729,0,-164593]) (.split 8 4092 (.assign 2 5 [151368,195092,195092,198990,165364,157714,157714] [-47622,-3898,-3898,0,-33626,-41276,-41276]) (.split 0 1353 (.assign 0 1 [428114,426363,291553] [0,-1751,-136561]) (.assign 0 1 [420714,418218,292298] [0,-2496,-128416])))) (.split 7 4092 (.assign 2 5 [127202,184792,190108,190108,165364,157714,133496] [-47622,-3898,0,0,-24744,-30976,-41328]) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0]))))) (.assign 2 5 [148941,190108,190108,190108,161466,143464,143464] [-41167,0,0,0,-28642,-46644,-46644])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1469 : check table5 jZ324 jZ1468 = true := by decide

def jZ1436 : Tree := .split 3 3003 jZ1438 jZ1468

theorem jZ1437 : check table5 jZ292 jZ1436 = true := by
  rw [jZ1436,check,Bool.and_eq_true,jZ295,jZ325]
  exact ⟨jZ1439,jZ1469⟩

def jZ1432 : Tree := .split 8 3993 jZ1434 jZ1436

theorem jZ1433 : check table5 jZ288 jZ1432 = true := by
  rw [jZ1432,check,Bool.and_eq_true,jZ291,jZ293]
  exact ⟨jZ1435,jZ1437⟩

def jZ1412 : Tree := .split 4 3003 jZ1414 jZ1432

theorem jZ1413 : check table5 jZ268 jZ1412 = true := by
  rw [jZ1412,check,Bool.and_eq_true,jZ271,jZ289]
  exact ⟨jZ1415,jZ1433⟩

def jZ1408 : Tree := .split 2 2409 jZ1410 jZ1412

theorem jZ1409 : check table5 jZ264 jZ1408 = true := by
  rw [jZ1408,check,Bool.and_eq_true,jZ267,jZ269]
  exact ⟨jZ1411,jZ1413⟩

def jZ326 : Box := packedBox #[1419,1419,2211,2607,2607,3003,3795,3795,3795] #[1815,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ327 : goRight jZ262 0 1419 = jZ326 :=
  box_congr _ _ (by decide) (by decide)

def jZ328 : Box := packedBox #[1419,1419,2211,2607,2607,3003,3795,3795,3795] #[1815,1815,2607,3003,3003,3399,3993,4216,4216]
theorem jZ329 : goLeft jZ326 4 3003 = jZ328 :=
  box_congr _ _ (by decide) (by decide)

def jZ1472 : Tree := .assign 0 3 [274716,274716,311429,227854,227854] [-36713,-36713,0,-83575,-83575]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1473 : check table5 jZ328 jZ1472 = true := by decide

def jZ330 : Box := packedBox #[1419,1419,2211,2607,3003,3003,3795,3795,3795] #[1815,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ331 : goRight jZ326 4 3003 = jZ330 :=
  box_congr _ _ (by decide) (by decide)

def jZ332 : Box := packedBox #[1419,1419,2211,2607,3003,3003,3795,3795,3795] #[1815,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ333 : goLeft jZ330 3 3003 = jZ332 :=
  box_congr _ _ (by decide) (by decide)

def jZ334 : Box := packedBox #[1419,1419,2211,2607,3003,3003,3795,3795,3795] #[1815,1815,2607,3003,3201,3201,3993,4216,4216]
theorem jZ335 : goLeft jZ332 5 3201 = jZ334 :=
  box_congr _ _ (by decide) (by decide)

def jZ1478 : Tree := .assign 0 4 [156510,156510,227854,227854,173373,173373] [-36713,-36713,0,0,-19850,-19850]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1479 : check table5 jZ334 jZ1478 = true := by decide

def jZ336 : Box := packedBox #[1419,1419,2211,2607,3003,3201,3795,3795,3795] #[1815,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ337 : goRight jZ332 5 3201 = jZ336 :=
  box_congr _ _ (by decide) (by decide)

def jZ338 : Box := packedBox #[1419,1419,2211,2607,3003,3201,3795,3795,3795] #[1815,1815,2607,3003,3399,3399,3993,3993,3993]
theorem jZ339 : goLeft jZ336 8 3993 = jZ338 :=
  box_congr _ _ (by decide) (by decide)

def jZ1482 : Tree := .split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.assign 2 5 [126297,183182,190108,194006,165364,165364,165364] [-67709,-10824,-3898,0,-28642,-28642,-28642])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1483 : check table5 jZ338 jZ1482 = true := by decide

def jZ340 : Box := packedBox #[1419,1419,2211,2607,3003,3201,3795,3795,3993] #[1815,1815,2607,3003,3399,3399,3993,4216,4216]
theorem jZ341 : goRight jZ336 8 3993 = jZ340 :=
  box_congr _ _ (by decide) (by decide)

def jZ1484 : Tree := .split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.split 7 3993 (.split 5 3300 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [180327,180327,231050,231050,169147,169147] [-18866,-18866,0,0,-30046,-30046])) (.assign 2 5 [142798,189069,195995,199893,165364,165364,125098] [-39224,-10824,-3898,0,-34529,-34529,-56924])) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])) (.split 5 3300 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [180327,180327,231050,231050,169147,169147] [-18866,-18866,0,0,-30046,-30046])) (.split 8 4092 (.assign 2 5 [152271,187264,195995,199893,165364,155909,155909] [-45817,-10824,-3898,0,-34529,-42179,-42179]) (.split 1 1617 (.split 4 3135 (.assign 0 3 [274716,274716,311429,227854,193324] [-36713,-36713,0,-83575,-118105]) (.split 7 4092 (.split 2 2508 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 2 5 [153552,183400,195995,197006,165364,155909,136136] [-33839,-10824,-1011,0,-31642,-38315,-51255])) (.split 8 4158 (.split 6 3894 (.assign 2 5 [140960,181379,195995,196588,171202,146215,146215] [-48268,-7849,-593,0,-25386,-43013,-43013]) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.split 0 1617 (.split 4 3135 (.assign 0 4 [153851,203753,227854,227854,202433,146201] [-45822,-15670,0,0,-16990,-53472]) (.split 5 3234 (.assign 0 4 [146979,187031,227854,227854,181365,181365] [-55722,-15670,0,0,-21336,-21336]) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0]))) (.assign 0 4 [174704,174704,227854,227854,165951,165951] [-15670,-15670,0,0,-24423,-24423]))))) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1485 : check table5 jZ340 jZ1484 = true := by decide

def jZ1480 : Tree := .split 8 3993 jZ1482 jZ1484

theorem jZ1481 : check table5 jZ336 jZ1480 = true := by
  rw [jZ1480,check,Bool.and_eq_true,jZ339,jZ341]
  exact ⟨jZ1483,jZ1485⟩

def jZ1476 : Tree := .split 5 3201 jZ1478 jZ1480

theorem jZ1477 : check table5 jZ332 jZ1476 = true := by
  rw [jZ1476,check,Bool.and_eq_true,jZ335,jZ337]
  exact ⟨jZ1479,jZ1481⟩

def jZ342 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3795,3795,3795] #[1815,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ343 : goRight jZ330 3 3003 = jZ342 :=
  box_congr _ _ (by decide) (by decide)

def jZ344 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3795,3795,3795] #[1815,1815,2607,3399,3399,3399,3993,3993,3993]
theorem jZ345 : goLeft jZ342 8 3993 = jZ344 :=
  box_congr _ _ (by decide) (by decide)

def jZ1488 : Tree := .assign 2 5 [126297,190108,190108,190108,161466,161466,161466] [-63811,0,0,0,-28642,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1489 : check table5 jZ344 jZ1488 = true := by decide

def jZ346 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3795,3795,3993] #[1815,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ347 : goRight jZ342 8 3993 = jZ346 :=
  box_congr _ _ (by decide) (by decide)

def jZ348 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3795,3795,3993] #[1815,1815,2607,3399,3399,3399,3993,3993,4216]
theorem jZ349 : goLeft jZ346 7 3993 = jZ348 :=
  box_congr _ _ (by decide) (by decide)

def jZ1492 : Tree := .split 2 2409 (.split 5 3201 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545])) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 4 3201 (.assign 0 4 [182501,182501,221356,211811,211811,162922] [-38855,-38855,0,-9545,-9545,-58434]) (.split 5 3300 (.assign 0 4 [155290,155290,206013,201004,201004,201004] [-50723,-50723,0,-5009,-5009,-5009]) (.assign 4 8 [67393,81005,116415,116415,123162,123162,123162,123162,123162,123162] [-55769,-42157,-6747,-6747,0,0,0,0,0,0]))))) (.assign 2 5 [132518,190108,190108,190108,161466,161466,121200] [-35326,0,0,0,-28642,-28642,-46644])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1493 : check table5 jZ348 jZ1492 = true := by decide

def jZ350 : Box := packedBox #[1419,1419,2211,3003,3003,3003,3795,3993,3993] #[1815,1815,2607,3399,3399,3399,3993,4216,4216]
theorem jZ351 : goRight jZ346 7 3993 = jZ350 :=
  box_congr _ _ (by decide) (by decide)

def jZ1494 : Tree := .split 3 3201 (.split 5 3201 (.split 0 1617 (.split 2 2409 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 7 4092 (.assign 2 5 [144676,202266,202266,202266,161466,153816,129598] [-43724,0,0,0,-40800,-48450,-58802]) (.split 1 1617 (.split 1 1518 (.assign 0 1 [457696,457696,274716] [0,0,-182980]) (.assign 0 4 [148859,169831,226664,214465,214465,214465] [-77805,-56833,0,-12199,-12199,-12199])) (.assign 0 4 [148859,185155,226664,214465,214465,214465] [-77805,-41509,0,-12199,-12199,-12199])))) (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545])) (.split 5 3300 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 4 [163240,163240,211811,211811,189136,189136] [-38855,-38855,0,0,-12959,-12959])) (.split 7 4092 (.assign 2 5 [138405,195995,195995,199893,165364,157714,133496] [-47622,-3898,-3898,0,-34529,-42179,-52531]) (.split 1 1617 (.split 2 2508 (.assign 0 1 [424381,424381,293282] [0,0,-131099]) (.assign 2 5 [154828,195995,195995,199893,165364,147362,147362] [-45065,-3898,-3898,0,-34529,-52531,-52531])) (.split 8 4158 (.assign 2 5 [145521,195995,195995,199893,165364,152319,152319] [-54372,-3898,-3898,0,-34529,-47574,-47574]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0]))))) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0]))) (.assign 3 9 [96683,96683,96683,145705,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-6747,0,0,-29290,-29290,-29290,-29290,-29290])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1495 : check table5 jZ350 jZ1494 = true := by decide

def jZ1490 : Tree := .split 7 3993 jZ1492 jZ1494

theorem jZ1491 : check table5 jZ346 jZ1490 = true := by
  rw [jZ1490,check,Bool.and_eq_true,jZ349,jZ351]
  exact ⟨jZ1493,jZ1495⟩

def jZ1486 : Tree := .split 8 3993 jZ1488 jZ1490

theorem jZ1487 : check table5 jZ342 jZ1486 = true := by
  rw [jZ1486,check,Bool.and_eq_true,jZ345,jZ347]
  exact ⟨jZ1489,jZ1491⟩

def jZ1474 : Tree := .split 3 3003 jZ1476 jZ1486

theorem jZ1475 : check table5 jZ330 jZ1474 = true := by
  rw [jZ1474,check,Bool.and_eq_true,jZ333,jZ343]
  exact ⟨jZ1477,jZ1487⟩

def jZ1470 : Tree := .split 4 3003 jZ1472 jZ1474

theorem jZ1471 : check table5 jZ326 jZ1470 = true := by
  rw [jZ1470,check,Bool.and_eq_true,jZ329,jZ331]
  exact ⟨jZ1473,jZ1475⟩

def jZ1406 : Tree := .split 0 1419 jZ1408 jZ1470

theorem jZ1407 : check table5 jZ262 jZ1406 = true := by
  rw [jZ1406,check,Bool.and_eq_true,jZ265,jZ327]
  exact ⟨jZ1409,jZ1471⟩

def jZ1402 : Tree := .split 5 3003 jZ1404 jZ1406

theorem jZ1403 : check table5 jZ258 jZ1402 = true := by
  rw [jZ1402,check,Bool.and_eq_true,jZ261,jZ263]
  exact ⟨jZ1405,jZ1407⟩

def jZ1398 : Tree := .split 1 1419 jZ1400 jZ1402

theorem jZ1399 : check table5 jZ254 jZ1398 = true := by
  rw [jZ1398,check,Bool.and_eq_true,jZ257,jZ259]
  exact ⟨jZ1401,jZ1403⟩

def jZ352 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3993,3993,3993] #[1815,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ353 : goRight jZ252 6 3993 = jZ352 :=
  box_congr _ _ (by decide) (by decide)

def jZ354 : Box := packedBox #[1000,1000,2211,2607,2607,2607,3993,3993,3993] #[1419,1419,2607,3399,3399,3399,4216,4216,4216]
theorem jZ355 : goLeft jZ352 1 1419 = jZ354 :=
  box_congr _ _ (by decide) (by decide)

def jZ1498 : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1499 : check table5 jZ354 jZ1498 = true := by decide

def jZ356 : Box := packedBox #[1000,1419,2211,2607,2607,2607,3993,3993,3993] #[1815,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ357 : goRight jZ352 1 1419 = jZ356 :=
  box_congr _ _ (by decide) (by decide)

def jZ358 : Box := packedBox #[1000,1419,2211,2607,2607,2607,3993,3993,3993] #[1815,1815,2607,3003,3003,3003,4216,4216,4216]
theorem jZ359 : goLeft jZ356 5 3003 = jZ358 :=
  box_congr _ _ (by decide) (by decide)

def jZ1502 : Tree := .assign 1 3 [202874,239587,227854,227854,227854] [-36713,0,-11733,-11733,-11733]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1503 : check table5 jZ358 jZ1502 = true := by decide

def jZ360 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3993,3993,3993] #[1815,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ361 : goRight jZ356 5 3003 = jZ360 :=
  box_congr _ _ (by decide) (by decide)

def jZ362 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3993,3993,3993] #[1419,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ363 : goLeft jZ360 0 1419 = jZ362 :=
  box_congr _ _ (by decide) (by decide)

def jZ364 : Box := packedBox #[1000,1419,2211,2607,2607,3003,3993,3993,3993] #[1419,1815,2409,3399,3399,3399,4216,4216,4216]
theorem jZ365 : goLeft jZ362 2 2409 = jZ364 :=
  box_congr _ _ (by decide) (by decide)

def jZ1508 : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1509 : check table5 jZ364 jZ1508 = true := by decide

def jZ366 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3993,3993,3993] #[1419,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ367 : goRight jZ362 2 2409 = jZ366 :=
  box_congr _ _ (by decide) (by decide)

def jZ368 : Box := packedBox #[1000,1419,2409,2607,2607,3003,3993,3993,3993] #[1419,1815,2607,3003,3003,3399,4216,4216,4216]
theorem jZ369 : goLeft jZ366 4 3003 = jZ368 :=
  box_congr _ _ (by decide) (by decide)

def jZ1512 : Tree := .split 4 2805 (.assign 0 3 [204913,274716,279242,239899,239899] [-74329,-4526,0,-39343,-39343]) (.split 0 1221 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.assign 1 3 [198078,239587,227854,227854,188626] [-15670,0,-11733,-11733,-25122]) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0]))) (.split 1 1617 (.split 5 3201 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 4 [171934,202874,239587,227854,227854,158633] [-52913,-36713,0,-11733,-11733,-66214])) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0])) (.assign 0 3 [217640,277435,293105,227854,227854] [-75465,-15670,0,-65251,-65251])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1513 : check table5 jZ368 jZ1512 = true := by decide

def jZ370 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3993,3993,3993] #[1419,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ371 : goRight jZ366 4 3003 = jZ370 :=
  box_congr _ _ (by decide) (by decide)

def jZ372 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3993,3993,3993] #[1419,1815,2607,3201,3201,3399,4216,4216,4216]
theorem jZ373 : goLeft jZ370 4 3201 = jZ372 :=
  box_congr _ _ (by decide) (by decide)

def jZ374 : Box := packedBox #[1000,1419,2409,2607,3003,3003,3993,3993,3993] #[1419,1815,2607,2904,3201,3399,4216,4216,4216]
theorem jZ375 : goLeft jZ372 3 2904 = jZ374 :=
  box_congr _ _ (by decide) (by decide)

def jZ1518 : Tree := .split 5 3201 (.split 0 1221 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.assign 1 3 [196707,238216,234042,214465,214465] [-41509,0,-4174,-23751,-23751])) (.split 1 1617 (.split 3 2739 (.assign 0 2 [262834,274716,274716,241640] [-9901,0,0,-31095]) (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 1 [456146,460088,274716] [-3942,0,-185372]))) (.assign 1 3 [196707,238216,234042,214465,214465] [-41509,0,-4174,-23751,-23751]))) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1519 : check table5 jZ374 jZ1518 = true := by decide

def jZ376 : Box := packedBox #[1000,1419,2409,2904,3003,3003,3993,3993,3993] #[1419,1815,2607,3201,3201,3399,4216,4216,4216]
theorem jZ377 : goRight jZ372 3 2904 = jZ376 :=
  box_congr _ _ (by decide) (by decide)

def jZ378 : Box := packedBox #[1000,1419,2409,2904,3003,3003,3993,3993,3993] #[1419,1815,2607,3201,3201,3399,4092,4092,4092]
theorem jZ379 : goLeft jZ376 8 4092 = jZ378 :=
  box_congr _ _ (by decide) (by decide)

def jZ1522 : Tree := .assign 2 5 [151368,191224,195092,195092,153816,153816,153816] [-43724,-3868,0,0,-41276,-41276,-41276]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1523 : check table5 jZ378 jZ1522 = true := by decide

def jZ380 : Box := packedBox #[1000,1419,2409,2904,3003,3003,3993,3993,4092] #[1419,1815,2607,3201,3201,3399,4216,4216,4216]
theorem jZ381 : goRight jZ376 8 4092 = jZ380 :=
  box_congr _ _ (by decide) (by decide)

def jZ1524 : Tree := .split 0 1221 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 5 3201 (.split 6 4092 (.split 3 3036 (.split 7 4092 (.split 0 1122 (.split 1 1716 (.assign 0 1 [482950,520739,278179] [-37789,0,-242560]) (.assign 1 3 [203087,233030,225718,214465,214465] [-29943,0,-7312,-18565,-18565])) (.split 1 1716 (.assign 0 1 [466694,488678,278179] [-21984,0,-210499]) (.assign 1 3 [203087,233030,225718,214465,214465] [-29943,0,-7312,-18565,-18565]))) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.assign 2 5 [159645,202266,202266,202266,154912,144918,144918] [-42621,0,0,0,-47354,-57348,-57348]))) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))) (.split 5 3201 (.split 1 1617 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 1 [456146,460088,274716] [-3942,0,-185372])) (.split 6 4092 (.split 3 3036 (.split 7 4092 (.split 5 3102 (.assign 0 4 [126256,207896,227556,225718,213023,213023] [-101300,-19660,0,-1838,-14533,-14533]) (.split 8 4158 (.assign 2 5 [152402,198398,202266,205290,156840,156840,144695] [-46748,-6892,-3024,0,-48450,-48450,-54455]) (.assign 6 6 [123162,123162,126893,127850,127850,127850,127850,127850] [-4688,-4688,-957,0,0,0,0,0]))) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.split 8 4158 (.assign 2 5 [150511,202266,202266,202266,154912,149702,149702] [-51755,0,0,0,-47354,-52564,-52564]) (.assign 6 6 [123162,123162,126893,127850,127850,127850,127850,127850] [-4688,-4688,-957,0,0,0,0,0]))) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1525 : check table5 jZ380 jZ1524 = true := by decide

def jZ1520 : Tree := .split 8 4092 jZ1522 jZ1524

theorem jZ1521 : check table5 jZ376 jZ1520 = true := by
  rw [jZ1520,check,Bool.and_eq_true,jZ379,jZ381]
  exact ⟨jZ1523,jZ1525⟩

def jZ1516 : Tree := .split 3 2904 jZ1518 jZ1520

theorem jZ1517 : check table5 jZ372 jZ1516 = true := by
  rw [jZ1516,check,Bool.and_eq_true,jZ375,jZ377]
  exact ⟨jZ1519,jZ1521⟩

def jZ382 : Box := packedBox #[1000,1419,2409,2607,3201,3201,3993,3993,3993] #[1419,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ383 : goRight jZ370 4 3201 = jZ382 :=
  box_congr _ _ (by decide) (by decide)

def jZ1526 : Tree := .assign 4 8 [67393,67393,123162,123162,123162,123162,123162,123162,123162,123162] [-55769,-55769,0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1527 : check table5 jZ382 jZ1526 = true := by decide

def jZ1514 : Tree := .split 4 3201 jZ1516 jZ1526

theorem jZ1515 : check table5 jZ370 jZ1514 = true := by
  rw [jZ1514,check,Bool.and_eq_true,jZ373,jZ383]
  exact ⟨jZ1517,jZ1527⟩

def jZ1510 : Tree := .split 4 3003 jZ1512 jZ1514

theorem jZ1511 : check table5 jZ366 jZ1510 = true := by
  rw [jZ1510,check,Bool.and_eq_true,jZ369,jZ371]
  exact ⟨jZ1513,jZ1515⟩

def jZ1506 : Tree := .split 2 2409 jZ1508 jZ1510

theorem jZ1507 : check table5 jZ362 jZ1506 = true := by
  rw [jZ1506,check,Bool.and_eq_true,jZ365,jZ367]
  exact ⟨jZ1509,jZ1511⟩

def jZ384 : Box := packedBox #[1419,1419,2211,2607,2607,3003,3993,3993,3993] #[1815,1815,2607,3399,3399,3399,4216,4216,4216]
theorem jZ385 : goRight jZ360 0 1419 = jZ384 :=
  box_congr _ _ (by decide) (by decide)

def jZ1528 : Tree := .split 4 3003 (.assign 0 3 [274716,274716,311429,227854,227854] [-36713,-36713,0,-83575,-83575]) (.split 3 3003 (.split 5 3201 (.assign 0 4 [156510,156510,227854,227854,173373,173373] [-36713,-36713,0,0,-19850,-19850]) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0])) (.split 3 3201 (.split 5 3201 (.split 0 1617 (.split 2 2409 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 8 4092 (.assign 2 5 [158542,202266,202266,202266,153816,153816,153816] [-43724,0,0,0,-48450,-48450,-48450]) (.split 1 1617 (.split 1 1518 (.assign 0 1 [457696,457696,274716] [0,0,-182980]) (.assign 0 4 [148859,169831,226664,214465,214465,214465] [-77805,-56833,0,-12199,-12199,-12199])) (.assign 0 4 [148859,185155,226664,214465,214465,214465] [-77805,-41509,0,-12199,-12199,-12199])))) (.assign 0 4 [182501,182501,221356,211811,211811,211811] [-38855,-38855,0,-9545,-9545,-9545])) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0])) (.assign 3 9 [96683,96683,96683,152452,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,0,0,0,-29290,-29290,-29290,-29290,-29290])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1529 : check table5 jZ384 jZ1528 = true := by decide

def jZ1504 : Tree := .split 0 1419 jZ1506 jZ1528

theorem jZ1505 : check table5 jZ360 jZ1504 = true := by
  rw [jZ1504,check,Bool.and_eq_true,jZ363,jZ385]
  exact ⟨jZ1507,jZ1529⟩

def jZ1500 : Tree := .split 5 3003 jZ1502 jZ1504

theorem jZ1501 : check table5 jZ356 jZ1500 = true := by
  rw [jZ1500,check,Bool.and_eq_true,jZ359,jZ361]
  exact ⟨jZ1503,jZ1505⟩

def jZ1496 : Tree := .split 1 1419 jZ1498 jZ1500

theorem jZ1497 : check table5 jZ352 jZ1496 = true := by
  rw [jZ1496,check,Bool.and_eq_true,jZ355,jZ357]
  exact ⟨jZ1499,jZ1501⟩

def jZ1396 : Tree := .split 6 3993 jZ1398 jZ1496

theorem jZ1397 : check table5 jZ252 jZ1396 = true := by
  rw [jZ1396,check,Bool.and_eq_true,jZ255,jZ353]
  exact ⟨jZ1399,jZ1497⟩

def jZ1296 : Tree := .split 6 3795 jZ1298 jZ1396

theorem jZ1297 : check table5 jZ152 jZ1296 = true := by
  rw [jZ1296,check,Bool.and_eq_true,jZ155,jZ253]
  exact ⟨jZ1299,jZ1397⟩

def jZ1292 : Tree := .split 2 2211 jZ1294 jZ1296

theorem jZ1293 : check table5 jZ148 jZ1292 = true := by
  rw [jZ1292,check,Bool.and_eq_true,jZ151,jZ153]
  exact ⟨jZ1295,jZ1297⟩

def jZ386 : Box := packedBox #[1000,1815,1815,2607,2607,2607,3399,3795,3795] #[2607,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ387 : goRight jZ146 1 1815 = jZ386 :=
  box_congr _ _ (by decide) (by decide)

def jZ388 : Box := packedBox #[1000,1815,1815,2607,2607,2607,3399,3795,3795] #[2607,2607,2607,3003,3003,3003,4216,4216,4216]
theorem jZ389 : goLeft jZ386 5 3003 = jZ388 :=
  box_congr _ _ (by decide) (by decide)

def jZ1532 : Tree := .assign 1 3 [231791,231791,223956,223956,223956] [0,0,-7835,-7835,-7835]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1533 : check table5 jZ388 jZ1532 = true := by decide

def jZ390 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3795,3795] #[2607,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ391 : goRight jZ386 5 3003 = jZ390 :=
  box_congr _ _ (by decide) (by decide)

def jZ392 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3795,3795] #[1815,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ393 : goLeft jZ390 0 1815 = jZ392 :=
  box_congr _ _ (by decide) (by decide)

def jZ394 : Box := packedBox #[1000,1815,1815,2607,2607,3003,3399,3795,3795] #[1815,2607,2607,3201,3201,3201,4216,4216,4216]
theorem jZ395 : goLeft jZ392 5 3201 = jZ394 :=
  box_congr _ _ (by decide) (by decide)

def jZ1538 : Tree := .split 6 3795 (.split 0 1419 (.split 2 2211 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.assign 1 4 [208318,208318,205292,205292,205292,105046] [0,0,-3026,-3026,-3026,-103272])) (.assign 1 3 [202916,221356,211811,211811,211811] [-18440,0,-9545,-9545,-9545])) (.assign 0 4 [136660,193371,193371,193371,193371,193371] [-56711,0,0,0,0,0])) (.split 0 1419 (.split 2 2211 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.assign 1 3 [208318,208318,205292,205292,205292] [0,0,-3026,-3026,-3026])) (.assign 1 3 [202916,221356,211811,211811,211811] [-18440,0,-9545,-9545,-9545])) (.assign 0 4 [136660,193371,193371,193371,193371,193371] [-56711,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1539 : check table5 jZ394 jZ1538 = true := by decide

def jZ396 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3399,3795,3795] #[1815,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ397 : goRight jZ392 5 3201 = jZ396 :=
  box_congr _ _ (by decide) (by decide)

def jZ398 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3399,3795,3795] #[1815,2607,2607,3399,3399,3399,3795,4216,4216]
theorem jZ399 : goLeft jZ396 6 3795 = jZ398 :=
  box_congr _ _ (by decide) (by decide)

def jZ400 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3399,3795,3795] #[1815,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ401 : goLeft jZ398 1 2211 = jZ400 :=
  box_congr _ _ (by decide) (by decide)

def jZ402 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3399,3795,3795] #[1419,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ403 : goLeft jZ400 0 1419 = jZ402 :=
  box_congr _ _ (by decide) (by decide)

def jZ404 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3399,3795,3795] #[1419,2211,2211,3399,3399,3399,3795,4216,4216]
theorem jZ405 : goLeft jZ402 2 2211 = jZ404 :=
  box_congr _ _ (by decide) (by decide)

def jZ1548 : Tree := .split 4 3003 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.assign 0 3 [227208,298775,298775,223956,223956] [-71567,0,0,-74819,-74819])) (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 3 3003 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 6 [110584,110584,179385,190108,190108,164649,117074,117074] [-42414,-42414,0,0,0,-14736,-35924,-35924])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 4 [192853,192853,206928,198518,198518,136310] [-14075,-14075,0,-8410,-8410,-70618])))) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 6 [103302,103302,190108,190108,190108,175372,127797,127797] [-53137,-53137,0,0,0,-14736,-28642,-28642])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 7 3993 (.split 3 3201 (.assign 1 4 [189427,189427,200076,195092,195092,132884] [-10649,-10649,0,-4984,-4984,-67192]) (.split 6 3597 (.assign 1 5 [162676,162676,190108,190108,190108,161945,80325] [-5665,-5665,0,0,0,-6396,-88016]) (.assign 3 9 [106718,106718,106718,145693,155740,162487,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-6747,0,-39325,-39325,-39325,-39325,-39325]))) (.split 3 3201 (.assign 1 4 [189427,189427,200076,195092,195092,132884] [-10649,-10649,0,-4984,-4984,-67192]) (.split 6 3597 (.assign 1 4 [184443,184443,190108,190108,190108,161945] [-5665,-5665,0,0,0,-28163]) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290])))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1549 : check table5 jZ404 jZ1548 = true := by decide

def jZ406 : Box := packedBox #[1000,1815,2211,2607,2607,3201,3399,3795,3795] #[1419,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ407 : goRight jZ402 2 2211 = jZ406 :=
  box_congr _ _ (by decide) (by decide)

def jZ408 : Box := packedBox #[1000,1815,2211,2607,2607,3201,3399,3795,3795] #[1419,2211,2607,3003,3003,3399,3795,4216,4216]
theorem jZ409 : goLeft jZ406 4 3003 = jZ408 :=
  box_congr _ _ (by decide) (by decide)

def jZ1552 : Tree := .split 8 3993 (.assign 2 5 [152712,198518,198518,209846,175977,154789,154789] [-57134,-11328,-11328,0,-33869,-55057,-55057]) (.split 7 3993 (.split 0 1221 (.split 6 3597 (.assign 1 4 [156357,207210,216121,216121,189607,145225] [-31505,0,0,0,-17603,-42637]) (.split 1 2013 (.split 4 2805 (.assign 0 3 [199383,285470,273712,251657,251657] [-86087,0,-11758,-33813,-33813]) (.split 2 2409 (.split 3 2805 (.assign 1 3 [222895,254400,246140,231050,165196] [-7094,0,-8260,-23350,-64793]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [158641,187439,198518,202885,175977,154789,114523] [-28649,-11328,-4367,0,-26908,-43978,-72767]))) (.assign 1 4 [177066,207210,216121,216121,189607,116893] [-11847,0,0,0,-17603,-72020]))) (.assign 0 3 [196168,267735,271633,227854,227854] [-75465,-3898,0,-43779,-43779])) (.split 0 1221 (.split 6 3597 (.assign 1 4 [156357,207210,216121,216121,189607,145225] [-31505,0,0,0,-17603,-42637]) (.split 5 3300 (.assign 1 3 [215079,239587,227854,227854,180394] [-3898,0,-11733,-11733,-38583]) (.split 4 2805 (.assign 0 3 [193406,278349,267735,250513,250513] [-84943,0,-10614,-27836,-27836]) (.split 1 2013 (.split 3 2805 (.assign 1 3 [213458,244963,239899,227854,162000] [-3898,0,-5064,-17109,-55356]) (.split 7 4092 (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 2 5 [152247,198518,198518,202885,175977,149452,125234] [-39360,-4367,-4367,0,-26908,-53433,-66373])) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))) (.assign 1 4 [177066,207210,216121,216121,189607,116893] [-11847,0,0,0,-17603,-72020]))))) (.assign 0 3 [196168,267735,271633,227854,227854] [-75465,-3898,0,-43779,-43779])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1553 : check table5 jZ408 jZ1552 = true := by decide

def jZ410 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3399,3795,3795] #[1419,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ411 : goRight jZ406 4 3003 = jZ410 :=
  box_congr _ _ (by decide) (by decide)

def jZ412 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3399,3795,3795] #[1419,2211,2607,3399,3399,3399,3795,3993,3993]
theorem jZ413 : goLeft jZ410 8 3993 = jZ412 :=
  box_congr _ _ (by decide) (by decide)

def jZ1556 : Tree := .assign 2 5 [126297,172103,190108,190713,175977,154789,154789] [-57134,-11328,-605,0,-14736,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1557 : check table5 jZ412 jZ1556 = true := by decide

def jZ414 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3399,3795,3993] #[1419,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ415 : goRight jZ410 8 3993 = jZ414 :=
  box_congr _ _ (by decide) (by decide)

def jZ416 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3399,3795,3993] #[1419,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ417 : goLeft jZ414 3 3003 = jZ416 :=
  box_congr _ _ (by decide) (by decide)

def jZ418 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3399,3795,3993] #[1419,2211,2607,3003,3399,3399,3597,4216,4216]
theorem jZ419 : goLeft jZ416 6 3597 = jZ418 :=
  box_congr _ _ (by decide) (by decide)

def jZ1562 : Tree := .assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1563 : check table5 jZ418 jZ1562 = true := by decide

def jZ420 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3597,3795,3993] #[1419,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ421 : goRight jZ416 6 3597 = jZ420 :=
  box_congr _ _ (by decide) (by decide)

def jZ422 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3597,3795,3993] #[1419,2211,2607,3003,3399,3399,3795,3993,4216]
theorem jZ423 : goLeft jZ420 7 3993 = jZ422 :=
  box_congr _ _ (by decide) (by decide)

def jZ424 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3597,3795,3993] #[1419,2211,2409,3003,3399,3399,3795,3993,4216]
theorem jZ425 : goLeft jZ422 2 2409 = jZ424 :=
  box_congr _ _ (by decide) (by decide)

def jZ426 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3597,3795,3993] #[1221,2211,2409,3003,3399,3399,3795,3993,4216]
theorem jZ427 : goLeft jZ424 0 1221 = jZ426 :=
  box_congr _ _ (by decide) (by decide)

def jZ1570 : Tree := .split 1 2013 (.split 4 3201 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.split 4 3201 (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329]) (.split 4 3300 (.split 3 2805 (.assign 1 4 [173007,203151,208474,206327,194930,122216] [-17170,-5323,0,-2147,-13544,-67961]) (.split 1 2112 (.split 8 4092 (.split 2 2310 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 2 5 [131799,182532,193356,192783,176550,159480,139981] [-45629,-4940,0,-573,-16806,-27992,-37447])) (.split 2 2310 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 1 4 [163939,204176,204176,203431,193528,120814] [-15768,0,0,-745,-10648,-58893]))) (.assign 1 5 [149751,172746,209166,203431,198518,144101,96526] [-21866,-8911,0,-5735,-10648,-37556,-75091]))) (.assign 4 8 [81005,81005,106368,116415,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,-6747,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1571 : check table5 jZ426 jZ1570 = true := by decide

def jZ428 : Box := packedBox #[1221,1815,2211,2607,3003,3201,3597,3795,3993] #[1419,2211,2409,3003,3399,3399,3795,3993,4216]
theorem jZ429 : goRight jZ424 0 1221 = jZ428 :=
  box_congr _ _ (by decide) (by decide)

def jZ430 : Box := packedBox #[1221,1815,2211,2607,3003,3201,3597,3795,3993] #[1419,2013,2409,3003,3399,3399,3795,3993,4216]
theorem jZ431 : goLeft jZ428 1 2013 = jZ430 :=
  box_congr _ _ (by decide) (by decide)

def jZ432 : Box := packedBox #[1221,1815,2211,2607,3003,3201,3597,3795,3993] #[1419,2013,2409,3003,3201,3399,3795,3993,4216]
theorem jZ433 : goLeft jZ430 4 3201 = jZ432 :=
  box_congr _ _ (by decide) (by decide)

def jZ1576 : Tree := .split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 3 2805 (.assign 1 3 [225705,246140,246483,212154,181176] [-12004,-343,0,-34329,-56533]) (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [137433,188166,195092,195697,175977,158907,139408] [-45056,-4367,-605,0,-19720,-33626,-43081])) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.split 7 3894 (.split 3 2904 (.assign 1 5 [110882,188451,214778,210291,199579,151334,114413] [-61480,-6051,0,-4487,-15199,-43168,-57949]) (.assign 2 5 [116328,192836,195092,195697,175977,168520,99919] [-38018,-2140,-605,0,-19720,-26456,-54427])) (.split 2 2343 (.assign 0 1 [405455,382197,323365] [0,-23258,-82090]) (.split 6 3696 (.assign 2 5 [128894,189863,196789,195092,181707,156870,109744] [-38568,-2330,0,-1697,-15082,-35323,-57718]) (.split 3 2904 (.assign 1 3 [220141,242459,238761,213989,184237] [-11960,0,-3698,-28470,-47864]) (.assign 2 5 [124831,192064,195092,195697,175977,160578,113452] [-42276,-2140,-605,0,-19720,-33626,-53655])))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1577 : check table5 jZ432 jZ1576 = true := by decide

def jZ434 : Box := packedBox #[1221,1815,2211,2607,3201,3201,3597,3795,3993] #[1419,2013,2409,3003,3399,3399,3795,3993,4216]
theorem jZ435 : goRight jZ430 4 3201 = jZ434 :=
  box_congr _ _ (by decide) (by decide)

def jZ1578 : Tree := .split 3 2805 (.assign 0 2 [261557,293671,293671,214026] [0,0,0,-47531]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [128551,179284,190108,190108,175977,158907,139408] [-45056,-4367,0,0,-14131,-24744,-34199])) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 7 3894 (.split 5 3300 (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046]) (.split 6 3696 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [112015,182259,190108,190108,180010,163986,95385] [-33484,-633,0,0,-10098,-18906,-50114])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0]))) (.split 5 3300 (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046]) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1579 : check table5 jZ434 jZ1578 = true := by decide

def jZ1574 : Tree := .split 4 3201 jZ1576 jZ1578

theorem jZ1575 : check table5 jZ430 jZ1574 = true := by
  rw [jZ1574,check,Bool.and_eq_true,jZ433,jZ435]
  exact ⟨jZ1577,jZ1579⟩

def jZ436 : Box := packedBox #[1221,2013,2211,2607,3003,3201,3597,3795,3993] #[1419,2211,2409,3003,3399,3399,3795,3993,4216]
theorem jZ437 : goRight jZ428 1 2013 = jZ436 :=
  box_congr _ _ (by decide) (by decide)

def jZ1580 : Tree := .split 4 3201 (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329]) (.split 4 3300 (.split 3 2805 (.assign 1 4 [173007,203151,208474,206327,194930,122216] [-17170,-5323,0,-2147,-13544,-67961]) (.split 1 2112 (.split 8 4092 (.split 3 2904 (.assign 1 3 [226914,238761,242862,205105,190904] [-13144,-4101,0,-37757,-49154]) (.assign 2 5 [108552,186430,193356,192783,176550,161151,135566] [-63496,-2713,0,-573,-16806,-27992,-36482])) (.split 2 2310 (.split 7 3894 (.assign 1 5 [132312,172746,209166,203431,198518,144101,116508] [-39055,-8911,0,-5735,-10648,-37556,-54859]) (.split 5 3300 (.assign 1 4 [178296,208440,210867,203431,203431,116516] [-11470,-2427,0,-7436,-7436,-73250]) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0]))) (.assign 1 4 [163939,204176,204176,203431,193528,120814] [-15768,0,0,-745,-10648,-58893]))) (.assign 1 5 [149751,172746,209166,203431,198518,144101,96526] [-21866,-8911,0,-5735,-10648,-37556,-75091]))) (.assign 4 8 [81005,81005,106368,116415,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,-6747,0,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1581 : check table5 jZ436 jZ1580 = true := by decide

def jZ1572 : Tree := .split 1 2013 jZ1574 jZ1580

theorem jZ1573 : check table5 jZ428 jZ1572 = true := by
  rw [jZ1572,check,Bool.and_eq_true,jZ431,jZ437]
  exact ⟨jZ1575,jZ1581⟩

def jZ1568 : Tree := .split 0 1221 jZ1570 jZ1572

theorem jZ1569 : check table5 jZ424 jZ1568 = true := by
  rw [jZ1568,check,Bool.and_eq_true,jZ427,jZ429]
  exact ⟨jZ1571,jZ1573⟩

def jZ438 : Box := packedBox #[1000,1815,2409,2607,3003,3201,3597,3795,3993] #[1419,2211,2607,3003,3399,3399,3795,3993,4216]
theorem jZ439 : goRight jZ422 2 2409 = jZ438 :=
  box_congr _ _ (by decide) (by decide)

def jZ1582 : Tree := .assign 2 5 [143305,172103,190108,190713,175977,154789,114523] [-28649,-11328,-605,0,-14736,-28642,-57431]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1583 : check table5 jZ438 jZ1582 = true := by decide

def jZ1566 : Tree := .split 2 2409 jZ1568 jZ1582

theorem jZ1567 : check table5 jZ422 jZ1566 = true := by
  rw [jZ1566,check,Bool.and_eq_true,jZ425,jZ439]
  exact ⟨jZ1569,jZ1583⟩

def jZ440 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3597,3993,3993] #[1419,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ441 : goRight jZ420 7 3993 = jZ440 :=
  box_congr _ _ (by decide) (by decide)

def jZ442 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3597,3993,3993] #[1419,2211,2607,3003,3300,3300,3795,4216,4216]
theorem jZ443 : goLeft jZ440 5 3300 = jZ442 :=
  box_congr _ _ (by decide) (by decide)

def jZ444 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3597,3993,3993] #[1221,2211,2607,3003,3300,3300,3795,4216,4216]
theorem jZ445 : goLeft jZ442 0 1221 = jZ444 :=
  box_congr _ _ (by decide) (by decide)

def jZ1588 : Tree := .split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 4 3135 (.assign 1 3 [211211,235719,227854,218729,191254] [-14758,0,-7865,-16990,-34715]) (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 2 2508 (.split 8 4092 (.assign 2 5 [148407,183400,195995,196067,176550,150025,150025] [-39933,-4940,-72,0,-19517,-38315,-38315]) (.split 3 2904 (.assign 1 3 [208025,237234,236634,205705,205705] [-29209,0,-600,-31529,-31529]) (.split 7 4092 (.assign 2 5 [135728,188263,195995,196067,176550,152661,128443] [-42569,-2713,-72,0,-19517,-38315,-49854]) (.split 4 3201 (.assign 2 5 [136052,188587,198852,198924,176550,141122,141122] [-55248,-2713,-72,0,-22374,-50178,-50178]) (.split 0 1122 (.split 4 3234 (.assign 1 3 [205629,234838,229707,211649,200257] [-23761,0,-5131,-23189,-29133]) (.assign 4 8 [72401,72401,106368,125581,125581,125581,125581,125581,125581,125581] [-53180,-53180,-19213,0,0,0,0,0,0,0])) (.split 4 3234 (.assign 1 3 [205629,234838,229707,211649,200257] [-23761,0,-5131,-23189,-29133]) (.assign 4 8 [72401,72401,106368,125581,125581,125581,125581,125581,125581,125581] [-53180,-53180,-19213,0,0,0,0,0,0,0]))))))) (.assign 2 5 [149618,179466,195995,196067,176550,137085,137085] [-34788,-4940,-72,0,-19517,-47321,-47321]))))) (.assign 1 4 [178296,208440,210867,203431,203431,116516] [-11470,-2427,0,-7436,-7436,-73250])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1589 : check table5 jZ444 jZ1588 = true := by decide

def jZ446 : Box := packedBox #[1221,1815,2211,2607,3003,3201,3597,3993,3993] #[1419,2211,2607,3003,3300,3300,3795,4216,4216]
theorem jZ447 : goRight jZ442 0 1221 = jZ446 :=
  box_congr _ _ (by decide) (by decide)

def jZ1590 : Tree := .split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 4 3135 (.assign 1 3 [211211,235719,227854,218729,191254] [-14758,0,-7865,-16990,-34715]) (.split 2 2409 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046])) (.split 2 2508 (.split 8 4092 (.assign 2 5 [148407,183400,195995,196067,176550,150025,150025] [-39933,-4940,-72,0,-19517,-38315,-38315]) (.split 3 2904 (.assign 1 3 [208025,237234,236634,205705,205705] [-29209,0,-600,-31529,-31529]) (.split 7 4092 (.assign 2 5 [135728,188263,195995,196067,176550,152661,128443] [-42569,-2713,-72,0,-19517,-38315,-49854]) (.split 4 3201 (.assign 2 5 [136052,188587,198852,198924,176550,141122,141122] [-55248,-2713,-72,0,-22374,-50178,-50178]) (.split 6 3696 (.assign 2 5 [131146,183681,195995,195995,181110,138664,138664] [-52790,-255,0,0,-14885,-45272,-45272]) (.split 7 4158 (.assign 2 5 [132659,185194,195995,195995,176550,146656,134583] [-48709,-2713,0,0,-19445,-41251,-46785]) (.assign 4 8 [67393,67393,111879,126893,126893,126893,126893,126893,126893,126893] [-59500,-59500,-15014,0,0,0,0,0,0,0]))))))) (.assign 2 5 [149618,179466,195995,196067,176550,137085,137085] [-34788,-4940,-72,0,-19517,-47321,-47321]))))) (.assign 1 4 [178296,208440,210867,203431,203431,116516] [-11470,-2427,0,-7436,-7436,-73250])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1591 : check table5 jZ446 jZ1590 = true := by decide

def jZ1586 : Tree := .split 0 1221 jZ1588 jZ1590

theorem jZ1587 : check table5 jZ442 jZ1586 = true := by
  rw [jZ1586,check,Bool.and_eq_true,jZ445,jZ447]
  exact ⟨jZ1589,jZ1591⟩

def jZ448 : Box := packedBox #[1000,1815,2211,2607,3003,3300,3597,3993,3993] #[1419,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ449 : goRight jZ440 5 3300 = jZ448 :=
  box_congr _ _ (by decide) (by decide)

def jZ450 : Box := packedBox #[1000,1815,2211,2607,3003,3300,3597,3993,3993] #[1221,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ451 : goLeft jZ448 0 1221 = jZ450 :=
  box_congr _ _ (by decide) (by decide)

def jZ1594 : Tree := .split 4 3201 (.split 3 2805 (.split 1 2013 (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 8 4092 (.assign 2 5 [151368,172770,195092,195697,175977,142822,142822] [-32730,-11328,-605,0,-19720,-41276,-41276]) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0]))) (.assign 1 4 [176525,206669,212154,212154,189950,117236] [-12190,-343,0,0,-17062,-71479])) (.split 1 2013 (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 7 4092 (.assign 2 5 [140090,186361,195092,195697,175977,149452,125234] [-39360,-4367,-605,0,-19720,-41276,-54216]) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))) (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329]))) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1595 : check table5 jZ450 jZ1594 = true := by decide

def jZ452 : Box := packedBox #[1221,1815,2211,2607,3003,3300,3597,3993,3993] #[1419,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ453 : goRight jZ448 0 1221 = jZ452 :=
  box_congr _ _ (by decide) (by decide)

def jZ1596 : Tree := .split 4 3201 (.split 3 2805 (.split 1 2013 (.split 2 2409 (.assign 0 2 [261557,293671,293671,214026] [0,0,0,-47531]) (.split 8 4092 (.assign 2 5 [151368,172770,195092,195697,175977,142822,142822] [-32730,-11328,-605,0,-19720,-41276,-41276]) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0]))) (.assign 1 4 [176525,206669,212154,212154,189950,117236] [-12190,-343,0,0,-17062,-71479])) (.split 1 2013 (.split 2 2409 (.split 7 4092 (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [135628,186361,195092,195697,175977,149452,149452] [-55100,-4367,-605,0,-19720,-41276,-41276])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0])) (.split 7 4092 (.assign 2 5 [140090,186361,195092,195697,175977,149452,125234] [-39360,-4367,-605,0,-19720,-41276,-54216]) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))) (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329]))) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1597 : check table5 jZ452 jZ1596 = true := by decide

def jZ1592 : Tree := .split 0 1221 jZ1594 jZ1596

theorem jZ1593 : check table5 jZ448 jZ1592 = true := by
  rw [jZ1592,check,Bool.and_eq_true,jZ451,jZ453]
  exact ⟨jZ1595,jZ1597⟩

def jZ1584 : Tree := .split 5 3300 jZ1586 jZ1592

theorem jZ1585 : check table5 jZ440 jZ1584 = true := by
  rw [jZ1584,check,Bool.and_eq_true,jZ443,jZ449]
  exact ⟨jZ1587,jZ1593⟩

def jZ1564 : Tree := .split 7 3993 jZ1566 jZ1584

theorem jZ1565 : check table5 jZ420 jZ1564 = true := by
  rw [jZ1564,check,Bool.and_eq_true,jZ423,jZ441]
  exact ⟨jZ1567,jZ1585⟩

def jZ1560 : Tree := .split 6 3597 jZ1562 jZ1564

theorem jZ1561 : check table5 jZ416 jZ1560 = true := by
  rw [jZ1560,check,Bool.and_eq_true,jZ419,jZ421]
  exact ⟨jZ1563,jZ1565⟩

def jZ454 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3795,3993] #[1419,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ455 : goRight jZ414 3 3003 = jZ454 :=
  box_congr _ _ (by decide) (by decide)

def jZ456 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3795,3993] #[1419,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ457 : goLeft jZ454 2 2409 = jZ456 :=
  box_congr _ _ (by decide) (by decide)

def jZ458 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3795,3993] #[1419,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ459 : goLeft jZ456 7 3993 = jZ458 :=
  box_congr _ _ (by decide) (by decide)

def jZ460 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3795,3993] #[1419,2211,2409,3399,3399,3399,3795,3993,4092]
theorem jZ461 : goLeft jZ458 8 4092 = jZ460 :=
  box_congr _ _ (by decide) (by decide)

def jZ1604 : Tree := .assign 2 5 [108362,190108,190108,190713,175977,162071,136486] [-64416,-605,-605,0,-14736,-28642,-36292]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1605 : check table5 jZ460 jZ1604 = true := by decide

def jZ462 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3795,4092] #[1419,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ463 : goRight jZ458 8 4092 = jZ462 :=
  box_congr _ _ (by decide) (by decide)

def jZ464 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3795,4092] #[1221,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ465 : goLeft jZ462 0 1221 = jZ464 :=
  box_congr _ _ (by decide) (by decide)

def jZ466 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3795,4092] #[1221,2211,2310,3399,3399,3399,3795,3993,4216]
theorem jZ467 : goLeft jZ464 2 2310 = jZ466 :=
  box_congr _ _ (by decide) (by decide)

def jZ1610 : Tree := .split 6 3597 (.split 1 2013 (.assign 0 1 [426270,398318,331240] [0,-27952,-95030]) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034])) (.split 1 2013 (.assign 0 1 [426270,398318,331240] [0,-27952,-95030]) (.split 4 3201 (.split 1 2112 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 1 5 [139089,162084,202266,202266,195092,140675,93100] [-18440,-5485,0,0,-7174,-26894,-64429])) (.split 1 2112 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 1 4 [176652,189607,190108,190108,190108,127900] [-5665,-501,0,0,0,-54417]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1611 : check table5 jZ466 jZ1610 = true := by decide

def jZ468 : Box := packedBox #[1000,1815,2310,3003,3003,3201,3399,3795,4092] #[1221,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ469 : goRight jZ464 2 2310 = jZ468 :=
  box_congr _ _ (by decide) (by decide)

def jZ1612 : Tree := .split 6 3597 (.assign 2 5 [108545,190108,190108,190108,183712,161466,109516] [-47615,0,0,0,-6396,-28642,-46644]) (.split 3 3201 (.split 4 3201 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 1 4 [160465,200702,202266,202266,193528,120814] [-15768,0,0,0,-7174,-55419])) (.split 4 3300 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 1 2112 (.split 0 1122 (.split 2 2343 (.split 7 3894 (.assign 1 5 [118023,171072,201161,198852,195092,146847,119254] [-41801,-1564,0,-2309,-6069,-25789,-40570]) (.split 5 3300 (.assign 1 4 [171388,211625,206667,203810,203810,116895] [-11849,0,-4958,-7815,-7815,-66342]) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0]))) (.assign 2 5 [117170,189458,193356,192783,176550,162644,115518] [-44342,-1178,0,-573,-16806,-27992,-45994])) (.split 2 2343 (.split 7 3894 (.assign 1 5 [118023,171072,201161,198852,195092,146847,119254] [-41801,-1564,0,-2309,-6069,-25789,-40570]) (.split 5 3300 (.assign 1 4 [171388,211625,206667,203810,203810,116895] [-11849,0,-4958,-7815,-7815,-66342]) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0]))) (.assign 2 5 [117170,189458,193356,192783,176550,162644,115518] [-44342,-1178,0,-573,-16806,-27992,-45994]))) (.assign 1 5 [131881,171072,201161,198852,195092,146847,99272] [-24612,-1564,0,-2309,-6069,-25789,-57221]))) (.assign 4 8 [81005,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-9166,0,0,0,0,0,0]))) (.assign 3 9 [106718,106718,106718,145693,155740,164906,125581,125581,125581,125581,125581] [-58188,-58188,-58188,-19213,-9166,0,-39325,-39325,-39325,-39325,-39325]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1613 : check table5 jZ468 jZ1612 = true := by decide

def jZ1608 : Tree := .split 2 2310 jZ1610 jZ1612

theorem jZ1609 : check table5 jZ464 jZ1608 = true := by
  rw [jZ1608,check,Bool.and_eq_true,jZ467,jZ469]
  exact ⟨jZ1611,jZ1613⟩

def jZ470 : Box := packedBox #[1221,1815,2211,3003,3003,3201,3399,3795,4092] #[1419,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ471 : goRight jZ462 0 1221 = jZ470 :=
  box_congr _ _ (by decide) (by decide)

def jZ1614 : Tree := .split 1 2013 (.split 6 3597 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 4 [157058,189607,190108,190108,190108,152960] [-20936,-501,0,0,0,-25034])) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.split 4 3201 (.split 2 2343 (.assign 0 1 [405455,382197,323365] [0,-23258,-82090]) (.assign 2 5 [122804,195092,195092,195697,175977,162071,114945] [-43769,-605,-605,0,-19720,-33626,-51628])) (.split 4 3300 (.split 3 3135 (.split 2 2343 (.assign 0 1 [405455,382197,323365] [0,-23258,-82090]) (.assign 2 5 [117170,189458,193356,192783,176550,162644,115518] [-44342,-1178,0,-573,-16806,-27992,-45994])) (.split 5 3300 (.assign 2 5 [108211,194984,195995,195995,176550,164425,112475] [-50574,-72,0,0,-19445,-30631,-46310]) (.assign 3 9 [94622,106718,120330,145693,155740,164906,125581,125581,125581,125581,125581] [-70284,-58188,-44576,-19213,-9166,0,-39325,-39325,-39325,-39325,-39325]))) (.assign 4 8 [81005,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-9166,0,0,0,0,0,0]))))) (.split 6 3597 (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034]) (.split 5 3300 (.assign 1 4 [175869,206013,201004,201004,201004,114089] [-9043,0,-5009,-5009,-5009,-70823]) (.split 4 3201 (.split 6 3696 (.assign 1 4 [173139,196781,202266,202266,189607,138778] [-11847,0,0,0,-7174,-46208]) (.split 7 3894 (.assign 1 5 [121650,162084,202266,202266,195092,140675,113082] [-35629,-5485,0,0,-7174,-26894,-44197]) (.assign 5 7 [81005,111879,120136,125581,127850,127850,127850,127850,127850] [-46845,-15971,-7714,-2269,0,0,0,0,0]))) (.split 6 3696 (.assign 1 4 [165965,189607,190108,190108,190108,139279] [-12348,-501,0,0,0,-39034]) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1615 : check table5 jZ470 jZ1614 = true := by decide

def jZ1606 : Tree := .split 0 1221 jZ1608 jZ1614

theorem jZ1607 : check table5 jZ462 jZ1606 = true := by
  rw [jZ1606,check,Bool.and_eq_true,jZ465,jZ471]
  exact ⟨jZ1609,jZ1615⟩

def jZ1602 : Tree := .split 8 4092 jZ1604 jZ1606

theorem jZ1603 : check table5 jZ458 jZ1602 = true := by
  rw [jZ1602,check,Bool.and_eq_true,jZ461,jZ463]
  exact ⟨jZ1605,jZ1607⟩

def jZ472 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3993,3993] #[1419,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ473 : goRight jZ456 7 3993 = jZ472 :=
  box_congr _ _ (by decide) (by decide)

def jZ474 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3399,3993,3993] #[1419,2211,2409,3399,3399,3399,3597,4216,4216]
theorem jZ475 : goLeft jZ472 6 3597 = jZ474 :=
  box_congr _ _ (by decide) (by decide)

def jZ1618 : Tree := .split 0 1221 (.split 1 2013 (.split 4 3201 (.assign 1 4 [145928,196781,202266,202266,189607,145225] [-31505,0,0,0,-7174,-32208]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034])) (.split 1 2013 (.split 4 3201 (.assign 1 4 [145928,196781,202266,202266,189607,145225] [-31505,0,0,0,-7174,-32208]) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 4 [157058,189607,190108,190108,190108,152960] [-20936,-501,0,0,0,-25034]))) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1619 : check table5 jZ474 jZ1618 = true := by decide

def jZ476 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3597,3993,3993] #[1419,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ477 : goRight jZ472 6 3597 = jZ476 :=
  box_congr _ _ (by decide) (by decide)

def jZ478 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3597,3993,3993] #[1221,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ479 : goLeft jZ476 0 1221 = jZ478 :=
  box_congr _ _ (by decide) (by decide)

def jZ1622 : Tree := .split 3 3201 (.split 4 3201 (.split 1 2013 (.split 8 4092 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.split 8 4092 (.split 3 3102 (.split 0 1122 (.split 3 3036 (.assign 1 4 [171524,201668,207153,207153,189607,116893] [-11847,0,0,0,-12061,-66478]) (.assign 2 5 [112250,195092,195092,195325,175977,155145,155145] [-83075,-233,-233,0,-19348,-40180,-40180])) (.split 3 3036 (.assign 1 4 [171524,201668,207153,207153,189607,116893] [-11847,0,0,0,-12061,-66478]) (.assign 2 5 [112250,195092,195092,195325,175977,155145,155145] [-83075,-233,-233,0,-19348,-40180,-40180]))) (.assign 2 5 [110640,195410,195410,195092,176295,156840,156840] [-84770,0,0,-318,-19115,-38570,-38570])) (.split 5 3300 (.assign 1 4 [176426,206570,204418,204418,201004,114089] [-9043,0,-2152,-2152,-5566,-71380]) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])))) (.split 4 3300 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 5 3300 (.assign 1 4 [175869,206013,203861,201004,201004,114089] [-9043,0,-2152,-5009,-5009,-70823]) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 4 8 [81005,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1623 : check table5 jZ478 jZ1622 = true := by decide

def jZ480 : Box := packedBox #[1221,1815,2211,3003,3003,3201,3597,3993,3993] #[1419,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ481 : goRight jZ476 0 1221 = jZ480 :=
  box_congr _ _ (by decide) (by decide)

def jZ482 : Box := packedBox #[1221,1815,2211,3003,3003,3201,3597,3993,3993] #[1419,2211,2409,3201,3399,3399,3795,4216,4216]
theorem jZ483 : goLeft jZ480 3 3201 = jZ482 :=
  box_congr _ _ (by decide) (by decide)

def jZ484 : Box := packedBox #[1221,1815,2211,3003,3003,3201,3597,3993,3993] #[1419,2211,2409,3201,3201,3399,3795,4216,4216]
theorem jZ485 : goLeft jZ482 4 3201 = jZ484 :=
  box_congr _ _ (by decide) (by decide)

def jZ1628 : Tree := .split 1 2013 (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [135628,195092,195092,195697,175977,154421,154421] [-60069,-605,-605,0,-19720,-41276,-41276])) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 7 4092 (.split 5 3300 (.split 6 3696 (.assign 1 4 [165198,206570,204418,204418,201004,124984] [-15783,0,-2152,-2152,-5566,-55997]) (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.assign 1 3 [208017,221356,211811,211811,197447] [-9782,0,-9545,-9545,-20352]))) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])) (.split 5 3300 (.split 6 3696 (.assign 1 4 [165198,206570,204418,204418,201004,124984] [-15783,0,-2152,-2152,-5566,-55997]) (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.assign 1 3 [208017,221356,211811,211811,197447] [-9782,0,-9545,-9545,-20352]))) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))))) (.split 8 4092 (.split 3 3102 (.split 6 3696 (.assign 2 5 [115043,196789,196789,195092,181707,153816,153816] [-81746,0,0,-1697,-15082,-42973,-42973]) (.split 5 3300 (.assign 2 5 [117106,198852,198852,200030,176550,154994,154994] [-82924,-1178,-1178,0,-23480,-45036,-45036]) (.assign 5 7 [81005,111879,123162,123162,127850,127850,127850,127850,127850] [-46845,-15971,-4688,-4688,0,0,0,0,0]))) (.assign 2 5 [110640,195410,195410,195092,176295,156840,156840] [-84770,0,0,-318,-19115,-38570,-38570])) (.split 5 3300 (.assign 1 4 [176426,206570,204418,204418,201004,114089] [-9043,0,-2152,-2152,-5566,-71380]) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1629 : check table5 jZ484 jZ1628 = true := by decide

def jZ486 : Box := packedBox #[1221,1815,2211,3003,3201,3201,3597,3993,3993] #[1419,2211,2409,3201,3399,3399,3795,4216,4216]
theorem jZ487 : goRight jZ482 4 3201 = jZ486 :=
  box_congr _ _ (by decide) (by decide)

def jZ1630 : Tree := .split 4 3300 (.split 1 2013 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [128576,188040,193356,192783,176550,154994,154994] [-60642,-1178,0,-573,-16806,-34224,-34224])) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.split 7 4092 (.split 2 2343 (.assign 0 1 [405455,382197,323365] [0,-23258,-82090]) (.split 6 3696 (.assign 2 5 [116279,188567,193883,192783,181110,153816,124859] [-53683,0,0,-1100,-12773,-34751,-45103]) (.split 5 3300 (.split 3 3102 (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.assign 1 3 [209316,226187,222988,204536,204536] [-16871,0,-3199,-21651,-21651])) (.assign 2 5 [117361,193703,195995,195995,176550,157095,128138] [-56962,-255,0,0,-19445,-36863,-46185])) (.assign 4 8 [67393,81005,111879,123162,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-2419,0,0,0,0,0,0])))) (.split 6 3696 (.assign 1 4 [150086,199597,199597,198852,193528,133557] [-24356,0,0,-745,-6069,-40885]) (.split 5 3300 (.split 5 3234 (.assign 1 3 [207698,222794,213583,210378,210378] [-15096,0,-9211,-12416,-12416]) (.assign 4 8 [67393,72401,111879,125581,125581,125581,125581,125581,125581,125581] [-58188,-53180,-13702,0,0,0,0,0,0,0])) (.assign 4 8 [67393,81005,111879,125581,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,0,0,0,0,0,0,0]))))))) (.split 5 3300 (.assign 1 4 [175869,206013,203861,201004,201004,114089] [-9043,0,-2152,-5009,-5009,-70823]) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 4 8 [81005,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,0,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1631 : check table5 jZ486 jZ1630 = true := by decide

def jZ1626 : Tree := .split 4 3201 jZ1628 jZ1630

theorem jZ1627 : check table5 jZ482 jZ1626 = true := by
  rw [jZ1626,check,Bool.and_eq_true,jZ485,jZ487]
  exact ⟨jZ1629,jZ1631⟩

def jZ488 : Box := packedBox #[1221,1815,2211,3201,3201,3201,3597,3993,3993] #[1419,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ489 : goRight jZ480 3 3201 = jZ488 :=
  box_congr _ _ (by decide) (by decide)

def jZ1632 : Tree := .assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1633 : check table5 jZ488 jZ1632 = true := by decide

def jZ1624 : Tree := .split 3 3201 jZ1626 jZ1632

theorem jZ1625 : check table5 jZ480 jZ1624 = true := by
  rw [jZ1624,check,Bool.and_eq_true,jZ483,jZ489]
  exact ⟨jZ1627,jZ1633⟩

def jZ1620 : Tree := .split 0 1221 jZ1622 jZ1624

theorem jZ1621 : check table5 jZ476 jZ1620 = true := by
  rw [jZ1620,check,Bool.and_eq_true,jZ479,jZ481]
  exact ⟨jZ1623,jZ1625⟩

def jZ1616 : Tree := .split 6 3597 jZ1618 jZ1620

theorem jZ1617 : check table5 jZ472 jZ1616 = true := by
  rw [jZ1616,check,Bool.and_eq_true,jZ475,jZ477]
  exact ⟨jZ1619,jZ1621⟩

def jZ1600 : Tree := .split 7 3993 jZ1602 jZ1616

theorem jZ1601 : check table5 jZ456 jZ1600 = true := by
  rw [jZ1600,check,Bool.and_eq_true,jZ459,jZ473]
  exact ⟨jZ1603,jZ1617⟩

def jZ490 : Box := packedBox #[1000,1815,2409,3003,3003,3201,3399,3795,3993] #[1419,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ491 : goRight jZ454 2 2409 = jZ490 :=
  box_congr _ _ (by decide) (by decide)

def jZ1634 : Tree := .assign 2 5 [132518,190108,190108,190713,175977,144069,144069] [-58195,-605,-605,0,-14736,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1635 : check table5 jZ490 jZ1634 = true := by decide

def jZ1598 : Tree := .split 2 2409 jZ1600 jZ1634

theorem jZ1599 : check table5 jZ454 jZ1598 = true := by
  rw [jZ1598,check,Bool.and_eq_true,jZ457,jZ491]
  exact ⟨jZ1601,jZ1635⟩

def jZ1558 : Tree := .split 3 3003 jZ1560 jZ1598

theorem jZ1559 : check table5 jZ414 jZ1558 = true := by
  rw [jZ1558,check,Bool.and_eq_true,jZ417,jZ455]
  exact ⟨jZ1561,jZ1599⟩

def jZ1554 : Tree := .split 8 3993 jZ1556 jZ1558

theorem jZ1555 : check table5 jZ410 jZ1554 = true := by
  rw [jZ1554,check,Bool.and_eq_true,jZ413,jZ415]
  exact ⟨jZ1557,jZ1559⟩

def jZ1550 : Tree := .split 4 3003 jZ1552 jZ1554

theorem jZ1551 : check table5 jZ406 jZ1550 = true := by
  rw [jZ1550,check,Bool.and_eq_true,jZ409,jZ411]
  exact ⟨jZ1553,jZ1555⟩

def jZ1546 : Tree := .split 2 2211 jZ1548 jZ1550

theorem jZ1547 : check table5 jZ402 jZ1546 = true := by
  rw [jZ1546,check,Bool.and_eq_true,jZ405,jZ407]
  exact ⟨jZ1549,jZ1551⟩

def jZ492 : Box := packedBox #[1419,1815,1815,2607,2607,3201,3399,3795,3795] #[1815,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ493 : goRight jZ400 0 1419 = jZ492 :=
  box_congr _ _ (by decide) (by decide)

def jZ494 : Box := packedBox #[1419,1815,1815,2607,2607,3201,3399,3795,3795] #[1815,2211,2607,3003,3003,3399,3795,4216,4216]
theorem jZ495 : goLeft jZ492 4 3003 = jZ494 :=
  box_congr _ _ (by decide) (by decide)

def jZ1638 : Tree := .assign 0 3 [234920,267735,267735,223956,223956] [-32815,0,0,-43779,-43779]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1639 : check table5 jZ494 jZ1638 = true := by decide

def jZ496 : Box := packedBox #[1419,1815,1815,2607,3003,3201,3399,3795,3795] #[1815,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ497 : goRight jZ492 4 3003 = jZ496 :=
  box_congr _ _ (by decide) (by decide)

def jZ498 : Box := packedBox #[1419,1815,1815,2607,3003,3201,3399,3795,3795] #[1815,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ499 : goLeft jZ496 3 3003 = jZ498 :=
  box_congr _ _ (by decide) (by decide)

def jZ500 : Box := packedBox #[1419,1815,1815,2607,3003,3201,3399,3795,3795] #[1617,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ501 : goLeft jZ498 0 1617 = jZ500 :=
  box_congr _ _ (by decide) (by decide)

def jZ502 : Box := packedBox #[1419,1815,1815,2607,3003,3201,3399,3795,3795] #[1617,2211,2211,3003,3399,3399,3795,4216,4216]
theorem jZ503 : goLeft jZ500 2 2211 = jZ502 :=
  box_congr _ _ (by decide) (by decide)

def jZ1646 : Tree := .split 0 1518 (.split 8 3993 (.split 3 2805 (.assign 0 2 [283635,298775,298775,235373] [0,0,0,-48262]) (.split 6 3597 (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.assign 1 4 [186170,186170,206928,198518,198518,166466] [-20758,-20758,0,-8410,-8410,-40462])) (.split 4 3201 (.assign 0 3 [242064,298775,298775,223956,169475] [-32815,0,0,-74819,-105404]) (.split 2 2013 (.assign 0 2 [298134,330949,330949,191141] [0,0,0,-106993]) (.split 2 2112 (.assign 0 2 [281184,313999,313999,191141] [0,0,0,-90043]) (.assign 2 5 [99404,179284,190108,190108,175977,158907,158907] [-84247,-4367,0,0,-14131,-24744,-24744])))))) (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.split 7 3993 (.split 1 2112 (.assign 0 1 [394396,358068,342197] [0,-36328,-52199]) (.assign 1 4 [192853,192853,206928,198518,198518,136310] [-14075,-14075,0,-8410,-8410,-70618])) (.split 1 2112 (.assign 0 1 [394396,358068,342197] [0,-36328,-52199]) (.assign 1 4 [192853,192853,206928,198518,198518,136310] [-14075,-14075,0,-8410,-8410,-70618]))))) (.assign 0 2 [277977,298775,298775,203158] [0,0,0,-74819])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1647 : check table5 jZ502 jZ1646 = true := by decide

def jZ504 : Box := packedBox #[1419,1815,2211,2607,3003,3201,3399,3795,3795] #[1617,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ505 : goRight jZ500 2 2211 = jZ504 :=
  box_congr _ _ (by decide) (by decide)

def jZ506 : Box := packedBox #[1419,1815,2211,2607,3003,3201,3399,3795,3795] #[1617,2211,2607,3003,3399,3399,3597,4216,4216]
theorem jZ507 : goLeft jZ504 6 3597 = jZ506 :=
  box_congr _ _ (by decide) (by decide)

def jZ1650 : Tree := .assign 1 4 [147164,198017,206928,198518,198518,154136] [-40416,-8911,0,-8410,-8410,-33444]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1651 : check table5 jZ506 jZ1650 = true := by decide

def jZ508 : Box := packedBox #[1419,1815,2211,2607,3003,3201,3597,3795,3795] #[1617,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ509 : goRight jZ504 6 3597 = jZ508 :=
  box_congr _ _ (by decide) (by decide)

def jZ510 : Box := packedBox #[1419,1815,2211,2607,3003,3201,3597,3795,3795] #[1617,2211,2607,3003,3399,3399,3795,3993,3993]
theorem jZ511 : goLeft jZ508 8 3993 = jZ510 :=
  box_congr _ _ (by decide) (by decide)

def jZ1654 : Tree := .assign 2 5 [126297,172103,190108,190713,175977,154789,154789] [-57134,-11328,-605,0,-14736,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1655 : check table5 jZ510 jZ1654 = true := by decide

def jZ512 : Box := packedBox #[1419,1815,2211,2607,3003,3201,3597,3795,3993] #[1617,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ513 : goRight jZ508 8 3993 = jZ512 :=
  box_congr _ _ (by decide) (by decide)

def jZ514 : Box := packedBox #[1419,1815,2211,2607,3003,3201,3597,3795,3993] #[1617,2211,2607,3003,3300,3300,3795,4216,4216]
theorem jZ515 : goLeft jZ512 5 3300 = jZ514 :=
  box_congr _ _ (by decide) (by decide)

def jZ1658 : Tree := .assign 0 4 [127229,203346,227854,227854,180394,180394] [-80015,-3898,0,0,-26850,-26850]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1659 : check table5 jZ514 jZ1658 = true := by decide

def jZ516 : Box := packedBox #[1419,1815,2211,2607,3003,3300,3597,3795,3993] #[1617,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ517 : goRight jZ512 5 3300 = jZ516 :=
  box_congr _ _ (by decide) (by decide)

def jZ518 : Box := packedBox #[1419,1815,2211,2607,3003,3300,3597,3795,3993] #[1617,2211,2607,3003,3399,3399,3795,3993,4216]
theorem jZ519 : goLeft jZ516 7 3993 = jZ518 :=
  box_congr _ _ (by decide) (by decide)

def jZ1662 : Tree := .split 2 2409 (.split 4 3201 (.assign 0 3 [227083,283794,290888,231050,176569] [-39909,-7094,0,-59838,-90423]) (.split 3 2805 (.assign 0 2 [273027,283794,283794,235373] [0,0,0,-37654]) (.split 1 2013 (.split 3 2904 (.assign 0 2 [269657,293671,293671,214081] [0,0,0,-55576]) (.split 8 4092 (.assign 2 5 [105304,183182,190108,190108,175977,160578,134993] [-62923,-2140,0,0,-14131,-24744,-33234]) (.split 4 3300 (.split 7 3894 (.split 4 3234 (.split 6 3696 (.split 1 1914 (.assign 0 3 [235768,298013,305107,231050,165552] [-39909,-7094,0,-74057,-110125]) (.assign 1 4 [160389,201761,206518,206518,189607,129636] [-20435,0,0,0,-12154,-51188])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])) (.assign 4 8 [72401,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-53180,-44576,-19213,-9166,0,0,0,0,0,0])) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0])) (.assign 4 8 [81005,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-9166,0,0,0,0,0,0])))) (.split 6 3696 (.assign 1 4 [174375,198017,206928,198518,198518,147689] [-20758,-8911,0,-8410,-8410,-47444]) (.split 8 4092 (.split 7 3894 (.assign 1 5 [130074,170508,206928,198518,198518,144101,116508] [-39055,-8911,0,-8410,-8410,-35318,-52621]) (.assign 4 8 [67393,81005,111879,120136,123162,123162,123162,123162,123162,123162] [-55769,-42157,-11283,-3026,0,0,0,0,0,0])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])))))) (.assign 2 5 [143305,172103,190108,190713,175977,154789,114523] [-28649,-11328,-605,0,-14736,-28642,-57431])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1663 : check table5 jZ518 jZ1662 = true := by decide

def jZ520 : Box := packedBox #[1419,1815,2211,2607,3003,3300,3597,3993,3993] #[1617,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ521 : goRight jZ516 7 3993 = jZ520 :=
  box_congr _ _ (by decide) (by decide)

def jZ1664 : Tree := .split 3 2805 (.assign 0 2 [263209,267735,267735,235373] [0,0,0,-27836]) (.split 4 3201 (.split 1 2013 (.split 2 2409 (.assign 0 3 [236960,293671,300765,231050,176569] [-39909,-7094,0,-69715,-100300]) (.split 7 4092 (.assign 2 5 [140090,186361,195092,195697,175977,149452,125234] [-39360,-4367,-605,0,-19720,-41276,-54216]) (.assign 5 7 [81005,106368,125581,125581,127850,127850,127850,127850,127850] [-46845,-21482,-2269,-2269,0,0,0,0,0]))) (.assign 1 4 [172375,202519,208004,208004,189607,116893] [-11847,0,0,0,-12912,-67329])) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1665 : check table5 jZ520 jZ1664 = true := by decide

def jZ1660 : Tree := .split 7 3993 jZ1662 jZ1664

theorem jZ1661 : check table5 jZ516 jZ1660 = true := by
  rw [jZ1660,check,Bool.and_eq_true,jZ519,jZ521]
  exact ⟨jZ1663,jZ1665⟩

def jZ1656 : Tree := .split 5 3300 jZ1658 jZ1660

theorem jZ1657 : check table5 jZ512 jZ1656 = true := by
  rw [jZ1656,check,Bool.and_eq_true,jZ515,jZ517]
  exact ⟨jZ1659,jZ1661⟩

def jZ1652 : Tree := .split 8 3993 jZ1654 jZ1656

theorem jZ1653 : check table5 jZ508 jZ1652 = true := by
  rw [jZ1652,check,Bool.and_eq_true,jZ511,jZ513]
  exact ⟨jZ1655,jZ1657⟩

def jZ1648 : Tree := .split 6 3597 jZ1650 jZ1652

theorem jZ1649 : check table5 jZ504 jZ1648 = true := by
  rw [jZ1648,check,Bool.and_eq_true,jZ507,jZ509]
  exact ⟨jZ1651,jZ1653⟩

def jZ1644 : Tree := .split 2 2211 jZ1646 jZ1648

theorem jZ1645 : check table5 jZ500 jZ1644 = true := by
  rw [jZ1644,check,Bool.and_eq_true,jZ503,jZ505]
  exact ⟨jZ1647,jZ1649⟩

def jZ522 : Box := packedBox #[1617,1815,1815,2607,3003,3201,3399,3795,3795] #[1815,2211,2607,3003,3399,3399,3795,4216,4216]
theorem jZ523 : goRight jZ498 0 1617 = jZ522 :=
  box_congr _ _ (by decide) (by decide)

def jZ1666 : Tree := .assign 0 4 [189921,223956,223956,223956,158102,158102] [-34035,0,0,0,-65854,-65854]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1667 : check table5 jZ522 jZ1666 = true := by decide

def jZ1642 : Tree := .split 0 1617 jZ1644 jZ1666

theorem jZ1643 : check table5 jZ498 jZ1642 = true := by
  rw [jZ1642,check,Bool.and_eq_true,jZ501,jZ523]
  exact ⟨jZ1645,jZ1667⟩

def jZ524 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3399,3795,3795] #[1815,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ525 : goRight jZ496 3 3003 = jZ524 :=
  box_congr _ _ (by decide) (by decide)

def jZ526 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3399,3795,3795] #[1815,2211,2607,3399,3399,3399,3795,3993,3993]
theorem jZ527 : goLeft jZ524 8 3993 = jZ526 :=
  box_congr _ _ (by decide) (by decide)

def jZ1670 : Tree := .split 2 2211 (.split 2 2013 (.assign 0 1 [366175,348562,348562] [0,-17613,-17613]) (.split 6 3597 (.assign 3 4 [179814,179814,183712,183712,161466,161466] [0,0,0,0,-18348,-18348]) (.split 3 3201 (.split 4 3201 (.split 4 3102 (.assign 0 3 [255467,298775,307582,217915,217915] [-52115,-8807,0,-89667,-89667]) (.assign 3 4 [172881,175159,175977,175977,163744,163744] [-2278,0,0,0,-11415,-11415])) (.assign 3 4 [172881,176779,176779,175977,165364,165364] [-3898,0,0,-802,-11415,-11415])) (.assign 3 9 [112126,112126,112126,151101,161148,161148,116415,116415,116415,116415,116415] [-49022,-49022,-49022,-10047,0,0,-44733,-44733,-44733,-44733,-44733])))) (.assign 2 5 [126297,190108,190108,190713,175977,162071,162071] [-64416,-605,-605,0,-14736,-28642,-28642])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1671 : check table5 jZ526 jZ1670 = true := by decide

def jZ528 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3399,3795,3993] #[1815,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ529 : goRight jZ524 8 3993 = jZ528 :=
  box_congr _ _ (by decide) (by decide)

def jZ530 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3399,3795,3993] #[1815,2211,2211,3399,3399,3399,3795,4216,4216]
theorem jZ531 : goLeft jZ528 2 2211 = jZ530 :=
  box_congr _ _ (by decide) (by decide)

def jZ532 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3399,3795,3993] #[1815,2013,2013,3399,3399,3399,3795,4216,4216]
theorem jZ533 : goLeft jZ530 2 2013 = jZ532 :=
  box_congr _ _ (by decide) (by decide)

def jZ1676 : Tree := .assign 0 1 [366175,348562,348562] [0,-17613,-17613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1677 : check table5 jZ532 jZ1676 = true := by decide

def jZ534 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3399,3795,3993] #[1815,2211,2211,3399,3399,3399,3795,4216,4216]
theorem jZ535 : goRight jZ530 2 2013 = jZ534 :=
  box_congr _ _ (by decide) (by decide)

def jZ536 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3399,3795,3993] #[1815,2211,2211,3399,3399,3399,3795,3993,4216]
theorem jZ537 : goLeft jZ534 7 3993 = jZ536 :=
  box_congr _ _ (by decide) (by decide)

def jZ538 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3399,3795,3993] #[1815,2112,2112,3399,3399,3399,3795,3993,4216]
theorem jZ539 : goLeft jZ536 2 2112 = jZ538 :=
  box_congr _ _ (by decide) (by decide)

def jZ1682 : Tree := .split 6 3597 (.split 1 1947 (.assign 0 1 [366205,356195,337070] [0,-10010,-29135]) (.assign 1 4 [169055,177760,190108,190108,190108,154834] [-17831,-12348,0,0,0,-32052])) (.split 0 1617 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.split 4 3201 (.assign 0 4 [162362,196397,208318,205292,205292,156403] [-32336,-11921,0,-3026,-3026,-38295]) (.split 5 3300 (.assign 0 4 [150281,176496,191961,191961,191961,191961] [-41680,-15465,0,0,0,0]) (.split 3 3201 (.split 1 1947 (.assign 0 2 [306645,327060,327060,172956] [0,0,0,-133689]) (.assign 0 4 [151599,199809,205292,205292,175540,175540] [-51473,-3263,0,0,-27532,-27532])) (.assign 3 9 [106718,106718,120330,145693,155740,162487,123162,123162,123162,123162,123162] [-55769,-55769,-42157,-16794,-6747,0,-39325,-39325,-39325,-39325,-39325])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1683 : check table5 jZ538 jZ1682 = true := by decide

def jZ540 : Box := packedBox #[1419,1815,2112,3003,3003,3201,3399,3795,3993] #[1815,2211,2211,3399,3399,3399,3795,3993,4216]
theorem jZ541 : goRight jZ536 2 2112 = jZ540 :=
  box_congr _ _ (by decide) (by decide)

def jZ542 : Box := packedBox #[1419,1815,2112,3003,3003,3201,3399,3795,3993] #[1815,2211,2211,3399,3399,3399,3597,3993,4216]
theorem jZ543 : goLeft jZ540 6 3597 = jZ542 :=
  box_congr _ _ (by decide) (by decide)

def jZ1686 : Tree := .split 1 2013 (.split 4 3201 (.assign 1 4 [149057,191617,202266,202266,184443,140061] [-26341,0,0,0,-7174,-35337]) (.split 1 1914 (.assign 0 1 [366258,360008,325490] [0,-6250,-40768]) (.assign 1 4 [160187,184443,190108,190108,190108,152960] [-20936,-5665,0,0,0,-28163]))) (.assign 1 4 [173871,184443,190108,190108,190108,158056] [-12348,-5665,0,0,0,-28163])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1687 : check table5 jZ542 jZ1686 = true := by decide

def jZ544 : Box := packedBox #[1419,1815,2112,3003,3003,3201,3597,3795,3993] #[1815,2211,2211,3399,3399,3399,3795,3993,4216]
theorem jZ545 : goRight jZ540 6 3597 = jZ544 :=
  box_congr _ _ (by decide) (by decide)

def jZ1688 : Tree := .split 3 3201 (.split 4 3201 (.split 5 3300 (.assign 0 4 [124092,200209,215942,209104,209104,172823] [-72444,-15733,0,-6838,-6838,-23713]) (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [166174,200209,215942,209104,209104,160215] [-36148,-15733,0,-6838,-6838,-42107])) (.split 1 2112 (.split 0 1617 (.split 0 1518 (.assign 0 1 [394396,358068,342197] [0,-36328,-52199]) (.assign 0 4 [129960,212130,215942,209104,209104,147062] [-51472,-3812,0,-6838,-6838,-34370])) (.assign 0 4 [158437,212130,215942,209104,209104,160215] [-36148,-3812,0,-6838,-6838,-34370])) (.assign 1 4 [191617,191617,202266,202266,184443,122235] [0,0,0,0,-7174,-69382])))) (.split 4 3300 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [154440,188475,209104,209104,192229,166015] [-41948,-15733,0,0,-11979,-30373])) (.split 5 3300 (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979]) (.split 0 1617 (.split 6 3696 (.assign 1 4 [177200,190512,198852,198852,186170,135341] [-8410,-1727,0,0,-6069,-50269]) (.split 8 4092 (.split 7 3894 (.assign 3 4 [174542,179858,179858,175977,171202,156382] [-2566,0,0,-3881,-8656,-20726]) (.assign 4 8 [67393,81005,111879,120136,123162,123162,123162,123162,123162,123162] [-55769,-42157,-11283,-3026,0,0,0,0,0,0])) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0]))) (.assign 0 4 [150247,203940,209104,209104,195773,169559] [-45492,-3812,0,0,-11979,-26180])))) (.assign 4 8 [81005,81005,106368,116415,123162,123162,123162,123162,123162,123162] [-42157,-42157,-16794,-6747,0,0,0,0,0,0]))) (.assign 3 9 [106718,106718,106718,145693,155740,162487,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-6747,0,-39325,-39325,-39325,-39325,-39325])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1689 : check table5 jZ544 jZ1688 = true := by decide

def jZ1684 : Tree := .split 6 3597 jZ1686 jZ1688

theorem jZ1685 : check table5 jZ540 jZ1684 = true := by
  rw [jZ1684,check,Bool.and_eq_true,jZ543,jZ545]
  exact ⟨jZ1687,jZ1689⟩

def jZ1680 : Tree := .split 2 2112 jZ1682 jZ1684

theorem jZ1681 : check table5 jZ536 jZ1680 = true := by
  rw [jZ1680,check,Bool.and_eq_true,jZ539,jZ541]
  exact ⟨jZ1683,jZ1685⟩

def jZ546 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3399,3993,3993] #[1815,2211,2211,3399,3399,3399,3795,4216,4216]
theorem jZ547 : goRight jZ534 7 3993 = jZ546 :=
  box_congr _ _ (by decide) (by decide)

def jZ548 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3399,3993,3993] #[1815,2211,2211,3399,3399,3399,3597,4216,4216]
theorem jZ549 : goLeft jZ546 6 3597 = jZ548 :=
  box_congr _ _ (by decide) (by decide)

def jZ1692 : Tree := .split 4 3201 (.split 2 2112 (.split 0 1617 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 5 [112197,188660,208318,205292,205292,170023,83213] [-45956,-11921,0,-3026,-3026,-30558,-74940])) (.assign 1 4 [149057,191617,202266,202266,184443,140061] [-26341,0,0,0,-7174,-35337])) (.split 1 2013 (.split 3 3201 (.split 1 1914 (.assign 0 1 [366258,360008,325490] [0,-6250,-40768]) (.assign 1 4 [169060,182744,200076,195092,195092,157944] [-25920,-17332,0,-4984,-4984,-37036])) (.split 5 3300 (.assign 1 4 [159973,191961,195995,195995,195995,133219] [-19499,-4034,0,0,0,-46253]) (.assign 3 9 [96683,96683,110295,120680,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-42157,-31772,0,0,-29290,-29290,-29290,-29290,-29290]))) (.assign 1 4 [177760,177760,190108,190108,190108,158056] [-12348,-12348,0,0,0,-32052]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1693 : check table5 jZ548 jZ1692 = true := by decide

def jZ550 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3597,3993,3993] #[1815,2211,2211,3399,3399,3399,3795,4216,4216]
theorem jZ551 : goRight jZ546 6 3597 = jZ550 :=
  box_congr _ _ (by decide) (by decide)

def jZ1694 : Tree := .split 4 3201 (.split 0 1617 (.split 1 2013 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 5 3300 (.assign 0 4 [116736,208318,208318,205292,205292,169011] [-68632,0,0,-3026,-3026,-16357]) (.split 8 4092 (.split 6 3696 (.assign 1 4 [184934,184934,202266,202266,177760,126931] [0,0,0,0,-7174,-58003]) (.assign 5 7 [81005,111879,123162,123162,127850,127850,127850,127850,127850] [-46845,-15971,-4688,-4688,0,0,0,0,0])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])))) (.assign 0 4 [162362,196397,208318,205292,205292,156403] [-32336,-11921,0,-3026,-3026,-38295])) (.split 3 3201 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 8 4092 (.split 0 1716 (.assign 0 1 [375886,357157,331423] [0,-18729,-44463]) (.assign 0 4 [171158,185634,205292,205292,170023,170023] [-26397,-11921,0,0,-27532,-27532])) (.split 0 1716 (.assign 0 1 [375886,357157,331423] [0,-18729,-44463]) (.assign 0 4 [171158,185634,205292,205292,170023,170023] [-26397,-11921,0,0,-27532,-27532])))) (.split 5 3300 (.split 0 1617 (.split 2 2112 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979])) (.assign 0 4 [163612,205292,205292,205292,191961,191961] [-41680,0,0,0,-13331,-13331])) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1695 : check table5 jZ550 jZ1694 = true := by decide

def jZ1690 : Tree := .split 6 3597 jZ1692 jZ1694

theorem jZ1691 : check table5 jZ546 jZ1690 = true := by
  rw [jZ1690,check,Bool.and_eq_true,jZ549,jZ551]
  exact ⟨jZ1693,jZ1695⟩

def jZ1678 : Tree := .split 7 3993 jZ1680 jZ1690

theorem jZ1679 : check table5 jZ534 jZ1678 = true := by
  rw [jZ1678,check,Bool.and_eq_true,jZ537,jZ547]
  exact ⟨jZ1681,jZ1691⟩

def jZ1674 : Tree := .split 2 2013 jZ1676 jZ1678

theorem jZ1675 : check table5 jZ530 jZ1674 = true := by
  rw [jZ1674,check,Bool.and_eq_true,jZ533,jZ535]
  exact ⟨jZ1677,jZ1679⟩

def jZ552 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3399,3795,3993] #[1815,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ553 : goRight jZ528 2 2211 = jZ552 :=
  box_congr _ _ (by decide) (by decide)

def jZ554 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3399,3795,3993] #[1815,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ555 : goLeft jZ552 2 2409 = jZ554 :=
  box_congr _ _ (by decide) (by decide)

def jZ556 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3399,3795,3993] #[1815,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ557 : goLeft jZ554 7 3993 = jZ556 :=
  box_congr _ _ (by decide) (by decide)

def jZ558 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3399,3795,3993] #[1815,2211,2409,3399,3399,3399,3795,3993,4092]
theorem jZ559 : goLeft jZ556 8 4092 = jZ558 :=
  box_congr _ _ (by decide) (by decide)

def jZ1702 : Tree := .assign 2 5 [108362,190108,190108,190713,175977,162071,136486] [-64416,-605,-605,0,-14736,-28642,-36292]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1703 : check table5 jZ558 jZ1702 = true := by decide

def jZ560 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3399,3795,4092] #[1815,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ561 : goRight jZ556 8 4092 = jZ560 :=
  box_congr _ _ (by decide) (by decide)

def jZ562 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3399,3795,4092] #[1815,2211,2409,3399,3399,3399,3597,3993,4216]
theorem jZ563 : goLeft jZ560 6 3597 = jZ562 :=
  box_congr _ _ (by decide) (by decide)

def jZ1706 : Tree := .split 1 2013 (.split 4 3201 (.assign 1 4 [145928,196781,202266,202266,189607,145225] [-31505,0,0,0,-7174,-32208]) (.split 1 1914 (.split 3 3201 (.split 2 2310 (.split 0 1617 (.assign 0 1 [393888,379996,322613] [0,-13892,-71275]) (.split 0 1716 (.split 7 3894 (.split 3 3102 (.assign 0 4 [156570,190605,222110,222110,171104,171104] [-47037,-13002,0,0,-32503,-32503]) (.assign 3 4 [181472,184677,184677,183712,171202,148502] [-984,0,0,-965,-13475,-33954])) (.split 0 1650 (.assign 0 1 [389221,376668,321274] [0,-12553,-67947]) (.assign 0 5 [126432,180306,211811,217296,195092,195092,123625] [-63779,-36990,-5485,0,-22204,-22204,-66586]))) (.assign 0 5 [153928,180306,211811,217296,195092,195092,138808] [-51466,-36990,-5485,0,-22204,-22204,-66586]))) (.assign 2 5 [104647,186210,190108,190108,183712,161466,109516] [-47615,0,0,0,-6396,-24744,-42746])) (.split 5 3300 (.assign 1 4 [155160,206013,201004,201004,201004,138228] [-24508,0,-5009,-5009,-5009,-41440]) (.assign 3 9 [106718,106718,120330,130715,155740,164906,125581,125581,125581,125581,125581] [-58188,-58188,-44576,-34191,-9166,0,-39325,-39325,-39325,-39325,-39325]))) (.assign 1 4 [157058,189607,190108,190108,190108,152960] [-20936,-501,0,0,0,-25034]))) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1707 : check table5 jZ562 jZ1706 = true := by decide

def jZ564 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3597,3795,4092] #[1815,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ565 : goRight jZ560 6 3597 = jZ564 :=
  box_congr _ _ (by decide) (by decide)

def jZ566 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3597,3795,4092] #[1815,2211,2409,3201,3399,3399,3795,3993,4216]
theorem jZ567 : goLeft jZ564 3 3201 = jZ566 :=
  box_congr _ _ (by decide) (by decide)

def jZ568 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3597,3795,4092] #[1815,2211,2409,3201,3201,3399,3795,3993,4216]
theorem jZ569 : goLeft jZ566 4 3201 = jZ568 :=
  box_congr _ _ (by decide) (by decide)

def jZ1712 : Tree := .split 5 3300 (.assign 0 4 [126799,202916,221356,211811,211811,175530] [-75151,-18440,0,-9545,-9545,-26420]) (.split 1 2013 (.split 0 1617 (.split 7 3894 (.split 2 2310 (.split 6 3696 (.split 0 1518 (.assign 0 1 [396941,373968,326261] [0,-22973,-70680]) (.assign 0 4 [140404,202916,221356,211811,211811,149769] [-54179,-18440,0,-9545,-9545,-44814])) (.split 0 1518 (.assign 0 1 [396941,373968,326261] [0,-22973,-70680]) (.assign 0 4 [140404,202916,221356,211811,211811,149769] [-54179,-18440,0,-9545,-9545,-44814]))) (.assign 2 5 [113529,195092,195092,195697,175977,169241,100640] [-38739,-605,-605,0,-19720,-26456,-51628])) (.split 0 1518 (.split 6 3696 (.split 2 2310 (.assign 0 1 [396941,373968,326261] [0,-22973,-70680]) (.assign 2 5 [115226,196789,196789,195092,181707,161466,109516] [-47615,0,0,-1697,-15082,-35323,-53325])) (.assign 5 7 [81005,111879,120136,125581,127850,127850,127850,127850,127850] [-46845,-15971,-7714,-2269,0,0,0,0,0])) (.assign 0 4 [140404,202916,221356,211811,211811,149769] [-54179,-18440,0,-9545,-9545,-44814]))) (.assign 0 4 [168881,202916,221356,211811,211811,162922] [-38855,-18440,0,-9545,-9545,-44814])) (.split 6 3696 (.assign 1 4 [173139,196781,202266,202266,189607,138778] [-11847,0,0,0,-7174,-46208]) (.split 0 1617 (.split 7 3894 (.assign 1 5 [121650,162084,202266,202266,195092,140675,113082] [-35629,-5485,0,0,-7174,-26894,-44197]) (.assign 5 7 [81005,111879,120136,125581,127850,127850,127850,127850,127850] [-46845,-15971,-7714,-2269,0,0,0,0,0])) (.assign 0 4 [161144,214837,221356,211811,211811,162922] [-38855,-6519,0,-9545,-9545,-37077]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1713 : check table5 jZ568 jZ1712 = true := by decide

def jZ570 : Box := packedBox #[1419,1815,2211,3003,3201,3201,3597,3795,4092] #[1815,2211,2409,3201,3399,3399,3795,3993,4216]
theorem jZ571 : goRight jZ566 4 3201 = jZ570 :=
  box_congr _ _ (by decide) (by decide)

def jZ572 : Box := packedBox #[1419,1815,2211,3003,3201,3201,3597,3795,4092] #[1815,2211,2409,3201,3300,3399,3795,3993,4216]
theorem jZ573 : goLeft jZ570 4 3300 = jZ572 :=
  box_congr _ _ (by decide) (by decide)

def jZ574 : Box := packedBox #[1419,1815,2211,3003,3201,3201,3597,3795,4092] #[1815,2013,2409,3201,3300,3399,3795,3993,4216]
theorem jZ575 : goLeft jZ572 1 2013 = jZ574 :=
  box_congr _ _ (by decide) (by decide)

def jZ1718 : Tree := .split 0 1617 (.split 7 3894 (.split 2 2310 (.split 6 3696 (.split 1 1914 (.assign 0 1 [393888,379996,322613] [0,-13892,-71275]) (.split 5 3300 (.assign 1 4 [164641,206013,203861,201004,201004,124984] [-15783,0,-2152,-5009,-5009,-55440]) (.split 3 3102 (.assign 1 4 [156789,198161,201337,201337,189940,129969] [-20768,-333,0,0,-8554,-47588]) (.assign 3 9 [87896,107623,121235,146598,156645,165811,125581,125581,125581,125581,125581] [-77915,-58188,-44576,-19213,-9166,0,-40230,-40230,-40230,-40230,-40230])))) (.split 0 1518 (.assign 0 1 [396941,373968,326261] [0,-22973,-70680]) (.split 5 3300 (.assign 0 4 [142996,189455,211811,211811,194936,194936] [-64899,-18440,0,0,-12959,-12959]) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])))) (.assign 2 5 [109227,190790,193356,192783,176550,169814,101213] [-39312,-1178,0,-573,-16806,-22154,-47326])) (.split 5 3300 (.split 6 3696 (.split 4 3234 (.assign 0 4 [122415,198532,216972,211811,206328,181064] [-80685,-18440,0,-5161,-10644,-22036]) (.split 3 3102 (.split 4 3267 (.assign 0 4 [125556,201673,222110,222110,195269,181983] [-81604,-13002,0,0,-19406,-25177]) (.assign 4 8 [76909,76909,106368,120136,125581,125581,125581,125581,125581,125581] [-48672,-48672,-19213,-5445,0,0,0,0,0,0])) (.split 8 4158 (.assign 3 9 [84830,109565,109565,143532,157300,162745,125581,125581,125581,125581,125581] [-77915,-53180,-53180,-19213,-5445,0,-37164,-37164,-37164,-37164,-37164]) (.assign 3 9 [83270,108005,108005,141972,155740,162497,126893,126893,126893,126893,126893] [-79227,-54492,-54492,-20525,-6757,0,-35604,-35604,-35604,-35604,-35604])))) (.split 4 3234 (.assign 0 4 [122415,198532,216972,211811,206328,181064] [-80685,-18440,0,-5161,-10644,-22036]) (.assign 4 8 [72401,72401,111879,120136,125581,125581,125581,125581,125581,125581] [-53180,-53180,-13702,-5445,0,0,0,0,0,0]))) (.assign 4 8 [67393,81005,106368,120136,125581,125581,125581,125581,125581,125581] [-58188,-44576,-19213,-5445,0,0,0,0,0,0]))) (.assign 0 4 [155420,189455,211811,211811,194936,168722] [-44655,-18440,0,0,-12959,-31353])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1719 : check table5 jZ574 jZ1718 = true := by decide

def jZ576 : Box := packedBox #[1419,2013,2211,3003,3201,3201,3597,3795,4092] #[1815,2211,2409,3201,3300,3399,3795,3993,4216]
theorem jZ577 : goRight jZ572 1 2013 = jZ576 :=
  box_congr _ _ (by decide) (by decide)

def jZ1720 : Tree := .split 5 3300 (.assign 0 4 [113338,204920,211811,211811,198480,198480] [-98101,-6519,0,0,-12959,-12959]) (.split 0 1617 (.split 6 3696 (.assign 1 4 [172034,195676,198852,198852,189607,138778] [-11847,0,0,0,-6069,-45103]) (.assign 4 8 [67393,81005,111879,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-13702,-9166,0,0,0,0,0,0])) (.assign 0 4 [151227,204920,211811,211811,198480,172266] [-48199,-6519,0,0,-12959,-27160]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1721 : check table5 jZ576 jZ1720 = true := by decide

def jZ1716 : Tree := .split 1 2013 jZ1718 jZ1720

theorem jZ1717 : check table5 jZ572 jZ1716 = true := by
  rw [jZ1716,check,Bool.and_eq_true,jZ575,jZ577]
  exact ⟨jZ1719,jZ1721⟩

def jZ578 : Box := packedBox #[1419,1815,2211,3003,3300,3300,3597,3795,4092] #[1815,2211,2409,3201,3399,3399,3795,3993,4216]
theorem jZ579 : goRight jZ570 4 3300 = jZ578 :=
  box_congr _ _ (by decide) (by decide)

def jZ1722 : Tree := .assign 4 8 [81005,81005,106368,116415,125581,125581,125581,125581,125581,125581] [-44576,-44576,-19213,-9166,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1723 : check table5 jZ578 jZ1722 = true := by decide

def jZ1714 : Tree := .split 4 3300 jZ1716 jZ1722

theorem jZ1715 : check table5 jZ570 jZ1714 = true := by
  rw [jZ1714,check,Bool.and_eq_true,jZ573,jZ579]
  exact ⟨jZ1717,jZ1723⟩

def jZ1710 : Tree := .split 4 3201 jZ1712 jZ1714

theorem jZ1711 : check table5 jZ566 jZ1710 = true := by
  rw [jZ1710,check,Bool.and_eq_true,jZ569,jZ571]
  exact ⟨jZ1713,jZ1715⟩

def jZ580 : Box := packedBox #[1419,1815,2211,3201,3201,3201,3597,3795,4092] #[1815,2211,2409,3399,3399,3399,3795,3993,4216]
theorem jZ581 : goRight jZ564 3 3201 = jZ580 :=
  box_congr _ _ (by decide) (by decide)

def jZ1724 : Tree := .assign 3 9 [106718,106718,106718,145693,155740,164906,125581,125581,125581,125581,125581] [-58188,-58188,-58188,-19213,-9166,0,-39325,-39325,-39325,-39325,-39325]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1725 : check table5 jZ580 jZ1724 = true := by decide

def jZ1708 : Tree := .split 3 3201 jZ1710 jZ1724

theorem jZ1709 : check table5 jZ564 jZ1708 = true := by
  rw [jZ1708,check,Bool.and_eq_true,jZ567,jZ581]
  exact ⟨jZ1711,jZ1725⟩

def jZ1704 : Tree := .split 6 3597 jZ1706 jZ1708

theorem jZ1705 : check table5 jZ560 jZ1704 = true := by
  rw [jZ1704,check,Bool.and_eq_true,jZ563,jZ565]
  exact ⟨jZ1707,jZ1709⟩

def jZ1700 : Tree := .split 8 4092 jZ1702 jZ1704

theorem jZ1701 : check table5 jZ556 jZ1700 = true := by
  rw [jZ1700,check,Bool.and_eq_true,jZ559,jZ561]
  exact ⟨jZ1703,jZ1705⟩

def jZ582 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3399,3993,3993] #[1815,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ583 : goRight jZ554 7 3993 = jZ582 :=
  box_congr _ _ (by decide) (by decide)

def jZ584 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3399,3993,3993] #[1815,2211,2409,3399,3399,3399,3597,4216,4216]
theorem jZ585 : goLeft jZ582 6 3597 = jZ584 :=
  box_congr _ _ (by decide) (by decide)

def jZ1728 : Tree := .split 4 3201 (.assign 1 4 [145928,196781,202266,202266,189607,145225] [-31505,0,0,0,-7174,-32208]) (.split 1 2013 (.split 3 3201 (.split 4 3300 (.assign 1 4 [144823,195676,198852,198852,189607,145225] [-31505,0,0,0,-6069,-31103]) (.split 0 1617 (.split 8 4092 (.assign 2 5 [101395,183141,190108,190108,183712,153816,153816] [-81746,0,0,0,-6396,-29325,-29325]) (.assign 4 8 [81005,81005,91390,123162,125581,125581,125581,125581,125581,125581] [-44576,-44576,-34191,-2419,0,0,0,0,0,0])) (.split 8 4092 (.assign 2 5 [101395,183141,190108,190108,183712,153816,153816] [-81746,0,0,0,-6396,-29325,-29325]) (.assign 4 8 [81005,81005,91390,123162,125581,125581,125581,125581,125581,125581] [-44576,-44576,-34191,-2419,0,0,0,0,0,0])))) (.split 5 3300 (.assign 1 4 [155160,206013,201004,201004,201004,138228] [-24508,0,-5009,-5009,-5009,-41440]) (.assign 3 9 [96683,96683,110295,120680,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-42157,-31772,0,0,-29290,-29290,-29290,-29290,-29290]))) (.assign 1 4 [170742,189607,190108,190108,190108,158056] [-12348,-501,0,0,0,-25034]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1729 : check table5 jZ584 jZ1728 = true := by decide

def jZ586 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3597,3993,3993] #[1815,2211,2409,3399,3399,3399,3795,4216,4216]
theorem jZ587 : goRight jZ582 6 3597 = jZ586 :=
  box_congr _ _ (by decide) (by decide)

def jZ1730 : Tree := .split 4 3201 (.split 5 3300 (.assign 0 4 [126799,202916,221356,211811,211811,175530] [-75151,-18440,0,-9545,-9545,-26420]) (.split 1 2013 (.split 8 4092 (.split 0 1617 (.split 6 3696 (.assign 2 5 [115043,196789,196789,195092,181707,153816,153816] [-81746,0,0,-1697,-15082,-42973,-42973]) (.assign 5 7 [81005,111879,123162,123162,127850,127850,127850,127850,127850] [-46845,-15971,-4688,-4688,0,0,0,0,0])) (.assign 0 4 [168881,202916,221356,211811,211811,162922] [-38855,-18440,0,-9545,-9545,-44814])) (.assign 5 7 [81005,106368,123162,125581,127850,127850,127850,127850,127850] [-46845,-21482,-4688,-2269,0,0,0,0,0])) (.split 6 3696 (.assign 1 4 [173139,196781,202266,202266,189607,138778] [-11847,0,0,0,-7174,-46208]) (.assign 5 7 [81005,111879,123162,123162,127850,127850,127850,127850,127850] [-46845,-15971,-4688,-4688,0,0,0,0,0])))) (.split 3 3201 (.split 1 2013 (.split 5 3300 (.split 0 1617 (.split 4 3234 (.assign 0 4 [122415,198532,216972,211811,206328,181064] [-80685,-18440,0,-5161,-10644,-22036]) (.split 8 4092 (.assign 2 5 [108315,190061,195995,195995,176550,154994,154994] [-82924,-1178,0,0,-19445,-36245,-36245]) (.split 7 4092 (.split 6 3696 (.split 6 3630 (.assign 1 4 [150627,206013,203861,201004,201004,129159] [-24508,0,-2152,-5009,-5009,-45976]) (.assign 4 8 [72401,72401,108326,123162,125581,125581,125581,125581,125581,125581] [-53180,-53180,-17255,-2419,0,0,0,0,0,0])) (.assign 4 8 [72401,72401,111879,123162,125581,125581,125581,125581,125581,125581] [-53180,-53180,-13702,-2419,0,0,0,0,0,0])) (.assign 4 8 [72401,72401,106368,125581,125581,125581,125581,125581,125581,125581] [-53180,-53180,-19213,0,0,0,0,0,0,0])))) (.assign 0 4 [163240,189455,211811,211811,194936,194936] [-44655,-18440,0,0,-12959,-12959])) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0])) (.split 5 3300 (.assign 0 4 [113338,204920,211811,211811,198480,198480] [-98101,-6519,0,0,-12959,-12959]) (.assign 4 8 [67393,81005,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-16794,0,0,0,0,0,0,0]))) (.assign 3 9 [96683,96683,96683,135658,152452,152452,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,0,0,-29290,-29290,-29290,-29290,-29290]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1731 : check table5 jZ586 jZ1730 = true := by decide

def jZ1726 : Tree := .split 6 3597 jZ1728 jZ1730

theorem jZ1727 : check table5 jZ582 jZ1726 = true := by
  rw [jZ1726,check,Bool.and_eq_true,jZ585,jZ587]
  exact ⟨jZ1729,jZ1731⟩

def jZ1698 : Tree := .split 7 3993 jZ1700 jZ1726

theorem jZ1699 : check table5 jZ554 jZ1698 = true := by
  rw [jZ1698,check,Bool.and_eq_true,jZ557,jZ583]
  exact ⟨jZ1701,jZ1727⟩

def jZ588 : Box := packedBox #[1419,1815,2409,3003,3003,3201,3399,3795,3993] #[1815,2211,2607,3399,3399,3399,3795,4216,4216]
theorem jZ589 : goRight jZ552 2 2409 = jZ588 :=
  box_congr _ _ (by decide) (by decide)

def jZ1732 : Tree := .assign 2 5 [132518,190108,190108,190713,175977,144069,144069] [-58195,-605,-605,0,-14736,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1733 : check table5 jZ588 jZ1732 = true := by decide

def jZ1696 : Tree := .split 2 2409 jZ1698 jZ1732

theorem jZ1697 : check table5 jZ552 jZ1696 = true := by
  rw [jZ1696,check,Bool.and_eq_true,jZ555,jZ589]
  exact ⟨jZ1699,jZ1733⟩

def jZ1672 : Tree := .split 2 2211 jZ1674 jZ1696

theorem jZ1673 : check table5 jZ528 jZ1672 = true := by
  rw [jZ1672,check,Bool.and_eq_true,jZ531,jZ553]
  exact ⟨jZ1675,jZ1697⟩

def jZ1668 : Tree := .split 8 3993 jZ1670 jZ1672

theorem jZ1669 : check table5 jZ524 jZ1668 = true := by
  rw [jZ1668,check,Bool.and_eq_true,jZ527,jZ529]
  exact ⟨jZ1671,jZ1673⟩

def jZ1640 : Tree := .split 3 3003 jZ1642 jZ1668

theorem jZ1641 : check table5 jZ496 jZ1640 = true := by
  rw [jZ1640,check,Bool.and_eq_true,jZ499,jZ525]
  exact ⟨jZ1643,jZ1669⟩

def jZ1636 : Tree := .split 4 3003 jZ1638 jZ1640

theorem jZ1637 : check table5 jZ492 jZ1636 = true := by
  rw [jZ1636,check,Bool.and_eq_true,jZ495,jZ497]
  exact ⟨jZ1639,jZ1641⟩

def jZ1544 : Tree := .split 0 1419 jZ1546 jZ1636

theorem jZ1545 : check table5 jZ400 jZ1544 = true := by
  rw [jZ1544,check,Bool.and_eq_true,jZ403,jZ493]
  exact ⟨jZ1547,jZ1637⟩

def jZ590 : Box := packedBox #[1000,2211,2211,2607,2607,3201,3399,3795,3795] #[1815,2607,2607,3399,3399,3399,3795,4216,4216]
theorem jZ591 : goRight jZ398 1 2211 = jZ590 :=
  box_congr _ _ (by decide) (by decide)

def jZ1734 : Tree := .assign 1 4 [189607,189607,190108,190108,190108,135691] [-501,-501,0,0,0,-54417]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1735 : check table5 jZ590 jZ1734 = true := by decide

def jZ1542 : Tree := .split 1 2211 jZ1544 jZ1734

theorem jZ1543 : check table5 jZ398 jZ1542 = true := by
  rw [jZ1542,check,Bool.and_eq_true,jZ401,jZ591]
  exact ⟨jZ1545,jZ1735⟩

def jZ592 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3795,3795,3795] #[1815,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ593 : goRight jZ396 6 3795 = jZ592 :=
  box_congr _ _ (by decide) (by decide)

def jZ594 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3795,3795,3795] #[1815,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ595 : goLeft jZ592 6 3993 = jZ594 :=
  box_congr _ _ (by decide) (by decide)

def jZ596 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3795,3795,3795] #[1419,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ597 : goLeft jZ594 0 1419 = jZ596 :=
  box_congr _ _ (by decide) (by decide)

def jZ598 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3795,3795,3795] #[1419,2211,2211,3399,3399,3399,3993,4216,4216]
theorem jZ599 : goLeft jZ596 2 2211 = jZ598 :=
  box_congr _ _ (by decide) (by decide)

def jZ600 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3795,3795,3795] #[1419,2211,2211,3003,3003,3399,3993,4216,4216]
theorem jZ601 : goLeft jZ598 4 3003 = jZ600 :=
  box_congr _ _ (by decide) (by decide)

def jZ1744 : Tree := .split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.assign 0 3 [227208,298775,298775,223956,223956] [-71567,0,0,-74819,-74819])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1745 : check table5 jZ600 jZ1744 = true := by decide

def jZ602 : Box := packedBox #[1000,1815,1815,2607,3003,3201,3795,3795,3795] #[1419,2211,2211,3399,3399,3399,3993,4216,4216]
theorem jZ603 : goRight jZ598 4 3003 = jZ602 :=
  box_congr _ _ (by decide) (by decide)

def jZ604 : Box := packedBox #[1000,1815,1815,2607,3003,3201,3795,3795,3795] #[1221,2211,2211,3399,3399,3399,3993,4216,4216]
theorem jZ605 : goLeft jZ602 0 1221 = jZ604 :=
  box_congr _ _ (by decide) (by decide)

def jZ1748 : Tree := .assign 0 1 [410655,354715,354715] [0,-55940,-55940]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1749 : check table5 jZ604 jZ1748 = true := by decide

def jZ606 : Box := packedBox #[1221,1815,1815,2607,3003,3201,3795,3795,3795] #[1419,2211,2211,3399,3399,3399,3993,4216,4216]
theorem jZ607 : goRight jZ602 0 1221 = jZ606 :=
  box_congr _ _ (by decide) (by decide)

def jZ608 : Box := packedBox #[1221,1815,1815,2607,3003,3201,3795,3795,3795] #[1419,2211,2211,3003,3399,3399,3993,4216,4216]
theorem jZ609 : goLeft jZ606 3 3003 = jZ608 :=
  box_congr _ _ (by decide) (by decide)

def jZ1752 : Tree := .split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 3 2805 (.assign 0 2 [262288,298775,298775,214026] [0,0,0,-48262]) (.split 4 3201 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [232475,232475,231375,209104,184443] [0,0,-1100,-23371,-48032])) (.split 5 3300 (.assign 1 3 [229948,229948,241418,203431,203431] [-11470,-11470,0,-37987,-37987]) (.split 8 3894 (.assign 1 6 [96359,96359,182259,190108,190108,163353,163353,163353] [-85900,-85900,0,0,0,-18906,-18906,-18906]) (.assign 4 8 [67393,81005,116415,116415,120136,120136,120136,120136,120136,120136] [-52743,-39131,-3721,-3721,0,0,0,0,0,0]))))) (.split 5 3300 (.assign 1 3 [229948,229948,241418,203431,203431] [-11470,-11470,0,-37987,-37987]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1753 : check table5 jZ608 jZ1752 = true := by decide

def jZ610 : Box := packedBox #[1221,1815,1815,3003,3003,3201,3795,3795,3795] #[1419,2211,2211,3399,3399,3399,3993,4216,4216]
theorem jZ611 : goRight jZ606 3 3003 = jZ610 :=
  box_congr _ _ (by decide) (by decide)

def jZ612 : Box := packedBox #[1221,1815,1815,3003,3003,3201,3795,3795,3795] #[1419,2013,2211,3399,3399,3399,3993,4216,4216]
theorem jZ613 : goLeft jZ610 1 2013 = jZ612 :=
  box_congr _ _ (by decide) (by decide)

def jZ1756 : Tree := .assign 0 1 [416439,382197,346936] [0,-34242,-69503]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1757 : check table5 jZ612 jZ1756 = true := by decide

def jZ614 : Box := packedBox #[1221,2013,2013,3003,3003,3201,3795,3795,3795] #[1419,2211,2211,3399,3399,3399,3993,4216,4216]
theorem jZ615 : goRight jZ610 1 2013 = jZ614 :=
  box_congr _ _ (by decide) (by decide)

def jZ616 : Box := packedBox #[1221,2013,2013,3003,3003,3201,3795,3795,3795] #[1419,2211,2211,3399,3399,3399,3993,3993,3993]
theorem jZ617 : goLeft jZ614 8 3993 = jZ616 :=
  box_congr _ _ (by decide) (by decide)

def jZ1760 : Tree := .split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 6 [103302,103302,190108,190108,190108,161466,161466,161466] [-86806,-86806,0,0,0,-28642,-28642,-28642])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1761 : check table5 jZ616 jZ1760 = true := by decide

def jZ618 : Box := packedBox #[1221,2013,2013,3003,3003,3201,3795,3795,3993] #[1419,2211,2211,3399,3399,3399,3993,4216,4216]
theorem jZ619 : goRight jZ614 8 3993 = jZ618 :=
  box_congr _ _ (by decide) (by decide)

def jZ620 : Box := packedBox #[1221,2013,2013,3003,3003,3201,3795,3795,3993] #[1419,2211,2211,3201,3399,3399,3993,4216,4216]
theorem jZ621 : goLeft jZ618 3 3201 = jZ620 :=
  box_congr _ _ (by decide) (by decide)

def jZ622 : Box := packedBox #[1221,2013,2013,3003,3003,3201,3795,3795,3993] #[1419,2211,2211,3201,3399,3399,3993,3993,4216]
theorem jZ623 : goLeft jZ620 7 3993 = jZ622 :=
  box_congr _ _ (by decide) (by decide)

def jZ1766 : Tree := .split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.split 4 3201 (.split 5 3300 (.split 8 4092 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [215942,215942,209104,209104,197125] [0,0,-6838,-6838,-18817])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [215942,215942,209104,209104,197125] [0,0,-6838,-6838,-18817]))) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 8 4092 (.split 5 3300 (.split 7 3894 (.split 1 2145 (.assign 0 1 [402069,358667,346936] [0,-43402,-55133]) (.assign 1 6 [132139,132139,193429,195995,195995,168636,168636,110478] [-61290,-61290,0,0,0,-24793,-24793,-82951])) (.split 1 2145 (.assign 0 1 [402069,358667,346936] [0,-43402,-55133]) (.assign 1 3 [210120,210120,210423,198852,198852] [-303,-303,0,-11571,-11571]))) (.assign 4 8 [67393,81005,116415,116415,123162,123162,123162,123162,123162,123162] [-55769,-42157,-6747,-6747,0,0,0,0,0,0])) (.split 5 3300 (.split 7 3894 (.split 1 2145 (.assign 0 1 [402069,358667,346936] [0,-43402,-55133]) (.assign 1 5 [140419,140419,201709,198852,198852,107649,107649] [-303,-303,0,-2857,-2857,-33073,-33073])) (.split 1 2145 (.assign 0 1 [402069,358667,346936] [0,-43402,-55133]) (.assign 1 3 [210120,210120,210423,198852,198852] [-303,-303,0,-11571,-11571]))) (.assign 4 8 [67393,81005,116415,116415,125581,125581,125581,125581,125581,125581] [-58188,-44576,-9166,-9166,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1767 : check table5 jZ622 jZ1766 = true := by decide

def jZ624 : Box := packedBox #[1221,2013,2013,3003,3003,3201,3795,3993,3993] #[1419,2211,2211,3201,3399,3399,3993,4216,4216]
theorem jZ625 : goRight jZ620 7 3993 = jZ624 :=
  box_congr _ _ (by decide) (by decide)

def jZ1768 : Tree := .split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.split 4 3201 (.split 5 3300 (.split 8 4092 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [215942,215942,209104,209104,197125] [0,0,-6838,-6838,-18817])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 3 [215942,215942,209104,209104,197125] [0,0,-6838,-6838,-18817]))) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0])) (.split 7 4092 (.split 8 4092 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 6 3894 (.split 5 3300 (.split 3 3102 (.assign 1 3 [220492,220492,224704,201337,201337] [-4212,-4212,0,-23367,-23367]) (.assign 3 9 [81671,101398,101398,150420,157167,157167,123162,123162,123162,123162,123162] [-75496,-55769,-55769,-6747,0,0,-34005,-34005,-34005,-34005,-34005])) (.assign 4 8 [67393,81005,116415,123162,123162,123162,123162,123162,123162,123162] [-55769,-42157,-6747,0,0,0,0,0,0,0])) (.assign 4 8 [67393,67393,120136,123162,123162,123162,123162,123162,123162,123162] [-55769,-55769,-3026,0,0,0,0,0,0,0]))) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 6 3894 (.split 3 3102 (.split 5 3300 (.assign 1 3 [220492,220492,224704,201337,201337] [-4212,-4212,0,-23367,-23367]) (.assign 4 8 [67393,81005,116415,123162,125581,125581,125581,125581,125581,125581] [-58188,-44576,-9166,-2419,0,0,0,0,0,0])) (.assign 3 9 [78991,98718,98718,147740,154487,156906,125581,125581,125581,125581,125581] [-77915,-58188,-58188,-9166,-2419,0,-31325,-31325,-31325,-31325,-31325])) (.assign 4 8 [67393,67393,120136,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-2419,0,0,0,0,0,0])))) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1769 : check table5 jZ624 jZ1768 = true := by decide

def jZ1764 : Tree := .split 7 3993 jZ1766 jZ1768

theorem jZ1765 : check table5 jZ620 jZ1764 = true := by
  rw [jZ1764,check,Bool.and_eq_true,jZ623,jZ625]
  exact ⟨jZ1767,jZ1769⟩

def jZ626 : Box := packedBox #[1221,2013,2013,3201,3201,3201,3795,3795,3993] #[1419,2211,2211,3399,3399,3399,3993,4216,4216]
theorem jZ627 : goRight jZ618 3 3201 = jZ626 :=
  box_congr _ _ (by decide) (by decide)

def jZ1770 : Tree := .assign 3 9 [103430,103430,103430,152452,152452,159199,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-6747,-6747,0,-36037,-36037,-36037,-36037,-36037]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1771 : check table5 jZ626 jZ1770 = true := by decide

def jZ1762 : Tree := .split 3 3201 jZ1764 jZ1770

theorem jZ1763 : check table5 jZ618 jZ1762 = true := by
  rw [jZ1762,check,Bool.and_eq_true,jZ621,jZ627]
  exact ⟨jZ1765,jZ1771⟩

def jZ1758 : Tree := .split 8 3993 jZ1760 jZ1762

theorem jZ1759 : check table5 jZ614 jZ1758 = true := by
  rw [jZ1758,check,Bool.and_eq_true,jZ617,jZ619]
  exact ⟨jZ1761,jZ1763⟩

def jZ1754 : Tree := .split 1 2013 jZ1756 jZ1758

theorem jZ1755 : check table5 jZ610 jZ1754 = true := by
  rw [jZ1754,check,Bool.and_eq_true,jZ613,jZ615]
  exact ⟨jZ1757,jZ1759⟩

def jZ1750 : Tree := .split 3 3003 jZ1752 jZ1754

theorem jZ1751 : check table5 jZ606 jZ1750 = true := by
  rw [jZ1750,check,Bool.and_eq_true,jZ609,jZ611]
  exact ⟨jZ1753,jZ1755⟩

def jZ1746 : Tree := .split 0 1221 jZ1748 jZ1750

theorem jZ1747 : check table5 jZ602 jZ1746 = true := by
  rw [jZ1746,check,Bool.and_eq_true,jZ605,jZ607]
  exact ⟨jZ1749,jZ1751⟩

def jZ1742 : Tree := .split 4 3003 jZ1744 jZ1746

theorem jZ1743 : check table5 jZ598 jZ1742 = true := by
  rw [jZ1742,check,Bool.and_eq_true,jZ601,jZ603]
  exact ⟨jZ1745,jZ1747⟩

def jZ628 : Box := packedBox #[1000,1815,2211,2607,2607,3201,3795,3795,3795] #[1419,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ629 : goRight jZ596 2 2211 = jZ628 :=
  box_congr _ _ (by decide) (by decide)

def jZ630 : Box := packedBox #[1000,1815,2211,2607,2607,3201,3795,3795,3795] #[1419,2607,2607,3003,3003,3399,3993,4216,4216]
theorem jZ631 : goLeft jZ628 4 3003 = jZ630 :=
  box_congr _ _ (by decide) (by decide)

def jZ1774 : Tree := .split 1 2211 (.split 8 3993 (.split 3 2805 (.assign 1 3 [213458,244963,239899,227854,162000] [-3898,0,-5064,-17109,-55356]) (.assign 2 5 [141633,198518,198518,209342,165364,165364,165364] [-67709,-10824,-10824,0,-43978,-43978,-43978])) (.split 5 3300 (.assign 1 3 [215079,239587,227854,227854,180394] [-3898,0,-11733,-11733,-38583]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]))) (.assign 1 4 [207210,207210,216121,216121,189607,97655] [0,0,0,0,-17603,-109555])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1775 : check table5 jZ630 jZ1774 = true := by decide

def jZ632 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3795,3795,3795] #[1419,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ633 : goRight jZ628 4 3003 = jZ632 :=
  box_congr _ _ (by decide) (by decide)

def jZ634 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3795,3795,3795] #[1419,2607,2607,3399,3399,3399,3993,3993,3993]
theorem jZ635 : goLeft jZ632 8 3993 = jZ634 :=
  box_congr _ _ (by decide) (by decide)

def jZ1778 : Tree := .split 3 3003 (.split 4 3201 (.assign 2 5 [131281,177087,195092,198990,165364,165364,165364] [-67709,-21903,-3898,0,-33626,-33626,-33626]) (.assign 2 5 [122399,168205,190108,190108,165364,165364,165364] [-67709,-21903,0,0,-24744,-24744,-24744])) (.assign 2 5 [126297,190108,190108,194006,165364,165364,165364] [-67709,-3898,-3898,0,-28642,-28642,-28642])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1779 : check table5 jZ634 jZ1778 = true := by decide

def jZ636 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3795,3795,3993] #[1419,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ637 : goRight jZ632 8 3993 = jZ636 :=
  box_congr _ _ (by decide) (by decide)

def jZ638 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3795,3795,3993] #[1419,2607,2607,3003,3399,3399,3993,4216,4216]
theorem jZ639 : goLeft jZ636 3 3003 = jZ638 :=
  box_congr _ _ (by decide) (by decide)

def jZ640 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3795,3795,3993] #[1419,2211,2607,3003,3399,3399,3993,4216,4216]
theorem jZ641 : goLeft jZ638 1 2211 = jZ640 :=
  box_congr _ _ (by decide) (by decide)

def jZ642 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3795,3795,3993] #[1419,2211,2607,3003,3399,3399,3993,3993,4216]
theorem jZ643 : goLeft jZ640 7 3993 = jZ642 :=
  box_congr _ _ (by decide) (by decide)

def jZ1786 : Tree := .split 5 3300 (.split 0 1221 (.split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 2 2409 (.split 4 3135 (.assign 1 3 [214407,238915,231050,218729,191254] [-14758,0,-7865,-20186,-37911]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [142798,189069,195995,199893,165364,165364,125098] [-39224,-10824,-3898,0,-34529,-34529,-56924]))) (.assign 1 3 [218811,227854,230281,203431,203431] [-11470,-2427,0,-26850,-26850])) (.split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 2 2409 (.split 4 3135 (.assign 1 3 [214407,238915,231050,218729,191254] [-14758,0,-7865,-20186,-37911]) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046]))) (.assign 2 5 [142798,189069,195995,199893,165364,165364,125098] [-39224,-10824,-3898,0,-34529,-34529,-56924]))) (.assign 1 3 [218811,227854,230281,203431,203431] [-11470,-2427,0,-26850,-26850]))) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1787 : check table5 jZ642 jZ1786 = true := by decide

def jZ644 : Box := packedBox #[1000,1815,2211,2607,3003,3201,3795,3993,3993] #[1419,2211,2607,3003,3399,3399,3993,4216,4216]
theorem jZ645 : goRight jZ640 7 3993 = jZ644 :=
  box_congr _ _ (by decide) (by decide)

def jZ1788 : Tree := .split 5 3300 (.split 0 1221 (.split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 4 3135 (.assign 1 3 [211211,235719,227854,218729,191254] [-14758,0,-7865,-16990,-34715]) (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 5 3234 (.assign 1 3 [209224,232985,227854,211649,211649] [-23761,0,-5131,-21336,-21336]) (.split 8 4092 (.assign 2 5 [148407,183400,195995,197413,165771,156316,156316] [-46224,-11231,-1418,0,-31642,-38315,-38315]) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0])))))) (.assign 1 3 [218811,227854,230281,203431,203431] [-11470,-2427,0,-26850,-26850])) (.split 1 2013 (.split 3 2805 (.assign 1 3 [215391,239899,245222,206327,206327] [-29831,-5323,0,-38895,-38895]) (.split 4 3135 (.assign 1 3 [211211,235719,227854,218729,191254] [-14758,0,-7865,-16990,-34715]) (.split 2 2409 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 3 [215267,231050,233477,203431,203431] [-18210,-2427,0,-30046,-30046])) (.split 5 3234 (.assign 1 3 [209224,232985,227854,211649,211649] [-23761,0,-5131,-21336,-21336]) (.split 8 4092 (.assign 2 5 [148407,183400,195995,197413,165771,156316,156316] [-46224,-11231,-1418,0,-31642,-38315,-38315]) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0])))))) (.assign 1 3 [218811,227854,230281,203431,203431] [-11470,-2427,0,-26850,-26850]))) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1789 : check table5 jZ644 jZ1788 = true := by decide

def jZ1784 : Tree := .split 7 3993 jZ1786 jZ1788

theorem jZ1785 : check table5 jZ640 jZ1784 = true := by
  rw [jZ1784,check,Bool.and_eq_true,jZ643,jZ645]
  exact ⟨jZ1787,jZ1789⟩

def jZ646 : Box := packedBox #[1000,2211,2211,2607,3003,3201,3795,3795,3993] #[1419,2607,2607,3003,3399,3399,3993,4216,4216]
theorem jZ647 : goRight jZ638 1 2211 = jZ646 :=
  box_congr _ _ (by decide) (by decide)

def jZ1790 : Tree := .split 7 3993 (.split 5 3300 (.assign 1 4 [208440,208440,210867,203431,203431,100082] [-2427,-2427,0,-7436,-7436,-110785]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])) (.split 5 3300 (.assign 1 4 [208440,208440,210867,203431,203431,100082] [-2427,-2427,0,-7436,-7436,-110785]) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1791 : check table5 jZ646 jZ1790 = true := by decide

def jZ1782 : Tree := .split 1 2211 jZ1784 jZ1790

theorem jZ1783 : check table5 jZ638 jZ1782 = true := by
  rw [jZ1782,check,Bool.and_eq_true,jZ641,jZ647]
  exact ⟨jZ1785,jZ1791⟩

def jZ648 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3795,3993] #[1419,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ649 : goRight jZ636 3 3003 = jZ648 :=
  box_congr _ _ (by decide) (by decide)

def jZ650 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3795,3993] #[1419,2607,2607,3201,3399,3399,3993,4216,4216]
theorem jZ651 : goLeft jZ648 3 3201 = jZ650 :=
  box_congr _ _ (by decide) (by decide)

def jZ652 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3795,3993] #[1419,2211,2607,3201,3399,3399,3993,4216,4216]
theorem jZ653 : goLeft jZ650 1 2211 = jZ652 :=
  box_congr _ _ (by decide) (by decide)

def jZ654 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3795,3993] #[1419,2211,2607,3201,3300,3300,3993,4216,4216]
theorem jZ655 : goLeft jZ652 5 3300 = jZ654 :=
  box_congr _ _ (by decide) (by decide)

def jZ656 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3795,3993] #[1419,2211,2607,3201,3300,3300,3993,3993,4216]
theorem jZ657 : goLeft jZ654 7 3993 = jZ656 :=
  box_congr _ _ (by decide) (by decide)

def jZ658 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3795,3993] #[1419,2211,2409,3201,3300,3300,3993,3993,4216]
theorem jZ659 : goLeft jZ656 2 2409 = jZ658 :=
  box_congr _ _ (by decide) (by decide)

def jZ660 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3795,3993] #[1221,2211,2409,3201,3300,3300,3993,3993,4216]
theorem jZ661 : goLeft jZ658 0 1221 = jZ660 :=
  box_congr _ _ (by decide) (by decide)

def jZ1804 : Tree := .split 1 2013 (.split 4 3135 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.split 4 3135 (.assign 1 3 [221736,230779,218729,218729,196912] [-4951,0,-12050,-12050,-29775]) (.split 1 2112 (.split 8 4092 (.split 2 2310 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 2 5 [133644,193108,195995,197006,165364,165364,145865] [-51513,-3898,-1011,0,-31642,-31642,-39292])) (.split 2 2310 (.assign 0 1 [410184,376456,331240] [0,-33728,-78944]) (.assign 1 3 [206692,218541,213583,203810,203810] [-11849,0,-4958,-14731,-14731]))) (.assign 1 3 [210084,213963,211811,201004,201004] [-3879,0,-2152,-12959,-12959])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1805 : check table5 jZ660 jZ1804 = true := by decide

def jZ662 : Box := packedBox #[1221,1815,2211,3003,3003,3201,3795,3795,3993] #[1419,2211,2409,3201,3300,3300,3993,3993,4216]
theorem jZ663 : goRight jZ658 0 1221 = jZ662 :=
  box_congr _ _ (by decide) (by decide)

def jZ664 : Box := packedBox #[1221,1815,2211,3003,3003,3201,3795,3795,3993] #[1419,2013,2409,3201,3300,3300,3993,3993,4216]
theorem jZ665 : goLeft jZ662 1 2013 = jZ664 :=
  box_congr _ _ (by decide) (by decide)

def jZ1808 : Tree := .split 4 3135 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 3 [214996,230779,218729,218729,194348] [-9127,0,-12050,-12050,-29775])) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [133644,193108,195995,197006,165364,165364,145865] [-51513,-3898,-1011,0,-31642,-31642,-39292])) (.split 5 3234 (.assign 1 3 [205926,218913,211811,208269,208269] [-12987,0,-7102,-10644,-10644]) (.split 7 3894 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.split 3 3102 (.split 1 1947 (.assign 0 1 [408264,394069,310808] [0,-14195,-97456]) (.assign 1 3 [209234,225379,222906,203810,203810] [-16145,0,-2473,-21569,-21569])) (.assign 2 5 [109987,195604,195995,196794,171408,171408,102807] [-40906,-1190,-799,0,-25386,-25386,-48086]))) (.split 5 3267 (.split 6 3894 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 1 3 [203862,220675,213583,207121,207121] [-16813,0,-7092,-13554,-13554])) (.assign 5 7 [72401,120136,120136,125581,127850,127850,127850,127850,127850] [-55449,-7714,-7714,-2269,0,0,0,0,0])) (.assign 5 7 [76909,116415,120136,125581,127850,127850,127850,127850,127850] [-50941,-11435,-7714,-2269,0,0,0,0,0]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1809 : check table5 jZ664 jZ1808 = true := by decide

def jZ666 : Box := packedBox #[1221,2013,2211,3003,3003,3201,3795,3795,3993] #[1419,2211,2409,3201,3300,3300,3993,3993,4216]
theorem jZ667 : goRight jZ662 1 2013 = jZ666 :=
  box_congr _ _ (by decide) (by decide)

def jZ1810 : Tree := .split 4 3135 (.assign 1 3 [221736,230779,218729,218729,196912] [-4951,0,-12050,-12050,-29775]) (.split 1 2112 (.split 8 4092 (.split 3 3102 (.assign 1 3 [213067,222110,222443,201337,201337] [-9376,-333,0,-21106,-21106]) (.split 7 3894 (.assign 2 5 [110834,195604,195995,196588,171202,171202,125385] [-53315,-984,-593,0,-25386,-25386,-38764]) (.split 4 3201 (.assign 2 5 [113473,198243,198852,199863,165364,165364,139779] [-67709,-1620,-1011,0,-34499,-34499,-41403]) (.split 6 3894 (.assign 2 5 [109605,194375,195995,195995,171202,164728,139143] [-67073,-984,0,0,-24793,-30631,-37535]) (.assign 3 9 [86475,106202,106202,158945,158945,161971,123162,123162,123162,123162,123162] [-75496,-55769,-55769,-3026,-3026,0,-38809,-38809,-38809,-38809,-38809]))))) (.split 2 2310 (.split 7 3894 (.split 1 2046 (.assign 0 1 [404178,376295,329282] [0,-27883,-74896]) (.assign 1 5 [119583,150960,201709,198852,198852,117887,117887] [-31377,0,0,-2857,-2857,-33073,-33073])) (.split 1 2046 (.assign 0 1 [404178,376295,329282] [0,-27883,-74896]) (.split 6 3894 (.split 2 2244 (.assign 0 1 [402488,364534,341063] [0,-37954,-61425]) (.assign 1 3 [207488,215695,212498,202049,202049] [-8207,0,-3197,-13646,-13646])) (.split 4 3201 (.assign 1 3 [214194,221356,211811,211811,198955] [-5113,0,-9545,-9545,-20352]) (.assign 4 8 [67393,67393,120136,120136,125581,125581,125581,125581,125581,125581] [-58188,-58188,-5445,-5445,0,0,0,0,0,0]))))) (.assign 1 3 [206692,218541,213583,203810,203810] [-11849,0,-4958,-14731,-14731]))) (.assign 1 3 [210084,213963,211811,201004,201004] [-3879,0,-2152,-12959,-12959]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1811 : check table5 jZ666 jZ1810 = true := by decide

def jZ1806 : Tree := .split 1 2013 jZ1808 jZ1810

theorem jZ1807 : check table5 jZ662 jZ1806 = true := by
  rw [jZ1806,check,Bool.and_eq_true,jZ665,jZ667]
  exact ⟨jZ1809,jZ1811⟩

def jZ1802 : Tree := .split 0 1221 jZ1804 jZ1806

theorem jZ1803 : check table5 jZ658 jZ1802 = true := by
  rw [jZ1802,check,Bool.and_eq_true,jZ661,jZ663]
  exact ⟨jZ1805,jZ1807⟩

def jZ668 : Box := packedBox #[1000,1815,2409,3003,3003,3201,3795,3795,3993] #[1419,2211,2607,3201,3300,3300,3993,3993,4216]
theorem jZ669 : goRight jZ656 2 2409 = jZ668 :=
  box_congr _ _ (by decide) (by decide)

def jZ1812 : Tree := .assign 2 5 [138405,195995,195995,199893,165364,165364,125098] [-39224,-3898,-3898,0,-34529,-34529,-52531]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1813 : check table5 jZ668 jZ1812 = true := by decide

def jZ1800 : Tree := .split 2 2409 jZ1802 jZ1812

theorem jZ1801 : check table5 jZ656 jZ1800 = true := by
  rw [jZ1800,check,Bool.and_eq_true,jZ659,jZ669]
  exact ⟨jZ1803,jZ1813⟩

def jZ670 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3993,3993] #[1419,2211,2607,3201,3300,3300,3993,4216,4216]
theorem jZ671 : goRight jZ654 7 3993 = jZ670 :=
  box_congr _ _ (by decide) (by decide)

def jZ672 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,3993,3993] #[1419,2211,2607,3201,3300,3300,3993,4092,4216]
theorem jZ673 : goLeft jZ670 7 4092 = jZ672 :=
  box_congr _ _ (by decide) (by decide)

def jZ1816 : Tree := .split 0 1221 (.split 2 2409 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 5 3234 (.assign 1 3 [211578,218913,211811,208269,208269] [-7335,0,-7102,-10644,-10644]) (.split 4 3135 (.assign 1 3 [221736,230779,218729,218729,196912] [-4951,0,-12050,-12050,-29775]) (.split 4 3201 (.assign 1 3 [212313,221356,211811,211811,198480] [-6519,0,-9545,-9545,-20352]) (.assign 4 8 [67393,72401,116415,123162,123162,123162,123162,123162,123162,123162] [-55769,-50761,-6747,0,0,0,0,0,0,0]))))) (.assign 2 5 [138405,195995,195995,199893,165364,157714,133496] [-47622,-3898,-3898,0,-34529,-42179,-52531])) (.split 2 2409 (.split 1 2013 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 4 3135 (.assign 1 3 [214996,230779,218729,218729,194348] [-9127,0,-12050,-12050,-29775]) (.split 5 3234 (.assign 1 3 [205926,218913,211811,208269,208269] [-12987,0,-7102,-10644,-10644]) (.split 8 4092 (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [132667,192131,195995,197413,165771,158121,158121] [-63769,-4305,-1418,0,-31642,-38315,-38315])) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0]))))) (.split 5 3234 (.assign 1 3 [211578,218913,211811,208269,208269] [-7335,0,-7102,-10644,-10644]) (.split 4 3135 (.assign 1 3 [221736,230779,218729,218729,196912] [-4951,0,-12050,-12050,-29775]) (.split 4 3201 (.assign 1 3 [212313,221356,211811,211811,198480] [-6519,0,-9545,-9545,-20352]) (.assign 4 8 [67393,72401,116415,123162,123162,123162,123162,123162,123162,123162] [-55769,-50761,-6747,0,0,0,0,0,0,0]))))) (.assign 2 5 [138405,195995,195995,199893,165364,157714,133496] [-47622,-3898,-3898,0,-34529,-42179,-52531]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1817 : check table5 jZ672 jZ1816 = true := by decide

def jZ674 : Box := packedBox #[1000,1815,2211,3003,3003,3201,3795,4092,4092] #[1419,2211,2607,3201,3300,3300,3993,4216,4216]
theorem jZ675 : goRight jZ670 7 4092 = jZ674 :=
  box_congr _ _ (by decide) (by decide)

def jZ1818 : Tree := .split 0 1221 (.split 6 3894 (.split 2 2409 (.split 7 4158 (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.split 5 3234 (.assign 1 3 [211578,218913,211811,208269,208269] [-7335,0,-7102,-10644,-10644]) (.assign 5 7 [72401,116415,125581,125581,127850,127850,127850,127850,127850] [-55449,-11435,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,116415,126893,126893,127850,127850,127850,127850,127850] [-60457,-11435,-957,-957,0,0,0,0,0])) (.split 7 4158 (.assign 2 5 [138405,195995,195995,198561,171202,150987,138914] [-53040,-2566,-2566,0,-27359,-47574,-52531]) (.assign 5 7 [67393,116415,126893,126893,127850,127850,127850,127850,127850] [-60457,-11435,-957,-957,0,0,0,0,0]))) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0])) (.split 6 3894 (.split 2 2409 (.split 7 4158 (.split 1 2013 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 4 3135 (.assign 1 3 [214996,230779,218729,218729,194348] [-9127,0,-12050,-12050,-29775]) (.split 5 3234 (.assign 1 3 [205926,218913,211811,208269,208269] [-12987,0,-7102,-10644,-10644]) (.assign 5 7 [72401,116415,125581,125581,127850,127850,127850,127850,127850] [-55449,-11435,-2269,-2269,0,0,0,0,0])))) (.split 5 3234 (.assign 1 3 [211578,218913,211811,208269,208269] [-7335,0,-7102,-10644,-10644]) (.assign 5 7 [72401,116415,125581,125581,127850,127850,127850,127850,127850] [-55449,-11435,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,116415,126893,126893,127850,127850,127850,127850,127850] [-60457,-11435,-957,-957,0,0,0,0,0])) (.split 7 4158 (.assign 2 5 [138405,195995,195995,198561,171202,150987,138914] [-53040,-2566,-2566,0,-27359,-47574,-52531]) (.assign 5 7 [67393,116415,126893,126893,127850,127850,127850,127850,127850] [-60457,-11435,-957,-957,0,0,0,0,0]))) (.assign 5 7 [67393,120136,125581,125581,127850,127850,127850,127850,127850] [-60457,-7714,-2269,-2269,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1819 : check table5 jZ674 jZ1818 = true := by decide

def jZ1814 : Tree := .split 7 4092 jZ1816 jZ1818

theorem jZ1815 : check table5 jZ670 jZ1814 = true := by
  rw [jZ1814,check,Bool.and_eq_true,jZ673,jZ675]
  exact ⟨jZ1817,jZ1819⟩

def jZ1798 : Tree := .split 7 3993 jZ1800 jZ1814

theorem jZ1799 : check table5 jZ654 jZ1798 = true := by
  rw [jZ1798,check,Bool.and_eq_true,jZ657,jZ671]
  exact ⟨jZ1801,jZ1815⟩

def jZ676 : Box := packedBox #[1000,1815,2211,3003,3003,3300,3795,3795,3993] #[1419,2211,2607,3201,3399,3399,3993,4216,4216]
theorem jZ677 : goRight jZ652 5 3300 = jZ676 :=
  box_congr _ _ (by decide) (by decide)

def jZ1820 : Tree := .assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1821 : check table5 jZ676 jZ1820 = true := by decide

def jZ1796 : Tree := .split 5 3300 jZ1798 jZ1820

theorem jZ1797 : check table5 jZ652 jZ1796 = true := by
  rw [jZ1796,check,Bool.and_eq_true,jZ655,jZ677]
  exact ⟨jZ1799,jZ1821⟩

def jZ678 : Box := packedBox #[1000,2211,2211,3003,3003,3201,3795,3795,3993] #[1419,2607,2607,3201,3399,3399,3993,4216,4216]
theorem jZ679 : goRight jZ650 1 2211 = jZ678 :=
  box_congr _ _ (by decide) (by decide)

def jZ1822 : Tree := .split 5 3300 (.assign 1 3 [213963,213963,211811,201004,201004] [0,0,-2152,-12959,-12959]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1823 : check table5 jZ678 jZ1822 = true := by decide

def jZ1794 : Tree := .split 1 2211 jZ1796 jZ1822

theorem jZ1795 : check table5 jZ650 jZ1794 = true := by
  rw [jZ1794,check,Bool.and_eq_true,jZ653,jZ679]
  exact ⟨jZ1797,jZ1823⟩

def jZ680 : Box := packedBox #[1000,1815,2211,3201,3201,3201,3795,3795,3993] #[1419,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ681 : goRight jZ648 3 3201 = jZ680 :=
  box_congr _ _ (by decide) (by decide)

def jZ1824 : Tree := .assign 3 9 [103430,103430,103430,152452,152452,159199,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-6747,-6747,0,-36037,-36037,-36037,-36037,-36037]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1825 : check table5 jZ680 jZ1824 = true := by decide

def jZ1792 : Tree := .split 3 3201 jZ1794 jZ1824

theorem jZ1793 : check table5 jZ648 jZ1792 = true := by
  rw [jZ1792,check,Bool.and_eq_true,jZ651,jZ681]
  exact ⟨jZ1795,jZ1825⟩

def jZ1780 : Tree := .split 3 3003 jZ1782 jZ1792

theorem jZ1781 : check table5 jZ636 jZ1780 = true := by
  rw [jZ1780,check,Bool.and_eq_true,jZ639,jZ649]
  exact ⟨jZ1783,jZ1793⟩

def jZ1776 : Tree := .split 8 3993 jZ1778 jZ1780

theorem jZ1777 : check table5 jZ632 jZ1776 = true := by
  rw [jZ1776,check,Bool.and_eq_true,jZ635,jZ637]
  exact ⟨jZ1779,jZ1781⟩

def jZ1772 : Tree := .split 4 3003 jZ1774 jZ1776

theorem jZ1773 : check table5 jZ628 jZ1772 = true := by
  rw [jZ1772,check,Bool.and_eq_true,jZ631,jZ633]
  exact ⟨jZ1775,jZ1777⟩

def jZ1740 : Tree := .split 2 2211 jZ1742 jZ1772

theorem jZ1741 : check table5 jZ596 jZ1740 = true := by
  rw [jZ1740,check,Bool.and_eq_true,jZ599,jZ629]
  exact ⟨jZ1743,jZ1773⟩

def jZ682 : Box := packedBox #[1419,1815,1815,2607,2607,3201,3795,3795,3795] #[1815,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ683 : goRight jZ594 0 1419 = jZ682 :=
  box_congr _ _ (by decide) (by decide)

def jZ684 : Box := packedBox #[1419,1815,1815,2607,2607,3201,3795,3795,3795] #[1815,2607,2607,3003,3003,3399,3993,4216,4216]
theorem jZ685 : goLeft jZ682 4 3003 = jZ684 :=
  box_congr _ _ (by decide) (by decide)

def jZ1828 : Tree := .assign 0 3 [217803,250618,250618,223956,223956] [-32815,0,0,-26662,-26662]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1829 : check table5 jZ684 jZ1828 = true := by decide

def jZ686 : Box := packedBox #[1419,1815,1815,2607,3003,3201,3795,3795,3795] #[1815,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ687 : goRight jZ682 4 3003 = jZ686 :=
  box_congr _ _ (by decide) (by decide)

def jZ688 : Box := packedBox #[1419,1815,1815,2607,3003,3201,3795,3795,3795] #[1815,2607,2607,3003,3399,3399,3993,4216,4216]
theorem jZ689 : goLeft jZ686 3 3003 = jZ688 :=
  box_congr _ _ (by decide) (by decide)

def jZ1832 : Tree := .split 0 1617 (.split 2 2211 (.split 5 3300 (.assign 0 4 [147839,223956,223956,223956,176496,176496] [-76117,0,0,0,-47460,-47460]) (.split 8 3993 (.split 4 3201 (.assign 0 3 [242064,298775,298775,223956,169475] [-32815,0,0,-74819,-105404]) (.split 3 2805 (.assign 0 2 [283635,298775,298775,235373] [0,0,0,-48262]) (.split 8 3894 (.assign 3 4 [169628,177477,177888,171613,171613,171613] [-8260,-411,0,-6275,-6275,-6275]) (.assign 4 8 [67393,81005,116415,116415,120136,120136,120136,120136,120136,120136] [-52743,-39131,-3721,-3721,0,0,0,0,0,0])))) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]))) (.split 8 3993 (.split 1 2211 (.split 3 2805 (.assign 0 2 [263209,267735,267735,235373] [0,0,0,-27836]) (.assign 2 5 [126297,183182,190108,194006,165364,165364,165364] [-67709,-10824,-3898,0,-28642,-28642,-28642])) (.assign 1 6 [126297,126297,172103,190108,190108,143461,143461,143461] [-45806,-45806,0,0,0,-28642,-28642,-28642])) (.split 1 2211 (.split 5 3300 (.assign 0 4 [127229,203346,227854,227854,180394,180394] [-80015,-3898,0,0,-26850,-26850]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])) (.split 5 3300 (.assign 0 4 [127229,227854,227854,227854,201004,201004] [-100625,0,0,0,-26850,-26850]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]))))) (.assign 0 4 [189921,223956,223956,223956,158102,158102] [-34035,0,0,0,-65854,-65854])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1833 : check table5 jZ688 jZ1832 = true := by decide

def jZ690 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3795,3795,3795] #[1815,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ691 : goRight jZ686 3 3003 = jZ690 :=
  box_congr _ _ (by decide) (by decide)

def jZ692 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3795,3795,3795] #[1815,2607,2607,3201,3399,3399,3993,4216,4216]
theorem jZ693 : goLeft jZ690 3 3201 = jZ692 :=
  box_congr _ _ (by decide) (by decide)

def jZ694 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3795,3795,3795] #[1815,2211,2211,3201,3399,3399,3993,4216,4216]
theorem jZ695 : goLeft jZ692 2 2211 = jZ694 :=
  box_congr _ _ (by decide) (by decide)

def jZ696 : Box := packedBox #[1419,1815,1815,3003,3003,3201,3795,3795,3795] #[1815,2013,2013,3201,3399,3399,3993,4216,4216]
theorem jZ697 : goLeft jZ694 2 2013 = jZ696 :=
  box_congr _ _ (by decide) (by decide)

def jZ1840 : Tree := .assign 0 1 [366175,348562,348562] [0,-17613,-17613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1841 : check table5 jZ696 jZ1840 = true := by decide

def jZ698 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3795,3795,3795] #[1815,2211,2211,3201,3399,3399,3993,4216,4216]
theorem jZ699 : goRight jZ694 2 2013 = jZ698 :=
  box_congr _ _ (by decide) (by decide)

def jZ700 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3795,3795,3795] #[1815,2211,2211,3201,3399,3399,3993,3993,3993]
theorem jZ701 : goLeft jZ698 8 3993 = jZ700 :=
  box_congr _ _ (by decide) (by decide)

def jZ1844 : Tree := .split 7 3894 (.assign 3 4 [174500,174500,177066,171202,171202,164032] [-2566,-2566,0,-5864,-5864,-13034]) (.split 4 3201 (.split 5 3300 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [170182,196397,208318,205292,205292,182617] [-32336,-11921,0,-3026,-3026,-19901])) (.assign 0 4 [116736,208318,208318,205292,205292,169011] [-68632,0,0,-3026,-3026,-16357])) (.assign 5 7 [81005,116415,120136,120136,127850,127850,127850,127850,127850] [-46845,-11435,-7714,-7714,0,0,0,0,0])) (.split 4 3300 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 4 [155792,189827,205292,205292,188417,162203] [-38136,-11921,0,0,-13331,-31725])) (.split 5 3300 (.split 0 1617 (.split 2 2112 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979])) (.assign 0 4 [163612,205292,205292,205292,191961,191961] [-41680,0,0,0,-13331,-13331])) (.assign 4 8 [67393,81005,116415,120136,120136,120136,120136,120136,120136,120136] [-52743,-39131,-3721,0,0,0,0,0,0,0]))) (.assign 4 8 [81005,81005,116415,120136,120136,120136,120136,120136,120136,120136] [-39131,-39131,-3721,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1845 : check table5 jZ700 jZ1844 = true := by decide

def jZ702 : Box := packedBox #[1419,1815,2013,3003,3003,3201,3795,3795,3993] #[1815,2211,2211,3201,3399,3399,3993,4216,4216]
theorem jZ703 : goRight jZ698 8 3993 = jZ702 :=
  box_congr _ _ (by decide) (by decide)

def jZ1846 : Tree := .split 5 3300 (.split 7 3993 (.split 0 1617 (.split 1 2013 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 2 2112 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979]))) (.assign 0 4 [163612,189827,205292,205292,188417,188417] [-38136,-11921,0,0,-13331,-13331])) (.split 0 1617 (.split 1 2013 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 2 2112 (.assign 0 1 [388639,351319,351319] [0,-37320,-37320]) (.assign 0 4 [112358,203940,209104,209104,195773,195773] [-95394,-3812,0,0,-11979,-11979]))) (.assign 0 4 [163612,189827,205292,205292,188417,188417] [-38136,-11921,0,0,-13331,-13331]))) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1847 : check table5 jZ702 jZ1846 = true := by decide

def jZ1842 : Tree := .split 8 3993 jZ1844 jZ1846

theorem jZ1843 : check table5 jZ698 jZ1842 = true := by
  rw [jZ1842,check,Bool.and_eq_true,jZ701,jZ703]
  exact ⟨jZ1845,jZ1847⟩

def jZ1838 : Tree := .split 2 2013 jZ1840 jZ1842

theorem jZ1839 : check table5 jZ694 jZ1838 = true := by
  rw [jZ1838,check,Bool.and_eq_true,jZ697,jZ699]
  exact ⟨jZ1841,jZ1843⟩

def jZ704 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3795,3795,3795] #[1815,2607,2607,3201,3399,3399,3993,4216,4216]
theorem jZ705 : goRight jZ692 2 2211 = jZ704 :=
  box_congr _ _ (by decide) (by decide)

def jZ706 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3795,3795,3795] #[1815,2607,2607,3201,3399,3399,3993,3993,3993]
theorem jZ707 : goLeft jZ704 8 3993 = jZ706 :=
  box_congr _ _ (by decide) (by decide)

def jZ1850 : Tree := .assign 2 5 [126297,190108,190108,194006,165364,165364,165364] [-67709,-3898,-3898,0,-28642,-28642,-28642]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1851 : check table5 jZ706 jZ1850 = true := by decide

def jZ708 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3795,3795,3993] #[1815,2607,2607,3201,3399,3399,3993,4216,4216]
theorem jZ709 : goRight jZ704 8 3993 = jZ708 :=
  box_congr _ _ (by decide) (by decide)

def jZ710 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3795,3795,3993] #[1815,2211,2607,3201,3399,3399,3993,4216,4216]
theorem jZ711 : goLeft jZ708 1 2211 = jZ710 :=
  box_congr _ _ (by decide) (by decide)

def jZ712 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3795,3795,3993] #[1815,2211,2607,3201,3300,3300,3993,4216,4216]
theorem jZ713 : goLeft jZ710 5 3300 = jZ712 :=
  box_congr _ _ (by decide) (by decide)

def jZ714 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3795,3795,3993] #[1815,2211,2607,3201,3300,3300,3993,3993,4216]
theorem jZ715 : goLeft jZ712 7 3993 = jZ714 :=
  box_congr _ _ (by decide) (by decide)

def jZ1858 : Tree := .split 0 1617 (.split 2 2409 (.split 1 2013 (.split 4 3135 (.assign 0 4 [139904,216021,230779,218729,218729,162497] [-62118,-14758,0,-12050,-12050,-39525]) (.split 5 3234 (.assign 0 4 [136287,198532,216972,211811,206328,206328] [-80685,-18440,0,-5161,-10644,-10644]) (.split 8 4092 (.split 6 3894 (.assign 2 5 [111362,193108,195995,196794,171408,164238,138653] [-66583,-2772,-799,0,-25386,-31642,-39292]) (.split 3 3102 (.split 4 3201 (.assign 0 4 [134042,210159,223161,222110,206373,170092] [-69713,-13002,0,-1051,-16788,-33663]) (.assign 4 8 [67393,72401,120136,120136,123162,123162,123162,123162,123162,123162] [-55769,-50761,-3026,-3026,0,0,0,0,0,0])) (.split 4 3201 (.assign 2 5 [113473,198243,198852,200270,165771,165771,140186] [-68116,-2027,-1418,0,-34499,-34499,-41403]) (.assign 3 9 [86475,106202,111210,158945,158945,161971,123162,123162,123162,123162,123162] [-75496,-55769,-50761,-3026,-3026,0,-38809,-38809,-38809,-38809,-38809])))) (.split 5 3267 (.assign 0 4 [125447,194049,212489,211811,200707,200707] [-87042,-18440,0,-678,-11782,-11782]) (.split 7 3894 (.split 4 3201 (.assign 0 4 [126799,202916,221356,211811,211811,175530] [-75151,-18440,0,-9545,-9545,-26420]) (.assign 4 8 [67393,76909,116415,116415,125581,125581,125581,125581,125581,125581] [-58188,-48672,-9166,-9166,0,0,0,0,0,0])) (.assign 5 7 [76909,116415,120136,125581,127850,127850,127850,127850,127850] [-50941,-11435,-7714,-2269,0,0,0,0,0])))))) (.assign 0 4 [113338,204920,211811,211811,198480,198480] [-98101,-6519,0,0,-12959,-12959])) (.assign 2 5 [138405,195995,195995,199893,165364,165364,125098] [-39224,-3898,-3898,0,-34529,-34529,-52531])) (.assign 0 4 [163240,189455,211811,211811,194936,194936] [-44655,-18440,0,0,-12959,-12959])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1859 : check table5 jZ714 jZ1858 = true := by decide

def jZ716 : Box := packedBox #[1419,1815,2211,3003,3003,3201,3795,3993,3993] #[1815,2211,2607,3201,3300,3300,3993,4216,4216]
theorem jZ717 : goRight jZ712 7 3993 = jZ716 :=
  box_congr _ _ (by decide) (by decide)

def jZ1860 : Tree := .split 0 1617 (.split 2 2409 (.split 1 2013 (.split 4 3135 (.assign 0 4 [139904,216021,230779,218729,218729,162497] [-62118,-14758,0,-12050,-12050,-39525]) (.split 5 3234 (.assign 0 4 [136287,198532,216972,211811,206328,206328] [-80685,-18440,0,-5161,-10644,-10644]) (.split 8 4092 (.split 4 3201 (.assign 0 4 [126799,202916,221356,211811,211811,175530] [-75151,-18440,0,-9545,-9545,-26420]) (.assign 4 8 [67393,72401,116415,123162,123162,123162,123162,123162,123162,123162] [-55769,-50761,-6747,0,0,0,0,0,0,0])) (.assign 5 7 [72401,116415,123162,125581,127850,127850,127850,127850,127850] [-55449,-11435,-4688,-2269,0,0,0,0,0])))) (.assign 0 4 [113338,204920,211811,211811,198480,198480] [-98101,-6519,0,0,-12959,-12959])) (.split 7 4092 (.assign 2 5 [138405,195995,195995,199893,165364,157714,133496] [-47622,-3898,-3898,0,-34529,-42179,-52531]) (.split 1 2013 (.split 8 4158 (.assign 2 5 [145521,195995,195995,199893,165364,152319,152319] [-54372,-3898,-3898,0,-34529,-47574,-47574]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])) (.assign 0 4 [115992,207574,216747,214465,201134,201134] [-100755,-9173,0,-2282,-15613,-15613])))) (.assign 0 4 [163240,189455,211811,211811,194936,194936] [-44655,-18440,0,0,-12959,-12959])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1861 : check table5 jZ716 jZ1860 = true := by decide

def jZ1856 : Tree := .split 7 3993 jZ1858 jZ1860

theorem jZ1857 : check table5 jZ712 jZ1856 = true := by
  rw [jZ1856,check,Bool.and_eq_true,jZ715,jZ717]
  exact ⟨jZ1859,jZ1861⟩

def jZ718 : Box := packedBox #[1419,1815,2211,3003,3003,3300,3795,3795,3993] #[1815,2211,2607,3201,3399,3399,3993,4216,4216]
theorem jZ719 : goRight jZ710 5 3300 = jZ718 :=
  box_congr _ _ (by decide) (by decide)

def jZ1862 : Tree := .assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1863 : check table5 jZ718 jZ1862 = true := by decide

def jZ1854 : Tree := .split 5 3300 jZ1856 jZ1862

theorem jZ1855 : check table5 jZ710 jZ1854 = true := by
  rw [jZ1854,check,Bool.and_eq_true,jZ713,jZ719]
  exact ⟨jZ1857,jZ1863⟩

def jZ720 : Box := packedBox #[1419,2211,2211,3003,3003,3201,3795,3795,3993] #[1815,2607,2607,3201,3399,3399,3993,4216,4216]
theorem jZ721 : goRight jZ708 1 2211 = jZ720 :=
  box_congr _ _ (by decide) (by decide)

def jZ1864 : Tree := .split 5 3300 (.assign 0 4 [113338,213963,213963,211811,201004,201004] [-100625,0,0,-2152,-12959,-12959]) (.assign 5 7 [81005,116415,116415,123162,127850,127850,127850,127850,127850] [-46845,-11435,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1865 : check table5 jZ720 jZ1864 = true := by decide

def jZ1852 : Tree := .split 1 2211 jZ1854 jZ1864

theorem jZ1853 : check table5 jZ708 jZ1852 = true := by
  rw [jZ1852,check,Bool.and_eq_true,jZ711,jZ721]
  exact ⟨jZ1855,jZ1865⟩

def jZ1848 : Tree := .split 8 3993 jZ1850 jZ1852

theorem jZ1849 : check table5 jZ704 jZ1848 = true := by
  rw [jZ1848,check,Bool.and_eq_true,jZ707,jZ709]
  exact ⟨jZ1851,jZ1853⟩

def jZ1836 : Tree := .split 2 2211 jZ1838 jZ1848

theorem jZ1837 : check table5 jZ692 jZ1836 = true := by
  rw [jZ1836,check,Bool.and_eq_true,jZ695,jZ705]
  exact ⟨jZ1839,jZ1849⟩

def jZ722 : Box := packedBox #[1419,1815,1815,3201,3201,3201,3795,3795,3795] #[1815,2607,2607,3399,3399,3399,3993,4216,4216]
theorem jZ723 : goRight jZ690 3 3201 = jZ722 :=
  box_congr _ _ (by decide) (by decide)

def jZ1866 : Tree := .assign 3 9 [103430,103430,103430,152452,152452,152452,116415,116415,116415,116415,116415] [-49022,-49022,-49022,0,0,0,-36037,-36037,-36037,-36037,-36037]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1867 : check table5 jZ722 jZ1866 = true := by decide

def jZ1834 : Tree := .split 3 3201 jZ1836 jZ1866

theorem jZ1835 : check table5 jZ690 jZ1834 = true := by
  rw [jZ1834,check,Bool.and_eq_true,jZ693,jZ723]
  exact ⟨jZ1837,jZ1867⟩

def jZ1830 : Tree := .split 3 3003 jZ1832 jZ1834

theorem jZ1831 : check table5 jZ686 jZ1830 = true := by
  rw [jZ1830,check,Bool.and_eq_true,jZ689,jZ691]
  exact ⟨jZ1833,jZ1835⟩

def jZ1826 : Tree := .split 4 3003 jZ1828 jZ1830

theorem jZ1827 : check table5 jZ682 jZ1826 = true := by
  rw [jZ1826,check,Bool.and_eq_true,jZ685,jZ687]
  exact ⟨jZ1829,jZ1831⟩

def jZ1738 : Tree := .split 0 1419 jZ1740 jZ1826

theorem jZ1739 : check table5 jZ594 jZ1738 = true := by
  rw [jZ1738,check,Bool.and_eq_true,jZ597,jZ683]
  exact ⟨jZ1741,jZ1827⟩

def jZ724 : Box := packedBox #[1000,1815,1815,2607,2607,3201,3993,3993,3993] #[1815,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ725 : goRight jZ592 6 3993 = jZ724 :=
  box_congr _ _ (by decide) (by decide)

def jZ1868 : Tree := .assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1869 : check table5 jZ724 jZ1868 = true := by decide

def jZ1736 : Tree := .split 6 3993 jZ1738 jZ1868

theorem jZ1737 : check table5 jZ592 jZ1736 = true := by
  rw [jZ1736,check,Bool.and_eq_true,jZ595,jZ725]
  exact ⟨jZ1739,jZ1869⟩

def jZ1540 : Tree := .split 6 3795 jZ1542 jZ1736

theorem jZ1541 : check table5 jZ396 jZ1540 = true := by
  rw [jZ1540,check,Bool.and_eq_true,jZ399,jZ593]
  exact ⟨jZ1543,jZ1737⟩

def jZ1536 : Tree := .split 5 3201 jZ1538 jZ1540

theorem jZ1537 : check table5 jZ392 jZ1536 = true := by
  rw [jZ1536,check,Bool.and_eq_true,jZ395,jZ397]
  exact ⟨jZ1539,jZ1541⟩

def jZ726 : Box := packedBox #[1815,1815,1815,2607,2607,3003,3399,3795,3795] #[2607,2607,2607,3399,3399,3399,4216,4216,4216]
theorem jZ727 : goRight jZ390 0 1815 = jZ726 :=
  box_congr _ _ (by decide) (by decide)

def jZ1870 : Tree := .split 0 2211 (.split 6 3795 (.split 1 2211 (.split 4 3003 (.assign 0 5 [231791,231791,231791,223956,223956,158102,34234] [0,0,0,-7835,-7835,-73689,-197557]) (.split 2 2211 (.split 3 3003 (.assign 0 4 [223956,223956,223956,223956,158102,158102] [0,0,0,0,-65854,-65854]) (.split 3 3201 (.assign 0 4 [193371,193371,193371,193371,158102,158102] [0,0,0,0,-35269,-35269]) (.split 8 3993 (.assign 3 4 [176779,176779,176779,175977,165364,165364] [0,0,0,-802,-11415,-11415]) (.split 6 3597 (.assign 0 5 [158102,158102,158102,190108,190108,190108,145726] [-32006,-32006,-32006,0,0,0,-44382]) (.assign 3 9 [103430,103430,103430,142405,152452,159199,123162,123162,123162,123162,123162] [-55769,-55769,-55769,-16794,-6747,0,-36037,-36037,-36037,-36037,-36037]))))) (.assign 0 4 [158102,158102,189607,189607,189607,189607] [-31505,-31505,0,0,0,0]))) (.assign 0 5 [88651,189607,189607,190108,190108,190108,66240] [-32006,-501,-501,0,0,0,-54417])) (.split 5 3201 (.assign 0 4 [193371,193371,193371,193371,193371,193371] [0,0,0,0,0,0]) (.split 4 3003 (.assign 0 4 [231791,231791,231791,223956,223956,158102] [0,0,0,-7835,-7835,-73689]) (.split 4 3201 (.assign 0 4 [193371,193371,193371,193371,193371,158102] [0,0,0,0,0,-35269]) (.split 3 3003 (.assign 0 4 [223956,223956,223956,223956,158102,158102] [0,0,0,0,-65854,-65854]) (.split 3 3201 (.assign 0 4 [193371,193371,193371,193371,158102,158102] [0,0,0,0,-35269,-35269]) (.assign 3 9 [103430,103430,103430,152452,152452,152452,116415,116415,116415,116415,116415] [-49022,-49022,-49022,0,0,0,-36037,-36037,-36037,-36037,-36037]))))))) (.assign 0 4 [189607,189607,189607,189607,189607,189607] [0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1871 : check table5 jZ726 jZ1870 = true := by decide

def jZ1534 : Tree := .split 0 1815 jZ1536 jZ1870

theorem jZ1535 : check table5 jZ390 jZ1534 = true := by
  rw [jZ1534,check,Bool.and_eq_true,jZ393,jZ727]
  exact ⟨jZ1537,jZ1871⟩

def jZ1530 : Tree := .split 5 3003 jZ1532 jZ1534

theorem jZ1531 : check table5 jZ386 jZ1530 = true := by
  rw [jZ1530,check,Bool.and_eq_true,jZ389,jZ391]
  exact ⟨jZ1533,jZ1535⟩

def jZ1290 : Tree := .split 1 1815 jZ1292 jZ1530

theorem jZ1291 : check table5 jZ146 jZ1290 = true := by
  rw [jZ1290,check,Bool.and_eq_true,jZ149,jZ387]
  exact ⟨jZ1293,jZ1531⟩

def jZ1246 : Tree := .split 7 3795 jZ1248 jZ1290

theorem jZ1247 : check table5 jZ102 jZ1246 = true := by
  rw [jZ1246,check,Bool.and_eq_true,jZ105,jZ147]
  exact ⟨jZ1249,jZ1291⟩

def jZ728 : Box := packedBox #[1000,1000,1815,2607,2607,3399,3399,3399,3795] #[2607,2607,2607,3399,4216,4216,4216,4216,4216]
theorem jZ729 : goRight jZ100 5 3399 = jZ728 :=
  box_congr _ _ (by decide) (by decide)

def jZ730 : Box := packedBox #[1000,1000,1815,2607,2607,3399,3399,3399,3795] #[2607,2607,2607,3399,3795,3795,4216,4216,4216]
theorem jZ731 : goLeft jZ728 5 3795 = jZ730 :=
  box_congr _ _ (by decide) (by decide)

def jZ732 : Box := packedBox #[1000,1000,1815,2607,2607,3399,3399,3399,3795] #[1815,1815,2607,3399,3795,3795,4216,4216,4216]
theorem jZ733 : goLeft jZ730 1 1815 = jZ732 :=
  box_congr _ _ (by decide) (by decide)

def jZ734 : Box := packedBox #[1000,1000,1815,2607,2607,3399,3399,3399,3795] #[1815,1815,2607,3399,3795,3795,3795,4216,4216]
theorem jZ735 : goLeft jZ732 6 3795 = jZ734 :=
  box_congr _ _ (by decide) (by decide)

def jZ736 : Box := packedBox #[1000,1000,1815,2607,2607,3399,3399,3399,3795] #[1815,1815,2607,3201,3201,3795,3795,4216,4216]
theorem jZ737 : goLeft jZ734 4 3201 = jZ736 :=
  box_congr _ _ (by decide) (by decide)

def jZ738 : Box := packedBox #[1000,1000,1815,2607,2607,3399,3399,3399,3795] #[1815,1815,2211,3201,3201,3795,3795,4216,4216]
theorem jZ739 : goLeft jZ736 2 2211 = jZ738 :=
  box_congr _ _ (by decide) (by decide)

def jZ1882 : Tree := .assign 0 1 [371450,371450,325490] [0,0,-45960]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1883 : check table5 jZ738 jZ1882 = true := by decide

def jZ740 : Box := packedBox #[1000,1000,2211,2607,2607,3399,3399,3399,3795] #[1815,1815,2607,3201,3201,3795,3795,4216,4216]
theorem jZ741 : goRight jZ736 2 2211 = jZ740 :=
  box_congr _ _ (by decide) (by decide)

def jZ742 : Box := packedBox #[1000,1000,2211,2607,2607,3399,3399,3399,3795] #[1815,1815,2607,3201,3201,3795,3795,3795,4216]
theorem jZ743 : goLeft jZ740 7 3795 = jZ742 :=
  box_congr _ _ (by decide) (by decide)

def jZ1886 : Tree := .split 2 2409 (.split 1 1419 (.assign 0 1 [497582,497582,302328] [0,0,-195254]) (.split 0 1419 (.assign 0 1 [418646,418218,302328] [0,-428,-116318]) (.split 4 2904 (.assign 0 3 [301900,301900,326580,238761,238761] [-24680,-24680,0,-87819,-87819]) (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 3 [301900,301900,340755,211811,211811] [-38855,-38855,0,-128944,-128944]))))) (.assign 2 5 [135851,164649,164649,169755,169755,169755,102360] [-16486,-5106,-5106,0,0,0,-49977])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1887 : check table5 jZ742 jZ1886 = true := by decide

def jZ744 : Box := packedBox #[1000,1000,2211,2607,2607,3399,3399,3795,3795] #[1815,1815,2607,3201,3201,3795,3795,4216,4216]
theorem jZ745 : goRight jZ740 7 3795 = jZ744 :=
  box_congr _ _ (by decide) (by decide)

def jZ746 : Box := packedBox #[1000,1000,2211,2607,2607,3399,3399,3795,3795] #[1815,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ747 : goLeft jZ744 5 3597 = jZ746 :=
  box_congr _ _ (by decide) (by decide)

def jZ748 : Box := packedBox #[1000,1000,2211,2607,2607,3399,3399,3795,3795] #[1419,1419,2607,3201,3201,3597,3795,4216,4216]
theorem jZ749 : goLeft jZ746 1 1419 = jZ748 :=
  box_congr _ _ (by decide) (by decide)

def jZ1892 : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1893 : check table5 jZ748 jZ1892 = true := by decide

def jZ750 : Box := packedBox #[1000,1419,2211,2607,2607,3399,3399,3795,3795] #[1815,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ751 : goRight jZ746 1 1419 = jZ750 :=
  box_congr _ _ (by decide) (by decide)

def jZ752 : Box := packedBox #[1000,1419,2211,2607,2607,3399,3399,3795,3795] #[1815,1815,2607,3201,3201,3597,3795,3993,3993]
theorem jZ753 : goLeft jZ750 8 3993 = jZ752 :=
  box_congr _ _ (by decide) (by decide)

def jZ1896 : Tree := .assign 2 5 [137345,183151,183151,192105,173603,152415,152415] [-54760,-8954,-8954,0,-18502,-39690,-39690]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1897 : check table5 jZ752 jZ1896 = true := by decide

def jZ754 : Box := packedBox #[1000,1419,2211,2607,2607,3399,3399,3795,3993] #[1815,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ755 : goRight jZ750 8 3993 = jZ754 :=
  box_congr _ _ (by decide) (by decide)

def jZ756 : Box := packedBox #[1000,1419,2211,2607,2607,3399,3399,3795,3993] #[1419,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ757 : goLeft jZ754 0 1419 = jZ756 :=
  box_congr _ _ (by decide) (by decide)

def jZ758 : Box := packedBox #[1000,1419,2211,2607,2607,3399,3399,3795,3993] #[1419,1815,2409,3201,3201,3597,3795,4216,4216]
theorem jZ759 : goLeft jZ756 2 2409 = jZ758 :=
  box_congr _ _ (by decide) (by decide)

def jZ1902 : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1903 : check table5 jZ758 jZ1902 = true := by decide

def jZ760 : Box := packedBox #[1000,1419,2409,2607,2607,3399,3399,3795,3993] #[1419,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ761 : goRight jZ756 2 2409 = jZ760 :=
  box_congr _ _ (by decide) (by decide)

def jZ762 : Box := packedBox #[1000,1419,2409,2607,2607,3399,3399,3795,3993] #[1419,1815,2607,2904,2904,3597,3795,4216,4216]
theorem jZ763 : goLeft jZ760 4 2904 = jZ762 :=
  box_congr _ _ (by decide) (by decide)

def jZ1906 : Tree := .split 8 4092 (.assign 2 5 [161749,183151,183151,192105,173603,140448,140448] [-30356,-8954,-8954,0,-18502,-51657,-51657]) (.split 7 3993 (.split 6 3597 (.assign 2 5 [158156,186954,186954,183151,183151,143461,103195] [-17321,0,0,-3803,-3803,-43493,-72282]) (.assign 5 7 [91390,106368,116415,125581,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-2269,0,0,0,0,0])) (.split 0 1221 (.split 6 3597 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 4 2739 (.assign 0 3 [226752,291182,277435,257368,257368] [-64430,0,-13747,-33814,-33814]) (.split 6 3498 (.assign 1 4 [123452,218790,223802,223802,186605,186605] [-95338,0,0,0,-32185,-32185]) (.assign 5 7 [91390,99654,123162,125581,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-2269,0,0,0,0,0])))) (.assign 5 7 [91390,106368,123162,125581,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-2269,0,0,0,0,0])) (.assign 0 3 [245889,274716,294677,234042,234042] [-48788,-19961,0,-60635,-60635])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1907 : check table5 jZ762 jZ1906 = true := by decide

def jZ764 : Box := packedBox #[1000,1419,2409,2607,2904,3399,3399,3795,3993] #[1419,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ765 : goRight jZ760 4 2904 = jZ764 :=
  box_congr _ _ (by decide) (by decide)

def jZ766 : Box := packedBox #[1000,1419,2409,2607,2904,3399,3399,3795,3993] #[1419,1815,2607,3201,3201,3597,3795,4092,4092]
theorem jZ767 : goLeft jZ764 8 4092 = jZ766 :=
  box_congr _ _ (by decide) (by decide)

def jZ1910 : Tree := .assign 2 5 [146936,168338,186792,186558,173837,140682,140682] [-30590,-9188,0,-234,-12955,-36844,-36844]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1911 : check table5 jZ766 jZ1910 = true := by decide

def jZ768 : Box := packedBox #[1000,1419,2409,2607,2904,3399,3399,3795,4092] #[1419,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ769 : goRight jZ764 8 4092 = jZ768 :=
  box_congr _ _ (by decide) (by decide)

def jZ770 : Box := packedBox #[1000,1419,2409,2607,2904,3399,3399,3795,4092] #[1419,1815,2607,2904,3201,3597,3795,4216,4216]
theorem jZ771 : goLeft jZ768 3 2904 = jZ770 :=
  box_congr _ _ (by decide) (by decide)

def jZ1914 : Tree := .split 6 3597 (.split 7 3993 (.assign 2 5 [149993,178791,193768,186558,186558,146868,106602] [-20728,-3407,0,-7210,-7210,-35330,-64119]) (.split 5 3498 (.split 0 1221 (.split 8 4158 (.assign 2 5 [149846,174736,195842,190993,186558,126244,126244] [-28297,-3407,0,-4849,-9284,-51899,-51899]) (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 2 2508 (.assign 0 1 [443208,460730,289802] [-17522,0,-170928]) (.split 4 3036 (.split 6 3498 (.assign 2 5 [165341,177716,201453,193011,193011,116066,116066] [-13769,-1394,0,-8442,-8442,-63044,-63044]) (.assign 5 7 [91390,99654,123162,126893,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-957,0,0,0,0,0])) (.split 6 3498 (.assign 2 5 [154796,167171,197417,190993,190993,114672,114672] [-12375,0,0,-6424,-6424,-52499,-52499]) (.assign 5 7 [91390,99654,123162,126893,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-957,0,0,0,0,0])))))) (.split 8 4158 (.assign 2 5 [149846,174736,195842,190993,186558,126244,126244] [-28297,-3407,0,-4849,-9284,-51899,-51899]) (.split 1 1617 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 1 [456146,460088,274716] [-3942,0,-185372])) (.split 3 2739 (.assign 0 2 [265553,278173,277435,244359] [-12620,0,-738,-33814]) (.split 4 3036 (.assign 0 3 [211393,277435,281643,234042,188804] [-48788,-4208,0,-47601,-71377]) (.split 7 4092 (.assign 2 5 [140840,182124,195842,190993,186558,141916,117698] [-31824,-722,0,-4849,-9284,-40930,-54966]) (.split 6 3498 (.split 7 4158 (.assign 2 5 [140353,181637,197417,190993,190993,133922,121849] [-35975,0,0,-6424,-6424,-47715,-54479]) (.assign 5 7 [91390,91390,126893,126893,127850,127850,127850,127850,127850] [-36460,-36460,-957,-957,0,0,0,0,0])) (.assign 5 7 [91390,99654,125581,126893,127850,127850,127850,127850,127850] [-36460,-28196,-2269,-957,0,0,0,0,0])))))))) (.assign 5 7 [99654,99654,123162,125581,127850,127850,127850,127850,127850] [-28196,-28196,-4688,-2269,0,0,0,0,0]))) (.assign 5 7 [91390,106368,116415,125581,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-2269,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1915 : check table5 jZ770 jZ1914 = true := by decide

def jZ772 : Box := packedBox #[1000,1419,2409,2904,2904,3399,3399,3795,4092] #[1419,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ773 : goRight jZ768 3 2904 = jZ772 :=
  box_congr _ _ (by decide) (by decide)

def jZ1916 : Tree := .split 6 3597 (.assign 2 5 [141233,193768,193768,186558,186558,138409,138409] [-52535,0,0,-7210,-7210,-55359,-55359]) (.assign 5 7 [91390,106368,116415,125581,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-2269,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1917 : check table5 jZ772 jZ1916 = true := by decide

def jZ1912 : Tree := .split 3 2904 jZ1914 jZ1916

theorem jZ1913 : check table5 jZ768 jZ1912 = true := by
  rw [jZ1912,check,Bool.and_eq_true,jZ771,jZ773]
  exact ⟨jZ1915,jZ1917⟩

def jZ1908 : Tree := .split 8 4092 jZ1910 jZ1912

theorem jZ1909 : check table5 jZ764 jZ1908 = true := by
  rw [jZ1908,check,Bool.and_eq_true,jZ767,jZ769]
  exact ⟨jZ1911,jZ1913⟩

def jZ1904 : Tree := .split 4 2904 jZ1906 jZ1908

theorem jZ1905 : check table5 jZ760 jZ1904 = true := by
  rw [jZ1904,check,Bool.and_eq_true,jZ763,jZ765]
  exact ⟨jZ1907,jZ1909⟩

def jZ1900 : Tree := .split 2 2409 jZ1902 jZ1904

theorem jZ1901 : check table5 jZ756 jZ1900 = true := by
  rw [jZ1900,check,Bool.and_eq_true,jZ759,jZ761]
  exact ⟨jZ1903,jZ1905⟩

def jZ774 : Box := packedBox #[1419,1419,2211,2607,2607,3399,3399,3795,3993] #[1815,1815,2607,3201,3201,3597,3795,4216,4216]
theorem jZ775 : goRight jZ754 0 1419 = jZ774 :=
  box_congr _ _ (by decide) (by decide)

def jZ1918 : Tree := .split 4 2904 (.assign 0 3 [274716,274716,294677,234042,234042] [-19961,-19961,0,-60635,-60635]) (.split 3 2904 (.split 0 1617 (.split 7 3993 (.split 1 1617 (.split 6 3597 (.split 2 2409 (.assign 0 3 [308064,308064,332744,238761,161340] [-24680,-24680,0,-93983,-171404]) (.assign 2 5 [149993,178791,193768,186558,186558,146868,106602] [-20728,-3407,0,-7210,-7210,-35330,-64119])) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])) (.assign 0 3 [241139,277435,281643,234042,156621] [-19961,-4208,0,-47601,-104479])) (.split 1 1617 (.split 6 3597 (.split 1 1518 (.assign 0 1 [457696,457696,274716] [0,0,-182980]) (.assign 0 3 [256108,277080,287986,234042,156621] [-19961,-10906,0,-53944,-119448])) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])) (.assign 0 3 [241139,277435,281643,234042,156621] [-19961,-4208,0,-47601,-104479]))) (.assign 0 3 [277435,277435,281643,234042,177164] [-4208,-4208,0,-47601,-104479])) (.split 0 1617 (.split 7 3993 (.split 2 2409 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 2 5 [134257,186792,186792,186558,173837,158438,118172] [-32298,0,0,-234,-12955,-28354,-48383])) (.split 2 2409 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 6 3597 (.assign 2 5 [141233,193768,193768,186558,186558,138409,138409] [-52535,0,0,-7210,-7210,-55359,-55359]) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])))) (.assign 0 3 [277435,277435,316290,211811,211811] [-38855,-38855,0,-104479,-104479])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1919 : check table5 jZ774 jZ1918 = true := by decide

def jZ1898 : Tree := .split 0 1419 jZ1900 jZ1918

theorem jZ1899 : check table5 jZ754 jZ1898 = true := by
  rw [jZ1898,check,Bool.and_eq_true,jZ757,jZ775]
  exact ⟨jZ1901,jZ1919⟩

def jZ1894 : Tree := .split 8 3993 jZ1896 jZ1898

theorem jZ1895 : check table5 jZ750 jZ1894 = true := by
  rw [jZ1894,check,Bool.and_eq_true,jZ753,jZ755]
  exact ⟨jZ1897,jZ1899⟩

def jZ1890 : Tree := .split 1 1419 jZ1892 jZ1894

theorem jZ1891 : check table5 jZ746 jZ1890 = true := by
  rw [jZ1890,check,Bool.and_eq_true,jZ749,jZ751]
  exact ⟨jZ1893,jZ1895⟩

def jZ776 : Box := packedBox #[1000,1000,2211,2607,2607,3597,3597,3795,3795] #[1815,1815,2607,3201,3201,3795,3795,4216,4216]
theorem jZ777 : goRight jZ744 5 3597 = jZ776 :=
  box_congr _ _ (by decide) (by decide)

def jZ1920 : Tree := .assign 5 7 [106368,106368,116415,116415,127850,127850,127850,127850,127850] [-21482,-21482,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1921 : check table5 jZ776 jZ1920 = true := by decide

def jZ1888 : Tree := .split 5 3597 jZ1890 jZ1920

theorem jZ1889 : check table5 jZ744 jZ1888 = true := by
  rw [jZ1888,check,Bool.and_eq_true,jZ747,jZ777]
  exact ⟨jZ1891,jZ1921⟩

def jZ1884 : Tree := .split 7 3795 jZ1886 jZ1888

theorem jZ1885 : check table5 jZ740 jZ1884 = true := by
  rw [jZ1884,check,Bool.and_eq_true,jZ743,jZ745]
  exact ⟨jZ1887,jZ1889⟩

def jZ1880 : Tree := .split 2 2211 jZ1882 jZ1884

theorem jZ1881 : check table5 jZ736 jZ1880 = true := by
  rw [jZ1880,check,Bool.and_eq_true,jZ739,jZ741]
  exact ⟨jZ1883,jZ1885⟩

def jZ778 : Box := packedBox #[1000,1000,1815,2607,3201,3399,3399,3399,3795] #[1815,1815,2607,3399,3795,3795,3795,4216,4216]
theorem jZ779 : goRight jZ734 4 3201 = jZ778 :=
  box_congr _ _ (by decide) (by decide)

def jZ780 : Box := packedBox #[1000,1000,1815,2607,3201,3399,3399,3399,3795] #[1815,1815,2211,3399,3795,3795,3795,4216,4216]
theorem jZ781 : goLeft jZ778 2 2211 = jZ780 :=
  box_congr _ _ (by decide) (by decide)

def jZ1924 : Tree := .assign 0 1 [371450,371450,325490] [0,0,-45960]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1925 : check table5 jZ780 jZ1924 = true := by decide

def jZ782 : Box := packedBox #[1000,1000,2211,2607,3201,3399,3399,3399,3795] #[1815,1815,2607,3399,3795,3795,3795,4216,4216]
theorem jZ783 : goRight jZ778 2 2211 = jZ782 :=
  box_congr _ _ (by decide) (by decide)

def jZ784 : Box := packedBox #[1000,1000,2211,2607,3201,3399,3399,3399,3795] #[1815,1815,2607,3399,3795,3795,3795,3795,4216]
theorem jZ785 : goLeft jZ782 7 3795 = jZ784 :=
  box_congr _ _ (by decide) (by decide)

def jZ1928 : Tree := .split 2 2409 (.split 1 1419 (.assign 0 1 [497582,497582,302328] [0,0,-195254]) (.split 0 1419 (.assign 0 1 [418646,418218,302328] [0,-428,-116318]) (.split 3 3003 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716])) (.split 5 3597 (.split 8 3993 (.assign 2 5 [119075,182886,181117,181117,175372,175372,137837] [-40182,0,-1769,-1769,-7514,-7514,-21420]) (.split 2 2310 (.split 7 3597 (.assign 2 4 [168937,188076,183712,183712,183712,183712] [-19139,0,-4364,-4364,-4364,-4364]) (.split 0 1617 (.assign 0 1 [403349,394517,322613] [0,-8832,-80736]) (.split 6 3597 (.split 3 3201 (.assign 2 4 [153586,193768,186558,186558,186558,157175] [-21985,0,-7210,-7210,-7210,-18396]) (.assign 3 9 [118063,118063,142060,142060,157038,173832,123162,123162,123162,123162,123162] [-55769,-55769,-31772,-31772,-16794,0,-50670,-50670,-50670,-50670,-50670])) (.split 7 3696 (.assign 2 4 [156647,186084,182716,182716,180010,180010] [-29437,0,-3368,-3368,-6074,-6074]) (.assign 4 8 [67393,91390,106368,111879,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-11283,0,0,0,0,0,0]))))) (.assign 2 5 [101323,182886,181117,181117,175372,175372,91990] [-30089,0,-1769,-1769,-7514,-7514,-39422]))) (.assign 4 8 [67393,106368,106368,106368,116415,116415,116415,116415,116415,116415] [-49022,-10047,-10047,-10047,0,0,0,0,0,0]))))) (.assign 2 5 [135851,164649,169755,169755,169755,169755,102360] [-16486,-5106,0,0,0,0,-49977])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1929 : check table5 jZ784 jZ1928 = true := by decide

def jZ786 : Box := packedBox #[1000,1000,2211,2607,3201,3399,3399,3795,3795] #[1815,1815,2607,3399,3795,3795,3795,4216,4216]
theorem jZ787 : goRight jZ782 7 3795 = jZ786 :=
  box_congr _ _ (by decide) (by decide)

def jZ788 : Box := packedBox #[1000,1000,2211,2607,3201,3399,3399,3795,3795] #[1815,1815,2607,3399,3498,3795,3795,4216,4216]
theorem jZ789 : goLeft jZ786 4 3498 = jZ788 :=
  box_congr _ _ (by decide) (by decide)

def jZ790 : Box := packedBox #[1000,1000,2211,2607,3201,3399,3399,3795,3795] #[1419,1419,2607,3399,3498,3795,3795,4216,4216]
theorem jZ791 : goLeft jZ788 1 1419 = jZ790 :=
  box_congr _ _ (by decide) (by decide)

def jZ1934 : Tree := .split 0 1221 (.radial) (.assign 0 1 [497582,497582,264815] [0,0,-232767])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1935 : check table5 jZ790 jZ1934 = true := by decide

def jZ792 : Box := packedBox #[1000,1419,2211,2607,3201,3399,3399,3795,3795] #[1815,1815,2607,3399,3498,3795,3795,4216,4216]
theorem jZ793 : goRight jZ788 1 1419 = jZ792 :=
  box_congr _ _ (by decide) (by decide)

def jZ794 : Box := packedBox #[1000,1419,2211,2607,3201,3399,3399,3795,3795] #[1815,1815,2607,3399,3498,3795,3795,3993,3993]
theorem jZ795 : goLeft jZ792 8 3993 = jZ794 :=
  box_congr _ _ (by decide) (by decide)

def jZ1938 : Tree := .assign 2 5 [112506,158312,180215,174985,174985,153797,153797] [-56142,-10336,0,-5230,-5230,-14851,-14851]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1939 : check table5 jZ794 jZ1938 = true := by decide

def jZ796 : Box := packedBox #[1000,1419,2211,2607,3201,3399,3399,3795,3993] #[1815,1815,2607,3399,3498,3795,3795,4216,4216]
theorem jZ797 : goRight jZ792 8 3993 = jZ796 :=
  box_congr _ _ (by decide) (by decide)

def jZ798 : Box := packedBox #[1000,1419,2211,2607,3201,3399,3399,3795,3993] #[1419,1815,2607,3399,3498,3795,3795,4216,4216]
theorem jZ799 : goLeft jZ796 0 1419 = jZ798 :=
  box_congr _ _ (by decide) (by decide)

def jZ800 : Box := packedBox #[1000,1419,2211,2607,3201,3399,3399,3795,3993] #[1419,1815,2409,3399,3498,3795,3795,4216,4216]
theorem jZ801 : goLeft jZ798 2 2409 = jZ800 :=
  box_congr _ _ (by decide) (by decide)

def jZ1944 : Tree := .assign 0 1 [418646,418218,302328] [0,-428,-116318]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1945 : check table5 jZ800 jZ1944 = true := by decide

def jZ802 : Box := packedBox #[1000,1419,2409,2607,3201,3399,3399,3795,3993] #[1419,1815,2607,3399,3498,3795,3795,4216,4216]
theorem jZ803 : goRight jZ798 2 2409 = jZ802 :=
  box_congr _ _ (by decide) (by decide)

def jZ804 : Box := packedBox #[1000,1419,2409,2607,3201,3399,3399,3795,3993] #[1419,1815,2607,3003,3498,3795,3795,4216,4216]
theorem jZ805 : goLeft jZ802 3 3003 = jZ804 :=
  box_congr _ _ (by decide) (by decide)

def jZ806 : Box := packedBox #[1000,1419,2409,2607,3201,3399,3399,3795,3993] #[1419,1815,2607,3003,3498,3795,3795,4092,4092]
theorem jZ807 : goLeft jZ804 8 4092 = jZ806 :=
  box_congr _ _ (by decide) (by decide)

def jZ1950 : Tree := .assign 2 5 [131175,152577,180215,174985,174985,141830,141830] [-31738,-10336,0,-5230,-5230,-21083,-21083]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1951 : check table5 jZ806 jZ1950 = true := by decide

def jZ808 : Box := packedBox #[1000,1419,2409,2607,3201,3399,3399,3795,4092] #[1419,1815,2607,3003,3498,3795,3795,4216,4216]
theorem jZ809 : goRight jZ804 8 4092 = jZ808 :=
  box_congr _ _ (by decide) (by decide)

def jZ810 : Box := packedBox #[1000,1419,2409,2607,3201,3399,3399,3795,4092] #[1419,1815,2607,3003,3498,3795,3795,3993,4216]
theorem jZ811 : goLeft jZ808 7 3993 = jZ810 :=
  box_congr _ _ (by decide) (by decide)

def jZ1954 : Tree := .split 6 3597 (.assign 2 5 [133369,162167,184070,181709,181709,143461,103195] [-17321,0,0,-2361,-2361,-18706,-47495]) (.assign 4 8 [67393,91390,106368,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-19213,-9166,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1955 : check table5 jZ810 jZ1954 = true := by decide

def jZ812 : Box := packedBox #[1000,1419,2409,2607,3201,3399,3399,3993,4092] #[1419,1815,2607,3003,3498,3795,3795,4216,4216]
theorem jZ813 : goRight jZ808 7 3993 = jZ812 :=
  box_congr _ _ (by decide) (by decide)

def jZ814 : Box := packedBox #[1000,1419,2409,2607,3201,3399,3399,3993,4092] #[1419,1815,2607,3003,3498,3597,3795,4216,4216]
theorem jZ815 : goLeft jZ812 5 3597 = jZ814 :=
  box_congr _ _ (by decide) (by decide)

def jZ1958 : Tree := .split 0 1221 (.split 1 1617 (.assign 0 1 [491244,525570,274716] [-34326,0,-250854]) (.split 6 3597 (.split 4 3333 (.split 3 2805 (.split 7 4092 (.split 0 1122 (.split 2 2508 (.assign 0 1 [456499,474021,289802] [-17522,0,-184219]) (.assign 2 5 [150315,162690,190328,184838,184838,133181,113408] [-11111,-1687,0,-5490,-5490,-31196,-48018])) (.split 2 2508 (.assign 0 1 [443208,450203,289802] [-6995,0,-160401]) (.assign 2 5 [150315,162690,190328,184838,184838,133181,113408] [-11111,-1687,0,-5490,-5490,-31196,-48018]))) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0])) (.split 7 4092 (.assign 2 5 [130010,176281,190328,184838,184838,145085,120867] [-34993,0,0,-5490,-5490,-31196,-44136]) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0]))) (.assign 4 8 [84754,91390,91390,123162,125581,125581,125581,125581,125581,125581] [-40827,-34191,-34191,-2419,0,0,0,0,0,0])) (.assign 4 8 [67393,91390,106368,123162,125581,125581,125581,125581,125581,125581] [-58188,-34191,-19213,-2419,0,0,0,0,0,0]))) (.split 6 3597 (.split 3 2805 (.split 4 3333 (.split 1 1617 (.split 0 1320 (.assign 0 1 [473158,483059,274716] [-9901,0,-208343]) (.assign 0 2 [265697,274716,274716,230296] [-3942,0,0,-39343])) (.split 7 4092 (.split 6 3498 (.split 2 2508 (.assign 0 2 [260595,289802,289802,215622] [-1596,0,0,-46569]) (.assign 2 5 [152524,164899,192537,188553,188553,131494,111721] [-9424,0,0,-3984,-3984,-33405,-50227])) (.assign 4 8 [67393,91390,99654,123162,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-2419,0,0,0,0,0,0])) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0]))) (.assign 4 8 [84754,91390,91390,123162,125581,125581,125581,125581,125581,125581] [-40827,-34191,-34191,-2419,0,0,0,0,0,0])) (.split 7 4092 (.assign 2 5 [123752,170023,184070,181709,181709,145085,120867] [-34993,0,0,-2361,-2361,-24938,-37878]) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0]))) (.assign 4 8 [67393,91390,106368,123162,125581,125581,125581,125581,125581,125581] [-58188,-34191,-19213,-2419,0,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1959 : check table5 jZ814 jZ1958 = true := by decide

def jZ816 : Box := packedBox #[1000,1419,2409,2607,3201,3597,3597,3993,4092] #[1419,1815,2607,3003,3498,3795,3795,4216,4216]
theorem jZ817 : goRight jZ812 5 3597 = jZ816 :=
  box_congr _ _ (by decide) (by decide)

def jZ1960 : Tree := .assign 4 8 [67393,106368,106368,123162,125581,125581,125581,125581,125581,125581] [-58188,-19213,-19213,-2419,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1961 : check table5 jZ816 jZ1960 = true := by decide

def jZ1956 : Tree := .split 5 3597 jZ1958 jZ1960

theorem jZ1957 : check table5 jZ812 jZ1956 = true := by
  rw [jZ1956,check,Bool.and_eq_true,jZ815,jZ817]
  exact ⟨jZ1959,jZ1961⟩

def jZ1952 : Tree := .split 7 3993 jZ1954 jZ1956

theorem jZ1953 : check table5 jZ808 jZ1952 = true := by
  rw [jZ1952,check,Bool.and_eq_true,jZ811,jZ813]
  exact ⟨jZ1955,jZ1957⟩

def jZ1948 : Tree := .split 8 4092 jZ1950 jZ1952

theorem jZ1949 : check table5 jZ804 jZ1948 = true := by
  rw [jZ1948,check,Bool.and_eq_true,jZ807,jZ809]
  exact ⟨jZ1951,jZ1953⟩

def jZ818 : Box := packedBox #[1000,1419,2409,3003,3201,3399,3399,3795,3993] #[1419,1815,2607,3399,3498,3795,3795,4216,4216]
theorem jZ819 : goRight jZ802 3 3003 = jZ818 :=
  box_congr _ _ (by decide) (by decide)

def jZ1962 : Tree := .split 6 3597 (.assign 2 5 [119221,176811,184070,181709,181709,143464,143464] [-57590,0,0,-2361,-2361,-33347,-33347]) (.assign 4 8 [67393,91390,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-6747,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1963 : check table5 jZ818 jZ1962 = true := by decide

def jZ1946 : Tree := .split 3 3003 jZ1948 jZ1962

theorem jZ1947 : check table5 jZ802 jZ1946 = true := by
  rw [jZ1946,check,Bool.and_eq_true,jZ805,jZ819]
  exact ⟨jZ1949,jZ1963⟩

def jZ1942 : Tree := .split 2 2409 jZ1944 jZ1946

theorem jZ1943 : check table5 jZ798 jZ1942 = true := by
  rw [jZ1942,check,Bool.and_eq_true,jZ801,jZ803]
  exact ⟨jZ1945,jZ1947⟩

def jZ820 : Box := packedBox #[1419,1419,2211,2607,3201,3399,3399,3795,3993] #[1815,1815,2607,3399,3498,3795,3795,4216,4216]
theorem jZ821 : goRight jZ796 0 1419 = jZ820 :=
  box_congr _ _ (by decide) (by decide)

def jZ822 : Box := packedBox #[1419,1419,2211,2607,3201,3399,3399,3795,3993] #[1815,1815,2607,3399,3498,3597,3795,4216,4216]
theorem jZ823 : goLeft jZ820 5 3597 = jZ822 :=
  box_congr _ _ (by decide) (by decide)

def jZ824 : Box := packedBox #[1419,1419,2211,2607,3201,3399,3399,3795,3993] #[1815,1815,2607,3003,3498,3597,3795,4216,4216]
theorem jZ825 : goLeft jZ822 3 3003 = jZ824 :=
  box_congr _ _ (by decide) (by decide)

def jZ1968 : Tree := .split 3 2805 (.assign 0 2 [274716,274716,274716,235373] [0,0,0,-39343]) (.split 7 3993 (.split 2 2409 (.split 6 3597 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716])) (.assign 4 8 [67393,91390,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-6747,0,0,0,0,0,0])) (.assign 2 5 [125996,172267,183091,181709,174985,157915,117649] [-31775,-3375,0,-1382,-8106,-17727,-40122])) (.split 6 3597 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.assign 0 2 [301900,301900,301900,212184] [0,0,0,-89716])) (.split 7 4092 (.assign 2 5 [123752,170023,184070,181709,181709,145085,120867] [-34993,0,0,-2361,-2361,-24938,-37878]) (.assign 4 8 [67393,91390,91390,125581,125581,125581,125581,125581,125581,125581] [-58188,-34191,-34191,0,0,0,0,0,0,0]))) (.assign 4 8 [67393,91390,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,0,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1969 : check table5 jZ824 jZ1968 = true := by decide

def jZ826 : Box := packedBox #[1419,1419,2211,3003,3201,3399,3399,3795,3993] #[1815,1815,2607,3399,3498,3597,3795,4216,4216]
theorem jZ827 : goRight jZ822 3 3003 = jZ826 :=
  box_congr _ _ (by decide) (by decide)

def jZ1970 : Tree := .split 3 3201 (.split 7 3993 (.split 2 2409 (.split 6 3597 (.split 8 4092 (.assign 2 5 [98426,180172,184070,181709,181709,161466,135881] [-63811,0,0,-2361,-2361,-18706,-26356]) (.split 1 1617 (.assign 0 1 [424381,424381,308064] [0,0,-116317]) (.split 6 3498 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 1 1716 (.assign 0 1 [396000,396000,305276] [0,0,-90724]) (.assign 0 5 [125565,152952,211811,225291,190993,190993,190993] [-99726,-72339,-13480,0,-34298,-34298,-34298]))) (.assign 4 8 [67393,91390,99654,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-9166,0,0,0,0,0,0])))) (.assign 4 8 [67393,91390,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-6747,0,0,0,0,0,0])) (.assign 2 5 [121603,179193,183091,181709,174985,161466,121200] [-35326,0,0,-1382,-8106,-17727,-35729])) (.split 6 3597 (.split 2 2409 (.split 0 1617 (.assign 0 1 [400681,394517,308064] [0,-6164,-92617]) (.split 4 3333 (.split 4 3267 (.assign 0 3 [301900,301900,340755,211811,197006] [-38855,-38855,0,-128944,-143749]) (.assign 4 8 [76909,91390,91390,123162,123162,123162,123162,123162,123162,123162] [-46253,-31772,-31772,0,0,0,0,0,0,0])) (.assign 4 8 [84754,91390,91390,123162,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,0,0,0,0,0,0,0]))) (.assign 2 5 [119221,176811,184070,181709,181709,143464,143464] [-57590,0,0,-2361,-2361,-33347,-33347])) (.assign 4 8 [67393,91390,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,0,0,0,0,0,0,0]))) (.assign 3 9 [103430,103430,127427,127427,152452,159199,123162,123162,123162,123162,123162] [-55769,-55769,-31772,-31772,-6747,0,-36037,-36037,-36037,-36037,-36037])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1971 : check table5 jZ826 jZ1970 = true := by decide

def jZ1966 : Tree := .split 3 3003 jZ1968 jZ1970

theorem jZ1967 : check table5 jZ822 jZ1966 = true := by
  rw [jZ1966,check,Bool.and_eq_true,jZ825,jZ827]
  exact ⟨jZ1969,jZ1971⟩

def jZ828 : Box := packedBox #[1419,1419,2211,2607,3201,3597,3597,3795,3993] #[1815,1815,2607,3399,3498,3795,3795,4216,4216]
theorem jZ829 : goRight jZ820 5 3597 = jZ828 :=
  box_congr _ _ (by decide) (by decide)

def jZ1972 : Tree := .assign 4 8 [67393,106368,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-16794,-16794,-6747,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1973 : check table5 jZ828 jZ1972 = true := by decide

def jZ1964 : Tree := .split 5 3597 jZ1966 jZ1972

theorem jZ1965 : check table5 jZ820 jZ1964 = true := by
  rw [jZ1964,check,Bool.and_eq_true,jZ823,jZ829]
  exact ⟨jZ1967,jZ1973⟩

def jZ1940 : Tree := .split 0 1419 jZ1942 jZ1964

theorem jZ1941 : check table5 jZ796 jZ1940 = true := by
  rw [jZ1940,check,Bool.and_eq_true,jZ799,jZ821]
  exact ⟨jZ1943,jZ1965⟩

def jZ1936 : Tree := .split 8 3993 jZ1938 jZ1940

theorem jZ1937 : check table5 jZ792 jZ1936 = true := by
  rw [jZ1936,check,Bool.and_eq_true,jZ795,jZ797]
  exact ⟨jZ1939,jZ1941⟩

def jZ1932 : Tree := .split 1 1419 jZ1934 jZ1936

theorem jZ1933 : check table5 jZ788 jZ1932 = true := by
  rw [jZ1932,check,Bool.and_eq_true,jZ791,jZ793]
  exact ⟨jZ1935,jZ1937⟩

def jZ830 : Box := packedBox #[1000,1000,2211,2607,3498,3498,3498,3795,3795] #[1815,1815,2607,3399,3795,3795,3795,4216,4216]
theorem jZ831 : goRight jZ786 4 3498 = jZ830 :=
  box_congr _ _ (by decide) (by decide)

def jZ1974 : Tree := .assign 4 8 [99654,99654,99654,116415,116415,116415,116415,116415,116415,116415] [-16761,-16761,-16761,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1975 : check table5 jZ830 jZ1974 = true := by decide

def jZ1930 : Tree := .split 4 3498 jZ1932 jZ1974

theorem jZ1931 : check table5 jZ786 jZ1930 = true := by
  rw [jZ1930,check,Bool.and_eq_true,jZ789,jZ831]
  exact ⟨jZ1933,jZ1975⟩

def jZ1926 : Tree := .split 7 3795 jZ1928 jZ1930

theorem jZ1927 : check table5 jZ782 jZ1926 = true := by
  rw [jZ1926,check,Bool.and_eq_true,jZ785,jZ787]
  exact ⟨jZ1929,jZ1931⟩

def jZ1922 : Tree := .split 2 2211 jZ1924 jZ1926

theorem jZ1923 : check table5 jZ778 jZ1922 = true := by
  rw [jZ1922,check,Bool.and_eq_true,jZ781,jZ783]
  exact ⟨jZ1925,jZ1927⟩

def jZ1878 : Tree := .split 4 3201 jZ1880 jZ1922

theorem jZ1879 : check table5 jZ734 jZ1878 = true := by
  rw [jZ1878,check,Bool.and_eq_true,jZ737,jZ779]
  exact ⟨jZ1881,jZ1923⟩

def jZ832 : Box := packedBox #[1000,1000,1815,2607,2607,3399,3795,3795,3795] #[1815,1815,2607,3399,3795,3795,4216,4216,4216]
theorem jZ833 : goRight jZ732 6 3795 = jZ832 :=
  box_congr _ _ (by decide) (by decide)

def jZ1976 : Tree := .assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1977 : check table5 jZ832 jZ1976 = true := by decide

def jZ1876 : Tree := .split 6 3795 jZ1878 jZ1976

theorem jZ1877 : check table5 jZ732 jZ1876 = true := by
  rw [jZ1876,check,Bool.and_eq_true,jZ735,jZ833]
  exact ⟨jZ1879,jZ1977⟩

def jZ834 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3399,3795] #[2607,2607,2607,3399,3795,3795,4216,4216,4216]
theorem jZ835 : goRight jZ730 1 1815 = jZ834 :=
  box_congr _ _ (by decide) (by decide)

def jZ836 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3399,3795] #[2607,2607,2607,3399,3795,3795,3795,4216,4216]
theorem jZ837 : goLeft jZ834 6 3795 = jZ836 :=
  box_congr _ _ (by decide) (by decide)

def jZ838 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3399,3795] #[1815,2607,2607,3399,3795,3795,3795,4216,4216]
theorem jZ839 : goLeft jZ836 0 1815 = jZ838 :=
  box_congr _ _ (by decide) (by decide)

def jZ840 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3399,3795] #[1815,2607,2607,3399,3597,3597,3795,4216,4216]
theorem jZ841 : goLeft jZ838 5 3597 = jZ840 :=
  box_congr _ _ (by decide) (by decide)

def jZ842 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3399,3795] #[1815,2607,2607,3102,3102,3597,3795,4216,4216]
theorem jZ843 : goLeft jZ840 4 3102 = jZ842 :=
  box_congr _ _ (by decide) (by decide)

def jZ844 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3399,3795] #[1419,2607,2607,3102,3102,3597,3795,4216,4216]
theorem jZ845 : goLeft jZ842 0 1419 = jZ844 :=
  box_congr _ _ (by decide) (by decide)

def jZ846 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3399,3795] #[1419,2607,2607,3102,3102,3597,3795,3795,4216]
theorem jZ847 : goLeft jZ844 7 3795 = jZ846 :=
  box_congr _ _ (by decide) (by decide)

def jZ848 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3399,3795] #[1419,2607,2607,3102,3102,3597,3597,3597,4216]
theorem jZ849 : goLeft jZ846 7 3597 = jZ848 :=
  box_congr _ _ (by decide) (by decide)

def jZ1992 : Tree := .assign 1 5 [139528,139528,208959,208959,183151,183151,183151] [-69431,-69431,0,0,-25808,-25808,-25808]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1993 : check table5 jZ848 jZ1992 = true := by decide

def jZ850 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3597,3795] #[1419,2607,2607,3102,3102,3597,3795,3795,4216]
theorem jZ851 : goRight jZ846 7 3597 = jZ850 :=
  box_congr _ _ (by decide) (by decide)

def jZ852 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3597,3795] #[1419,2211,2211,3102,3102,3597,3795,3795,4216]
theorem jZ853 : goLeft jZ850 2 2211 = jZ852 :=
  box_congr _ _ (by decide) (by decide)

def jZ1996 : Tree := .split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 4 2838 (.assign 1 5 [169638,169638,229241,229241,183151,142489,142489] [-37443,-37443,0,0,-46090,-64592,-64592]) (.split 3 2838 (.assign 1 5 [157250,157250,216853,220726,187024,146362,146362] [-41316,-41316,-3873,0,-33702,-52204,-52204]) (.assign 1 5 [141570,141570,208959,208959,187024,146362,146362] [-41316,-41316,0,0,-21935,-36524,-36524])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ1997 : check table5 jZ852 jZ1996 = true := by decide

def jZ854 : Box := packedBox #[1000,1815,2211,2607,2607,3399,3399,3597,3795] #[1419,2607,2607,3102,3102,3597,3795,3795,4216]
theorem jZ855 : goRight jZ850 2 2211 = jZ854 :=
  box_congr _ _ (by decide) (by decide)

def jZ856 : Box := packedBox #[1000,1815,2211,2607,2607,3399,3399,3597,3795] #[1419,2607,2607,2838,2838,3597,3795,3795,4216]
theorem jZ857 : goLeft jZ854 4 2838 = jZ856 :=
  box_congr _ _ (by decide) (by decide)

def jZ2000 : Tree := .assign 0 3 [163017,250618,250618,237983,237983] [-87601,0,0,-12635,-12635]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2001 : check table5 jZ856 jZ2000 = true := by decide

def jZ858 : Box := packedBox #[1000,1815,2211,2607,2838,3399,3399,3597,3795] #[1419,2607,2607,3102,3102,3597,3795,3795,4216]
theorem jZ859 : goRight jZ854 4 2838 = jZ858 :=
  box_congr _ _ (by decide) (by decide)

def jZ860 : Box := packedBox #[1000,1815,2211,2607,2838,3399,3399,3597,3795] #[1419,2211,2607,3102,3102,3597,3795,3795,4216]
theorem jZ861 : goLeft jZ858 1 2211 = jZ860 :=
  box_congr _ _ (by decide) (by decide)

def jZ2004 : Tree := .split 8 3993 (.assign 2 5 [133432,179238,187024,188192,173603,173603,136068] [-38413,-8954,-1168,0,-14589,-14589,-35777]) (.split 3 2838 (.split 6 3597 (.assign 2 4 [161368,190827,194700,187024,187024,157641] [-22451,-3873,0,-7676,-7676,-26178]) (.split 0 1221 (.split 7 3696 (.assign 1 5 [126428,193241,216853,220726,187024,173024,173024] [-89264,-22451,-3873,0,-33702,-42668,-42668]) (.split 2 2409 (.split 8 4092 (.assign 2 5 [119814,179238,187024,188192,173603,173603,110483] [-38413,-8954,-1168,0,-14589,-14589,-47744]) (.split 1 2013 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 1 5 [157250,187394,216853,220726,187024,157641,157641] [-52595,-22451,-3873,0,-33702,-52204,-52204]))) (.assign 2 5 [150440,179238,187024,188192,173603,173603,106208] [-20334,-8954,-1168,0,-14589,-14589,-64566]))) (.split 2 2409 (.split 1 2013 (.assign 0 3 [199764,297149,293671,247194,154145] [-42422,0,-3478,-49955,-88041]) (.assign 1 5 [157250,187394,216853,220726,187024,157641,157641] [-52595,-22451,-3873,0,-33702,-52204,-52204])) (.assign 2 5 [150440,179238,187024,188192,173603,173603,106208] [-20334,-8954,-1168,0,-14589,-14589,-64566])))) (.split 1 2013 (.split 0 1221 (.split 2 2409 (.split 6 3597 (.assign 2 4 [157455,194700,194700,187024,187024,157641] [-22451,0,0,-7676,-7676,-22265]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [138515,187024,187024,188192,173603,173603,106208] [-20334,-1168,-1168,0,-14589,-14589,-52641])) (.split 4 2970 (.assign 0 3 [208923,273712,274925,229954,229954] [-66002,-1213,0,-44971,-44971]) (.split 6 3597 (.assign 2 4 [157778,195023,195346,187347,187347,157964] [-22774,-323,0,-7999,-7999,-22588]) (.split 6 3696 (.assign 2 4 [153404,190649,190972,187347,180267,164884] [-29694,-323,0,-3625,-10705,-18214]) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0]))))) (.assign 1 5 [141570,171714,208959,208959,187024,157641,157641] [-52595,-22451,0,0,-21935,-36524,-36524])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2005 : check table5 jZ860 jZ2004 = true := by decide

def jZ862 : Box := packedBox #[1000,2211,2211,2607,2838,3399,3399,3597,3795] #[1419,2607,2607,3102,3102,3597,3795,3795,4216]
theorem jZ863 : goRight jZ858 1 2211 = jZ862 :=
  box_congr _ _ (by decide) (by decide)

def jZ2006 : Tree := .assign 1 5 [179500,179500,208959,212832,187024,157641,157641] [-22451,-22451,-3873,0,-25808,-44310,-44310]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2007 : check table5 jZ862 jZ2006 = true := by decide

def jZ2002 : Tree := .split 1 2211 jZ2004 jZ2006

theorem jZ2003 : check table5 jZ858 jZ2002 = true := by
  rw [jZ2002,check,Bool.and_eq_true,jZ861,jZ863]
  exact ⟨jZ2005,jZ2007⟩

def jZ1998 : Tree := .split 4 2838 jZ2000 jZ2002

theorem jZ1999 : check table5 jZ854 jZ1998 = true := by
  rw [jZ1998,check,Bool.and_eq_true,jZ857,jZ859]
  exact ⟨jZ2001,jZ2003⟩

def jZ1994 : Tree := .split 2 2211 jZ1996 jZ1998

theorem jZ1995 : check table5 jZ850 jZ1994 = true := by
  rw [jZ1994,check,Bool.and_eq_true,jZ853,jZ855]
  exact ⟨jZ1997,jZ1999⟩

def jZ1990 : Tree := .split 7 3597 jZ1992 jZ1994

theorem jZ1991 : check table5 jZ846 jZ1990 = true := by
  rw [jZ1990,check,Bool.and_eq_true,jZ849,jZ851]
  exact ⟨jZ1993,jZ1995⟩

def jZ864 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3399,3795,3795] #[1419,2607,2607,3102,3102,3597,3795,4216,4216]
theorem jZ865 : goRight jZ844 7 3795 = jZ864 :=
  box_congr _ _ (by decide) (by decide)

def jZ2008 : Tree := .split 1 2211 (.split 2 2211 (.split 4 2838 (.assign 0 3 [201963,298775,298775,247194,247194] [-96812,0,0,-51581,-51581]) (.split 3 2838 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.assign 0 3 [201390,298775,298775,247194,154145] [-42422,0,0,-51581,-89667])) (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 8 3993 (.split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.assign 0 3 [233726,298775,298775,209108,209108] [-65049,0,0,-89667,-89667])) (.split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.assign 0 3 [233726,298775,298775,209108,209108] [-65049,0,0,-89667,-89667])))))) (.split 8 3993 (.assign 2 5 [137345,183151,183151,192105,173603,152415,152415] [-54760,-8954,-8954,0,-18502,-39690,-39690]) (.split 4 2838 (.assign 0 3 [180134,276946,267735,247194,247194] [-96812,0,-9211,-29752,-29752]) (.split 6 3597 (.split 3 2838 (.split 5 3498 (.assign 1 4 [151896,202749,216853,216853,177513,153666] [-39946,0,0,0,-25236,-38176]) (.assign 5 7 [99654,99654,116415,123162,127850,127850,127850,127850,127850] [-28196,-28196,-11435,-4688,0,0,0,0,0])) (.split 5 3498 (.assign 1 4 [143270,194123,208959,208959,177513,153666] [-39946,0,0,0,-16610,-29550]) (.assign 5 7 [99654,99654,116415,123162,127850,127850,127850,127850,127850] [-28196,-28196,-11435,-4688,0,0,0,0,0]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0]))))) (.assign 1 4 [190381,190381,208959,208959,164573,135190] [0,0,0,0,-25808,-55191])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2009 : check table5 jZ864 jZ2008 = true := by decide

def jZ1988 : Tree := .split 7 3795 jZ1990 jZ2008

theorem jZ1989 : check table5 jZ844 jZ1988 = true := by
  rw [jZ1988,check,Bool.and_eq_true,jZ847,jZ865]
  exact ⟨jZ1991,jZ2009⟩

def jZ866 : Box := packedBox #[1419,1815,1815,2607,2607,3399,3399,3399,3795] #[1815,2607,2607,3102,3102,3597,3795,4216,4216]
theorem jZ867 : goRight jZ842 0 1419 = jZ866 :=
  box_congr _ _ (by decide) (by decide)

def jZ2010 : Tree := .assign 0 3 [207310,250618,250618,209108,209108] [-43308,0,0,-41510,-41510]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2011 : check table5 jZ866 jZ2010 = true := by decide

def jZ1986 : Tree := .split 0 1419 jZ1988 jZ2010

theorem jZ1987 : check table5 jZ842 jZ1986 = true := by
  rw [jZ1986,check,Bool.and_eq_true,jZ845,jZ867]
  exact ⟨jZ1989,jZ2011⟩

def jZ868 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3399,3795] #[1815,2607,2607,3399,3597,3597,3795,4216,4216]
theorem jZ869 : goRight jZ840 4 3102 = jZ868 :=
  box_congr _ _ (by decide) (by decide)

def jZ870 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3399,3795] #[1815,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ871 : goLeft jZ868 7 3795 = jZ870 :=
  box_congr _ _ (by decide) (by decide)

def jZ872 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3399,3795] #[1419,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ873 : goLeft jZ870 0 1419 = jZ872 :=
  box_congr _ _ (by decide) (by decide)

def jZ874 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3399,3795] #[1419,2607,2607,3399,3597,3597,3597,3597,4216]
theorem jZ875 : goLeft jZ872 7 3597 = jZ874 :=
  box_congr _ _ (by decide) (by decide)

def jZ2018 : Tree := .assign 1 5 [117523,117523,186954,183151,183151,183151,183151] [-69431,-69431,0,-3803,-3803,-3803,-3803]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2019 : check table5 jZ874 jZ2018 = true := by decide

def jZ876 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3597,3795] #[1419,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ877 : goRight jZ872 7 3597 = jZ876 :=
  box_congr _ _ (by decide) (by decide)

def jZ878 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3597,3795] #[1419,2607,2607,3003,3597,3597,3795,3795,4216]
theorem jZ879 : goLeft jZ876 3 3003 = jZ878 :=
  box_congr _ _ (by decide) (by decide)

def jZ880 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3597,3795] #[1419,2211,2607,3003,3597,3597,3795,3795,4216]
theorem jZ881 : goLeft jZ878 1 2211 = jZ880 :=
  box_congr _ _ (by decide) (by decide)

def jZ882 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3597,3795] #[1419,2211,2211,3003,3597,3597,3795,3795,4216]
theorem jZ883 : goLeft jZ880 2 2211 = jZ882 :=
  box_congr _ _ (by decide) (by decide)

def jZ2026 : Tree := .split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 4 3333 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 3 2805 (.assign 0 2 [262288,298775,298775,214026] [0,0,0,-48262]) (.assign 3 4 [173631,182835,180143,176295,176295,159225] [-4685,0,-2692,-6540,-6540,-19091])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 5 [159417,159417,201831,203518,184838,150793,150793] [-28558,-28558,-1687,0,-18680,-37182,-37182])))) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 3 2805 (.assign 0 2 [262288,298775,298775,214026] [0,0,0,-48262]) (.assign 3 4 [165444,177451,177451,173603,173603,156533] [-1993,0,0,-3848,-3848,-10904])) (.split 6 3597 (.assign 1 5 [149511,149511,186954,183151,183151,183151,142489] [-37443,-37443,0,-3803,-3803,-3803,-44465]) (.assign 4 8 [84754,91390,106368,106368,123162,123162,123162,123162,123162,123162] [-38408,-31772,-16794,-16794,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2027 : check table5 jZ882 jZ2026 = true := by decide

def jZ884 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3597,3795] #[1419,2211,2607,3003,3597,3597,3795,3795,4216]
theorem jZ885 : goRight jZ880 2 2211 = jZ884 :=
  box_congr _ _ (by decide) (by decide)

def jZ886 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3597,3795] #[1419,2211,2607,3003,3597,3597,3795,3795,3993]
theorem jZ887 : goLeft jZ884 8 3993 = jZ886 :=
  box_congr _ _ (by decide) (by decide)

def jZ2030 : Tree := .assign 2 5 [124588,170394,179348,179348,173603,173603,136068] [-38413,-8954,0,0,-5745,-5745,-26933]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2031 : check table5 jZ886 jZ2030 = true := by decide

def jZ888 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3597,3993] #[1419,2211,2607,3003,3597,3597,3795,3795,4216]
theorem jZ889 : goRight jZ884 8 3993 = jZ888 :=
  box_congr _ _ (by decide) (by decide)

def jZ890 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3597,3993] #[1419,2211,2607,3003,3333,3597,3795,3795,4216]
theorem jZ891 : goLeft jZ888 4 3333 = jZ890 :=
  box_congr _ _ (by decide) (by decide)

def jZ892 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3597,3993] #[1419,2211,2607,3003,3333,3597,3597,3795,4216]
theorem jZ893 : goLeft jZ890 6 3597 = jZ892 :=
  box_congr _ _ (by decide) (by decide)

def jZ2036 : Tree := .assign 2 4 [159182,188641,190328,184838,184838,155455] [-20265,-1687,0,-5490,-5490,-23992]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2037 : check table5 jZ892 jZ2036 = true := by decide

def jZ894 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3597,3597,3993] #[1419,2211,2607,3003,3333,3597,3795,3795,4216]
theorem jZ895 : goRight jZ890 6 3597 = jZ894 :=
  box_congr _ _ (by decide) (by decide)

def jZ2038 : Tree := .split 0 1221 (.split 7 3696 (.assign 1 5 [111406,178219,201831,203518,184838,170838,170838] [-87078,-20265,-1687,0,-18680,-27646,-27646]) (.split 3 2805 (.split 8 4092 (.assign 2 5 [116460,175884,187530,184838,176295,176295,113175] [-41105,-11646,0,-2692,-11235,-11235,-44390]) (.split 2 2409 (.split 1 2013 (.split 4 3201 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 4 8 [67393,91390,106368,111879,125581,125581,125581,125581,125581,125581] [-58188,-34191,-19213,-13702,0,0,0,0,0,0])) (.assign 1 5 [144705,174849,204308,205995,184838,155455,155455] [-50409,-20265,-1687,0,-21157,-39659,-39659])) (.assign 2 5 [147086,175884,187530,184838,176295,176295,108900] [-23026,-11646,0,-2692,-11235,-11235,-61212]))) (.split 6 3696 (.split 2 2409 (.split 4 3201 (.assign 2 4 [152873,189293,189293,186558,179377,163994] [-28804,0,0,-2735,-9916,-17683]) (.assign 4 8 [67393,91390,106368,111879,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-11283,0,0,0,0,0,0])) (.assign 2 5 [138029,184300,188985,184838,180789,173022,105627] [-19753,-1412,0,-4147,-8196,-12690,-52155])) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0])))) (.split 7 3696 (.assign 1 5 [111406,178219,201831,203518,184838,170838,170838] [-87078,-20265,-1687,0,-18680,-27646,-27646]) (.split 3 2805 (.split 8 4092 (.assign 2 5 [116460,175884,187530,184838,176295,176295,113175] [-41105,-11646,0,-2692,-11235,-11235,-44390]) (.split 2 2409 (.split 1 2013 (.assign 0 2 [261557,293671,293671,214026] [0,0,0,-47531]) (.assign 1 5 [144705,174849,204308,205995,184838,155455,155455] [-50409,-20265,-1687,0,-21157,-39659,-39659])) (.assign 2 5 [147086,175884,187530,184838,176295,176295,108900] [-23026,-11646,0,-2692,-11235,-11235,-61212]))) (.split 6 3696 (.split 2 2409 (.split 4 3201 (.assign 2 4 [152873,189293,189293,186558,179377,163994] [-28804,0,0,-2735,-9916,-17683]) (.assign 4 8 [67393,91390,106368,111879,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-11283,0,0,0,0,0,0])) (.assign 2 5 [138029,184300,188985,184838,180789,173022,105627] [-19753,-1412,0,-4147,-8196,-12690,-52155])) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2039 : check table5 jZ894 jZ2038 = true := by decide

def jZ2034 : Tree := .split 6 3597 jZ2036 jZ2038

theorem jZ2035 : check table5 jZ890 jZ2034 = true := by
  rw [jZ2034,check,Bool.and_eq_true,jZ893,jZ895]
  exact ⟨jZ2037,jZ2039⟩

def jZ896 : Box := packedBox #[1000,1815,2211,2607,3333,3399,3399,3597,3993] #[1419,2211,2607,3003,3597,3597,3795,3795,4216]
theorem jZ897 : goRight jZ888 4 3333 = jZ896 :=
  box_congr _ _ (by decide) (by decide)

def jZ2040 : Tree := .split 7 3696 (.assign 1 5 [96529,163342,186954,183151,183151,169151,169151] [-85391,-18578,0,-3803,-3803,-12769,-12769]) (.assign 4 8 [84754,91390,91390,111879,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,-11283,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2041 : check table5 jZ896 jZ2040 = true := by decide

def jZ2032 : Tree := .split 4 3333 jZ2034 jZ2040

theorem jZ2033 : check table5 jZ888 jZ2032 = true := by
  rw [jZ2032,check,Bool.and_eq_true,jZ891,jZ897]
  exact ⟨jZ2035,jZ2041⟩

def jZ2028 : Tree := .split 8 3993 jZ2030 jZ2032

theorem jZ2029 : check table5 jZ884 jZ2028 = true := by
  rw [jZ2028,check,Bool.and_eq_true,jZ887,jZ889]
  exact ⟨jZ2031,jZ2033⟩

def jZ2024 : Tree := .split 2 2211 jZ2026 jZ2028

theorem jZ2025 : check table5 jZ880 jZ2024 = true := by
  rw [jZ2024,check,Bool.and_eq_true,jZ883,jZ885]
  exact ⟨jZ2027,jZ2029⟩

def jZ898 : Box := packedBox #[1000,2211,2211,2607,3102,3399,3399,3597,3795] #[1419,2607,2607,3003,3597,3597,3795,3795,4216]
theorem jZ899 : goRight jZ878 1 2211 = jZ898 :=
  box_congr _ _ (by decide) (by decide)

def jZ2042 : Tree := .assign 1 5 [157495,157495,186954,183151,183151,153768,153768] [-18578,-18578,0,-3803,-3803,-22305,-22305]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2043 : check table5 jZ898 jZ2042 = true := by decide

def jZ2022 : Tree := .split 1 2211 jZ2024 jZ2042

theorem jZ2023 : check table5 jZ878 jZ2022 = true := by
  rw [jZ2022,check,Bool.and_eq_true,jZ881,jZ899]
  exact ⟨jZ2025,jZ2043⟩

def jZ900 : Box := packedBox #[1000,1815,1815,3003,3102,3399,3399,3597,3795] #[1419,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ901 : goRight jZ876 3 3003 = jZ900 :=
  box_congr _ _ (by decide) (by decide)

def jZ902 : Box := packedBox #[1000,1815,1815,3003,3102,3399,3399,3597,3795] #[1419,2211,2607,3399,3597,3597,3795,3795,4216]
theorem jZ903 : goLeft jZ900 1 2211 = jZ902 :=
  box_congr _ _ (by decide) (by decide)

def jZ904 : Box := packedBox #[1000,1815,1815,3003,3102,3399,3399,3597,3795] #[1419,2211,2211,3399,3597,3597,3795,3795,4216]
theorem jZ905 : goLeft jZ902 2 2211 = jZ904 :=
  box_congr _ _ (by decide) (by decide)

def jZ2048 : Tree := .split 8 3993 (.assign 3 4 [175173,177451,177451,173603,173603,161466] [0,0,0,-3848,-3848,-13707]) (.split 4 3333 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 6 3597 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.assign 1 5 [154862,154862,193992,193992,184838,184838,144176] [-39130,-39130,0,0,-9154,-9154,-49816])) (.split 7 3696 (.assign 3 4 [183106,187160,183013,180789,180789,143464] [0,0,-4147,-6371,-6371,-39642]) (.split 2 2013 (.assign 0 1 [433445,382197,382197] [0,-51248,-51248]) (.split 8 4092 (.assign 3 4 [179811,182835,180143,176295,176295,154739] [-923,0,-2692,-6540,-6540,-25995]) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 5 [140855,140855,193992,193992,184838,150793,150793] [-28558,-28558,0,0,-9154,-18620,-18620])))))))) (.split 8 4092 (.assign 3 4 [170064,177451,177451,173603,173603,153816] [0,0,0,-3848,-3848,-16248]) (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 6 3597 (.assign 1 5 [150072,150072,188076,183712,183712,183712,143050] [-38004,-38004,0,-4364,-4364,-4364,-45026]) (.assign 4 8 [84754,91390,106368,106368,125581,125581,125581,125581,125581,125581] [-40827,-34191,-19213,-19213,0,0,0,0,0,0]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2049 : check table5 jZ904 jZ2048 = true := by decide

def jZ906 : Box := packedBox #[1000,1815,2211,3003,3102,3399,3399,3597,3795] #[1419,2211,2607,3399,3597,3597,3795,3795,4216]
theorem jZ907 : goRight jZ902 2 2211 = jZ906 :=
  box_congr _ _ (by decide) (by decide)

def jZ2050 : Tree := .split 8 3993 (.assign 2 5 [119075,182886,181117,181117,175372,175372,137837] [-40182,0,-1769,-1769,-7514,-7514,-21420]) (.split 4 3333 (.split 1 2013 (.split 0 1221 (.split 2 2409 (.split 6 3597 (.assign 2 4 [150146,190328,190328,184838,184838,155455] [-20265,0,0,-5490,-5490,-14956]) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [129017,186607,187530,184838,176295,176295,108900] [-23026,-923,0,-2692,-11235,-11235,-43143])) (.split 2 2409 (.split 6 3597 (.assign 2 4 [150146,190328,190328,184838,184838,155455] [-20265,0,0,-5490,-5490,-14956]) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 2 5 [105044,186607,187530,184838,176295,176295,92913] [-31012,-923,0,-2692,-11235,-11235,-43143]))) (.assign 2 5 [129017,186607,187530,184838,176295,176295,108900] [-23026,-923,0,-2692,-11235,-11235,-43143]))) (.assign 1 5 [123666,153810,193992,193992,184838,155455,155455] [-50409,-20265,0,0,-9154,-18620,-18620])) (.split 7 3696 (.assign 1 5 [91826,158639,188076,183712,183712,169712,169712] [-85952,-19139,0,-4364,-4364,-8066,-8066]) (.assign 4 8 [84754,91390,91390,111879,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,-11283,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2051 : check table5 jZ906 jZ2050 = true := by decide

def jZ2046 : Tree := .split 2 2211 jZ2048 jZ2050

theorem jZ2047 : check table5 jZ902 jZ2046 = true := by
  rw [jZ2046,check,Bool.and_eq_true,jZ905,jZ907]
  exact ⟨jZ2049,jZ2051⟩

def jZ908 : Box := packedBox #[1000,2211,2211,3003,3102,3399,3399,3597,3795] #[1419,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ909 : goRight jZ900 1 2211 = jZ908 :=
  box_congr _ _ (by decide) (by decide)

def jZ2052 : Tree := .assign 1 5 [147894,147894,188076,183712,183712,154329,154329] [-19139,-19139,0,-4364,-4364,-12704,-12704]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2053 : check table5 jZ908 jZ2052 = true := by decide

def jZ2044 : Tree := .split 1 2211 jZ2046 jZ2052

theorem jZ2045 : check table5 jZ900 jZ2044 = true := by
  rw [jZ2044,check,Bool.and_eq_true,jZ903,jZ909]
  exact ⟨jZ2047,jZ2053⟩

def jZ2020 : Tree := .split 3 3003 jZ2022 jZ2044

theorem jZ2021 : check table5 jZ876 jZ2020 = true := by
  rw [jZ2020,check,Bool.and_eq_true,jZ879,jZ901]
  exact ⟨jZ2023,jZ2045⟩

def jZ2016 : Tree := .split 7 3597 jZ2018 jZ2020

theorem jZ2017 : check table5 jZ872 jZ2016 = true := by
  rw [jZ2016,check,Bool.and_eq_true,jZ875,jZ877]
  exact ⟨jZ2019,jZ2021⟩

def jZ910 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3399,3795] #[1815,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ911 : goRight jZ870 0 1419 = jZ910 :=
  box_congr _ _ (by decide) (by decide)

def jZ912 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3399,3795] #[1815,2607,2607,3399,3597,3597,3597,3597,4216]
theorem jZ913 : goLeft jZ910 7 3597 = jZ912 :=
  box_congr _ _ (by decide) (by decide)

def jZ2056 : Tree := .assign 1 5 [117523,117523,186954,183151,183151,183151,183151] [-69431,-69431,0,-3803,-3803,-3803,-3803]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2057 : check table5 jZ912 jZ2056 = true := by decide

def jZ914 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3597,3795] #[1815,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ915 : goRight jZ910 7 3597 = jZ914 :=
  box_congr _ _ (by decide) (by decide)

def jZ916 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3597,3795] #[1815,2607,2607,3003,3597,3597,3795,3795,4216]
theorem jZ917 : goLeft jZ914 3 3003 = jZ916 :=
  box_congr _ _ (by decide) (by decide)

def jZ918 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3597,3795] #[1815,2211,2607,3003,3597,3597,3795,3795,4216]
theorem jZ919 : goLeft jZ916 1 2211 = jZ918 :=
  box_congr _ _ (by decide) (by decide)

def jZ920 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3597,3795] #[1815,2211,2211,3003,3597,3597,3795,3795,4216]
theorem jZ921 : goLeft jZ918 2 2211 = jZ920 :=
  box_congr _ _ (by decide) (by decide)

def jZ2064 : Tree := .split 0 1617 (.split 4 3333 (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.split 8 3993 (.split 3 2805 (.assign 0 2 [283635,298775,298775,235373] [0,0,0,-48262]) (.assign 3 4 [173631,182835,180143,176295,176295,159225] [-4685,0,-2692,-6540,-6540,-19091])) (.split 2 2112 (.assign 0 2 [275192,313999,313999,191141] [0,0,0,-84051]) (.assign 1 5 [142228,159417,201831,203518,184838,150793,150793] [-45747,-28558,-1687,0,-18680,-37182,-37182])))) (.split 0 1518 (.split 8 3993 (.split 3 2805 (.assign 0 2 [283635,298775,298775,235373] [0,0,0,-48262]) (.assign 3 4 [165444,177451,177451,173603,173603,156533] [-1993,0,0,-3848,-3848,-10904])) (.split 1 2013 (.assign 0 2 [279879,312694,312694,191141] [0,0,0,-88738]) (.split 6 3597 (.assign 1 5 [149511,149511,186954,183151,183151,183151,142489] [-37443,-37443,0,-3803,-3803,-3803,-44465]) (.assign 4 8 [84754,91390,106368,106368,123162,123162,123162,123162,123162,123162] [-38408,-31772,-16794,-16794,0,0,0,0,0,0])))) (.assign 0 2 [277977,298775,298775,203158] [0,0,0,-74819]))) (.assign 0 2 [287003,298775,298775,212184] [0,0,0,-74819])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2065 : check table5 jZ920 jZ2064 = true := by decide

def jZ922 : Box := packedBox #[1419,1815,2211,2607,3102,3399,3399,3597,3795] #[1815,2211,2607,3003,3597,3597,3795,3795,4216]
theorem jZ923 : goRight jZ918 2 2211 = jZ922 :=
  box_congr _ _ (by decide) (by decide)

def jZ2066 : Tree := .split 3 2805 (.assign 0 2 [263209,267735,267735,235373] [0,0,0,-27836]) (.split 4 3333 (.split 8 3993 (.assign 2 5 [125960,182845,187530,184838,176295,176295,138760] [-41105,-4685,0,-2692,-11235,-11235,-28305]) (.split 6 3597 (.assign 2 4 [157632,194052,192190,186700,186700,157317] [-22127,0,-1862,-7352,-7352,-22442]) (.split 6 3696 (.split 2 2409 (.split 0 1617 (.split 1 2013 (.split 3 2904 (.assign 0 2 [269657,293671,293671,214081] [0,0,0,-55576]) (.assign 2 4 [150470,189117,189051,184904,180855,165472] [-30282,0,-66,-4213,-8262,-15280])) (.assign 1 5 [144745,174889,203693,201831,186700,172700,150815] [-45769,-22127,0,-1862,-16993,-24316,-39699])) (.assign 0 3 [255267,283794,290888,231050,160896] [-18866,-7094,0,-59838,-113237])) (.assign 2 5 [138029,184300,188985,184838,180789,173022,105627] [-19753,-1412,0,-4147,-8196,-12690,-52155])) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0])))) (.split 6 3597 (.assign 2 4 [157632,194052,186700,186700,186700,157317] [-22127,0,-7352,-7352,-7352,-22442]) (.assign 4 8 [84754,91390,106368,106368,116415,116415,116415,116415,116415,116415] [-31661,-25025,-10047,-10047,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2067 : check table5 jZ922 jZ2066 = true := by decide

def jZ2062 : Tree := .split 2 2211 jZ2064 jZ2066

theorem jZ2063 : check table5 jZ918 jZ2062 = true := by
  rw [jZ2062,check,Bool.and_eq_true,jZ921,jZ923]
  exact ⟨jZ2065,jZ2067⟩

def jZ924 : Box := packedBox #[1419,2211,2211,2607,3102,3399,3399,3597,3795] #[1815,2607,2607,3003,3597,3597,3795,3795,4216]
theorem jZ925 : goRight jZ916 1 2211 = jZ924 :=
  box_congr _ _ (by decide) (by decide)

def jZ2068 : Tree := .assign 1 5 [157495,157495,186954,183151,183151,153768,153768] [-18578,-18578,0,-3803,-3803,-22305,-22305]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2069 : check table5 jZ924 jZ2068 = true := by decide

def jZ2060 : Tree := .split 1 2211 jZ2062 jZ2068

theorem jZ2061 : check table5 jZ916 jZ2060 = true := by
  rw [jZ2060,check,Bool.and_eq_true,jZ919,jZ925]
  exact ⟨jZ2063,jZ2069⟩

def jZ926 : Box := packedBox #[1419,1815,1815,3003,3102,3399,3399,3597,3795] #[1815,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ927 : goRight jZ914 3 3003 = jZ926 :=
  box_congr _ _ (by decide) (by decide)

def jZ928 : Box := packedBox #[1419,1815,1815,3003,3102,3399,3399,3597,3795] #[1815,2211,2607,3399,3597,3597,3795,3795,4216]
theorem jZ929 : goLeft jZ926 1 2211 = jZ928 :=
  box_congr _ _ (by decide) (by decide)

def jZ930 : Box := packedBox #[1419,1815,1815,3003,3102,3399,3399,3597,3795] #[1815,2211,2211,3399,3597,3597,3795,3795,4216]
theorem jZ931 : goLeft jZ928 2 2211 = jZ930 :=
  box_congr _ _ (by decide) (by decide)

def jZ2074 : Tree := .split 8 3993 (.assign 3 4 [175173,177451,177451,173603,173603,161466] [0,0,0,-3848,-3848,-13707]) (.split 4 3333 (.split 2 2013 (.assign 0 1 [366175,348562,348562] [0,-17613,-17613]) (.split 6 3597 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 3 3168 (.assign 0 3 [284167,312694,323537,209572,171633] [-29603,-10843,0,-113965,-142137]) (.assign 3 4 [184958,184958,182153,182153,176408,149741] [0,0,-2805,-2805,-8550,-35217]))) (.assign 1 5 [154862,154862,193992,193992,184838,184838,144176] [-39130,-39130,0,0,-9154,-9154,-49816])) (.split 7 3696 (.assign 3 4 [183106,187160,183013,180789,180789,143464] [0,0,-4147,-6371,-6371,-39642]) (.split 1 2013 (.split 8 4092 (.assign 3 4 [179811,182835,180143,176295,176295,154739] [-923,0,-2692,-6540,-6540,-25995]) (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 3 3168 (.assign 0 3 [284167,312694,323537,209572,171633] [-29603,-10843,0,-113965,-142137]) (.assign 3 9 [107060,107060,136692,151670,157181,170883,125581,125581,125581,125581,125581] [-63823,-63823,-34191,-19213,-13702,0,-45302,-45302,-45302,-45302,-45302])))) (.split 6 3696 (.assign 1 5 [140134,140134,193992,193992,184838,166061,144176] [-39130,-39130,0,0,-9154,-13203,-35088]) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0])))))) (.split 8 4092 (.assign 3 4 [170064,177451,177451,173603,173603,153816] [0,0,0,-3848,-3848,-16248]) (.split 6 3597 (.split 5 3498 (.assign 3 4 [172682,183091,183091,181709,174985,143464] [0,0,0,-1382,-8106,-29218]) (.assign 4 8 [84754,99654,99654,106368,125581,125581,125581,125581,125581,125581] [-40827,-25927,-25927,-19213,0,0,0,0,0,0])) (.assign 4 8 [84754,91390,106368,106368,125581,125581,125581,125581,125581,125581] [-40827,-34191,-19213,-19213,0,0,0,0,0,0]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2075 : check table5 jZ930 jZ2074 = true := by decide

def jZ932 : Box := packedBox #[1419,1815,2211,3003,3102,3399,3399,3597,3795] #[1815,2211,2607,3399,3597,3597,3795,3795,4216]
theorem jZ933 : goRight jZ928 2 2211 = jZ932 :=
  box_congr _ _ (by decide) (by decide)

def jZ2076 : Tree := .split 8 3993 (.assign 2 5 [119075,182886,181117,181117,175372,175372,137837] [-40182,0,-1769,-1769,-7514,-7514,-21420]) (.split 4 3333 (.split 1 2013 (.split 6 3597 (.assign 2 4 [150146,190328,190328,184838,184838,155455] [-20265,0,0,-5490,-5490,-14956]) (.split 6 3696 (.assign 2 4 [148803,188985,188985,184838,180789,165406] [-30216,0,0,-4147,-8196,-13613]) (.assign 5 7 [91390,111879,111879,123162,127850,127850,127850,127850,127850] [-36460,-15971,-15971,-4688,0,0,0,0,0]))) (.assign 1 5 [123666,153810,193992,193992,184838,155455,155455] [-50409,-20265,0,0,-9154,-18620,-18620])) (.split 7 3696 (.assign 1 5 [91826,158639,188076,183712,183712,169712,169712] [-85952,-19139,0,-4364,-4364,-8066,-8066]) (.assign 4 8 [84754,91390,91390,111879,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,-11283,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2077 : check table5 jZ932 jZ2076 = true := by decide

def jZ2072 : Tree := .split 2 2211 jZ2074 jZ2076

theorem jZ2073 : check table5 jZ928 jZ2072 = true := by
  rw [jZ2072,check,Bool.and_eq_true,jZ931,jZ933]
  exact ⟨jZ2075,jZ2077⟩

def jZ934 : Box := packedBox #[1419,2211,2211,3003,3102,3399,3399,3597,3795] #[1815,2607,2607,3399,3597,3597,3795,3795,4216]
theorem jZ935 : goRight jZ926 1 2211 = jZ934 :=
  box_congr _ _ (by decide) (by decide)

def jZ2078 : Tree := .assign 1 5 [147894,147894,188076,183712,183712,154329,154329] [-19139,-19139,0,-4364,-4364,-12704,-12704]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2079 : check table5 jZ934 jZ2078 = true := by decide

def jZ2070 : Tree := .split 1 2211 jZ2072 jZ2078

theorem jZ2071 : check table5 jZ926 jZ2070 = true := by
  rw [jZ2070,check,Bool.and_eq_true,jZ929,jZ935]
  exact ⟨jZ2073,jZ2079⟩

def jZ2058 : Tree := .split 3 3003 jZ2060 jZ2070

theorem jZ2059 : check table5 jZ914 jZ2058 = true := by
  rw [jZ2058,check,Bool.and_eq_true,jZ917,jZ927]
  exact ⟨jZ2061,jZ2071⟩

def jZ2054 : Tree := .split 7 3597 jZ2056 jZ2058

theorem jZ2055 : check table5 jZ910 jZ2054 = true := by
  rw [jZ2054,check,Bool.and_eq_true,jZ913,jZ915]
  exact ⟨jZ2057,jZ2059⟩

def jZ2014 : Tree := .split 0 1419 jZ2016 jZ2054

theorem jZ2015 : check table5 jZ870 jZ2014 = true := by
  rw [jZ2014,check,Bool.and_eq_true,jZ873,jZ911]
  exact ⟨jZ2017,jZ2055⟩

def jZ936 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3795,3795] #[1815,2607,2607,3399,3597,3597,3795,4216,4216]
theorem jZ937 : goRight jZ868 7 3795 = jZ936 :=
  box_congr _ _ (by decide) (by decide)

def jZ938 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3795,3795] #[1419,2607,2607,3399,3597,3597,3795,4216,4216]
theorem jZ939 : goLeft jZ936 0 1419 = jZ938 :=
  box_congr _ _ (by decide) (by decide)

def jZ940 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3795,3795] #[1419,2607,2607,3333,3333,3597,3795,4216,4216]
theorem jZ941 : goLeft jZ938 4 3333 = jZ940 :=
  box_congr _ _ (by decide) (by decide)

def jZ942 : Box := packedBox #[1000,1815,1815,2607,3102,3399,3399,3795,3795] #[1419,2211,2211,3333,3333,3597,3795,4216,4216]
theorem jZ943 : goLeft jZ940 2 2211 = jZ942 :=
  box_congr _ _ (by decide) (by decide)

def jZ2086 : Tree := .split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 3 2970 (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.split 6 3597 (.assign 1 6 [119840,119840,188641,190328,184838,184838,103218,103218] [-28558,-28558,-1687,0,-5490,-5490,-45180,-45180]) (.split 3 2772 (.assign 0 2 [268307,298775,298775,223002] [0,0,0,-45305]) (.assign 1 6 [103570,103570,181932,184838,184838,170697,123122,123122] [-48462,-48462,0,0,0,-11235,-28910,-28910])))) (.split 6 3597 (.split 7 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 5 [175499,175499,202370,204057,184838,184838,103218] [-28558,-28558,-1687,0,-19219,-19219,-100839])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 4 [175499,175499,202370,202370,165667,165667] [-9387,-9387,0,0,-19219,-19219]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])))) (.split 1 2013 (.assign 0 1 [416439,382197,346936] [0,-34242,-69503]) (.split 8 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 6 [100282,100282,186167,186167,184838,174932,127357,127357] [-52697,-52697,0,0,-1329,-11235,-25622,-25622])) (.split 6 3597 (.split 7 3993 (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 5 [165434,165434,193992,193992,184838,184838,103218] [-28558,-28558,0,0,-9154,-9154,-90774])) (.split 1 2112 (.assign 0 1 [405601,364534,346936] [0,-41067,-58665]) (.assign 1 4 [165434,165434,193992,193992,157289,157289] [-1009,-1009,0,0,-9154,-9154]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2087 : check table5 jZ942 jZ2086 = true := by decide

def jZ944 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3795,3795] #[1419,2607,2607,3333,3333,3597,3795,4216,4216]
theorem jZ945 : goRight jZ940 2 2211 = jZ944 :=
  box_congr _ _ (by decide) (by decide)

def jZ946 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3795,3795] #[1419,2607,2607,3333,3333,3597,3795,3993,3993]
theorem jZ947 : goLeft jZ944 8 3993 = jZ946 :=
  box_congr _ _ (by decide) (by decide)

def jZ2090 : Tree := .assign 2 5 [121441,167247,187530,184838,176295,155107,155107] [-57452,-11646,0,-2692,-11235,-23786,-23786]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2091 : check table5 jZ946 jZ2090 = true := by decide

def jZ948 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3795,3993] #[1419,2607,2607,3333,3333,3597,3795,4216,4216]
theorem jZ949 : goRight jZ944 8 3993 = jZ948 :=
  box_congr _ _ (by decide) (by decide)

def jZ950 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3795,3993] #[1419,2211,2607,3333,3333,3597,3795,4216,4216]
theorem jZ951 : goLeft jZ948 1 2211 = jZ950 :=
  box_congr _ _ (by decide) (by decide)

def jZ952 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3795,3993] #[1419,2211,2607,3333,3333,3597,3597,4216,4216]
theorem jZ953 : goLeft jZ950 6 3597 = jZ952 :=
  box_congr _ _ (by decide) (by decide)

def jZ954 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3399,3795,3993] #[1419,2211,2607,2970,3333,3597,3597,4216,4216]
theorem jZ955 : goLeft jZ952 3 2970 = jZ954 :=
  box_congr _ _ (by decide) (by decide)

def jZ2098 : Tree := .split 6 3498 (.assign 1 4 [151384,191330,202370,202370,182608,182608] [-45041,-5095,0,0,-13817,-13817]) (.split 7 3993 (.split 1 2013 (.split 0 1221 (.split 2 2409 (.split 3 2772 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 2 [252808,293671,293671,207665] [0,0,0,-45143])) (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647]))) (.assign 2 5 [141247,170045,190328,184838,184838,145148,104882] [-19008,-1687,0,-5490,-5490,-26584,-55373])) (.split 2 2409 (.split 3 2772 (.assign 0 2 [268145,293671,293671,223002] [0,0,0,-45143]) (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.split 4 3201 (.assign 1 4 [154531,187080,208812,208812,164573,164573] [-32549,0,0,0,-22507,-22507]) (.split 2 2310 (.assign 0 1 [408191,382197,329282] [0,-25994,-78909]) (.assign 1 4 [149556,188634,202370,202370,173030,173030] [-41006,-1928,0,0,-17532,-17532]))))) (.assign 2 5 [141247,170045,190328,184838,184838,145148,104882] [-19008,-1687,0,-5490,-5490,-26584,-55373]))) (.assign 1 4 [164927,183792,202370,202370,169668,169668] [-23960,-5095,0,0,-19219,-19219])) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2099 : check table5 jZ954 jZ2098 = true := by decide

def jZ956 : Box := packedBox #[1000,1815,2211,2970,3102,3399,3399,3795,3993] #[1419,2211,2607,3333,3333,3597,3597,4216,4216]
theorem jZ957 : goRight jZ952 3 2970 = jZ956 :=
  box_congr _ _ (by decide) (by decide)

def jZ2100 : Tree := .split 6 3498 (.assign 1 4 [143006,182952,193992,193992,177513,177513] [-39946,0,0,0,-5439,-5439]) (.split 7 3993 (.split 8 4092 (.assign 2 5 [106572,187129,190328,184838,184838,160545,134960] [-62890,0,0,-5490,-5490,-26584,-34502]) (.split 0 1221 (.split 1 2013 (.split 2 2409 (.split 0 1122 (.assign 0 1 [414865,406208,302328] [0,-8657,-112537]) (.assign 0 1 [412952,398318,308305] [0,-14634,-104647])) (.assign 2 5 [131104,187129,190328,184838,184838,160545,120279] [-34405,0,0,-5490,-5490,-26584,-45230])) (.assign 1 4 [154862,173727,193992,193992,164573,164573] [-18865,0,0,0,-9154,-9154])) (.split 1 2013 (.split 2 2409 (.split 3 3135 (.split 4 3201 (.split 1 1914 (.assign 0 1 [412842,400047,310808] [0,-12795,-102034]) (.assign 1 4 [149810,182359,204344,204344,164573,164573] [-32549,0,0,0,-17786,-17786])) (.assign 4 8 [67393,91390,99654,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-9166,0,0,0,0,0,0])) (.assign 3 9 [94622,94622,130715,138979,155740,164906,125581,125581,125581,125581,125581] [-70284,-70284,-34191,-25927,-9166,0,-39325,-39325,-39325,-39325,-39325])) (.assign 2 5 [131104,187129,190328,184838,184838,160545,120279] [-34405,0,0,-5490,-5490,-26584,-45230])) (.assign 1 4 [154862,173727,193992,193992,164573,164573] [-18865,0,0,0,-9154,-9154])))) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2101 : check table5 jZ956 jZ2100 = true := by decide

def jZ2096 : Tree := .split 3 2970 jZ2098 jZ2100

theorem jZ2097 : check table5 jZ952 jZ2096 = true := by
  rw [jZ2096,check,Bool.and_eq_true,jZ955,jZ957]
  exact ⟨jZ2099,jZ2101⟩

def jZ958 : Box := packedBox #[1000,1815,2211,2607,3102,3399,3597,3795,3993] #[1419,2211,2607,3333,3333,3597,3795,4216,4216]
theorem jZ959 : goRight jZ950 6 3597 = jZ958 :=
  box_congr _ _ (by decide) (by decide)

def jZ2102 : Tree := .assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2103 : check table5 jZ958 jZ2102 = true := by decide

def jZ2094 : Tree := .split 6 3597 jZ2096 jZ2102

theorem jZ2095 : check table5 jZ950 jZ2094 = true := by
  rw [jZ2094,check,Bool.and_eq_true,jZ953,jZ959]
  exact ⟨jZ2097,jZ2103⟩

def jZ960 : Box := packedBox #[1000,2211,2211,2607,3102,3399,3399,3795,3993] #[1419,2607,2607,3333,3333,3597,3795,4216,4216]
theorem jZ961 : goRight jZ948 1 2211 = jZ960 :=
  box_congr _ _ (by decide) (by decide)

def jZ2104 : Tree := .split 6 3597 (.assign 1 4 [175414,175414,193992,193992,164573,164573] [0,0,0,0,-10841,-10841]) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2105 : check table5 jZ960 jZ2104 = true := by decide

def jZ2092 : Tree := .split 1 2211 jZ2094 jZ2104

theorem jZ2093 : check table5 jZ948 jZ2092 = true := by
  rw [jZ2092,check,Bool.and_eq_true,jZ951,jZ961]
  exact ⟨jZ2095,jZ2105⟩

def jZ2088 : Tree := .split 8 3993 jZ2090 jZ2092

theorem jZ2089 : check table5 jZ944 jZ2088 = true := by
  rw [jZ2088,check,Bool.and_eq_true,jZ947,jZ949]
  exact ⟨jZ2091,jZ2093⟩

def jZ2084 : Tree := .split 2 2211 jZ2086 jZ2088

theorem jZ2085 : check table5 jZ940 jZ2084 = true := by
  rw [jZ2084,check,Bool.and_eq_true,jZ943,jZ945]
  exact ⟨jZ2087,jZ2089⟩

def jZ962 : Box := packedBox #[1000,1815,1815,2607,3333,3399,3399,3795,3795] #[1419,2607,2607,3399,3597,3597,3795,4216,4216]
theorem jZ963 : goRight jZ938 4 3333 = jZ962 :=
  box_congr _ _ (by decide) (by decide)

def jZ2106 : Tree := .assign 4 8 [84754,91390,91390,116415,116415,116415,116415,116415,116415,116415] [-31661,-25025,-25025,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2107 : check table5 jZ962 jZ2106 = true := by decide

def jZ2082 : Tree := .split 4 3333 jZ2084 jZ2106

theorem jZ2083 : check table5 jZ938 jZ2082 = true := by
  rw [jZ2082,check,Bool.and_eq_true,jZ941,jZ963]
  exact ⟨jZ2085,jZ2107⟩

def jZ964 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3795,3795] #[1815,2607,2607,3399,3597,3597,3795,4216,4216]
theorem jZ965 : goRight jZ936 0 1419 = jZ964 :=
  box_congr _ _ (by decide) (by decide)

def jZ966 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3795,3795] #[1815,2607,2607,3333,3333,3597,3795,4216,4216]
theorem jZ967 : goLeft jZ964 4 3333 = jZ966 :=
  box_congr _ _ (by decide) (by decide)

def jZ968 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3795,3795] #[1815,2211,2211,3333,3333,3597,3795,4216,4216]
theorem jZ969 : goLeft jZ966 2 2211 = jZ968 :=
  box_congr _ _ (by decide) (by decide)

def jZ970 : Box := packedBox #[1419,1815,1815,2607,3102,3399,3399,3795,3795] #[1815,2013,2013,3333,3333,3597,3795,4216,4216]
theorem jZ971 : goLeft jZ968 2 2013 = jZ970 :=
  box_congr _ _ (by decide) (by decide)

def jZ2114 : Tree := .assign 0 1 [366175,348562,348562] [0,-17613,-17613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2115 : check table5 jZ970 jZ2114 = true := by decide

def jZ972 : Box := packedBox #[1419,1815,2013,2607,3102,3399,3399,3795,3795] #[1815,2211,2211,3333,3333,3597,3795,4216,4216]
theorem jZ973 : goRight jZ968 2 2013 = jZ972 :=
  box_congr _ _ (by decide) (by decide)

def jZ974 : Box := packedBox #[1419,1815,2013,2607,3102,3399,3399,3795,3795] #[1815,2211,2211,2970,3333,3597,3795,4216,4216]
theorem jZ975 : goLeft jZ972 3 2970 = jZ974 :=
  box_congr _ _ (by decide) (by decide)

def jZ2118 : Tree := .split 0 1617 (.split 8 3993 (.split 1 2013 (.assign 0 2 [282962,312694,312694,199009] [0,0,0,-83953]) (.split 6 3597 (.split 1 2112 (.assign 0 2 [271034,305869,305869,199009] [0,0,0,-72025]) (.assign 1 6 [119840,119840,188641,190328,184838,184838,103218,103218] [-28558,-28558,-1687,0,-5490,-5490,-45180,-45180])) (.split 1 2112 (.assign 0 2 [271034,305869,305869,199009] [0,0,0,-72025]) (.split 3 2772 (.assign 0 2 [287494,298775,298775,242189] [0,0,0,-45305]) (.assign 1 6 [103570,103570,181932,184838,184838,170697,123122,123122] [-48462,-48462,0,0,0,-11235,-28910,-28910]))))) (.split 1 2013 (.assign 0 2 [282962,312694,312694,199009] [0,0,0,-83953]) (.split 7 3993 (.split 6 3597 (.split 3 2772 (.assign 0 2 [287494,298775,298775,242189] [0,0,0,-45305]) (.split 1 2112 (.assign 0 2 [271034,305869,305869,199009] [0,0,0,-72025]) (.assign 1 5 [173812,173812,203837,202370,186305,186305,104685] [-30025,-30025,0,-1467,-17532,-17532,-99152]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])) (.split 6 3597 (.split 3 2772 (.assign 0 2 [287494,298775,298775,242189] [0,0,0,-45305]) (.split 1 2112 (.assign 0 2 [271034,305869,305869,199009] [0,0,0,-72025]) (.assign 1 4 [173812,173812,202370,202370,165667,165667] [-9387,-9387,0,0,-17532,-17532]))) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0]))))) (.assign 0 3 [270248,298775,303878,233844,157692] [-15662,-5103,0,-70034,-128218])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2119 : check table5 jZ974 jZ2118 = true := by decide

def jZ976 : Box := packedBox #[1419,1815,2013,2970,3102,3399,3399,3795,3795] #[1815,2211,2211,3333,3333,3597,3795,4216,4216]
theorem jZ977 : goRight jZ972 3 2970 = jZ976 :=
  box_congr _ _ (by decide) (by decide)

def jZ2120 : Tree := .split 8 3993 (.split 6 3597 (.assign 3 4 [173346,176545,179348,179348,163744,163744] [-3199,0,0,0,-12801,-12801]) (.split 6 3696 (.assign 3 4 [171444,174643,176642,176642,163744,163744] [-3199,0,0,0,-10899,-10899]) (.assign 5 7 [91390,111879,116415,116415,127850,127850,127850,127850,127850] [-36460,-15971,-11435,-11435,0,0,0,0,0]))) (.split 7 3993 (.split 6 3597 (.split 1 2013 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.split 3 3135 (.assign 0 3 [284167,312694,322501,213778,169045] [-27015,-9807,0,-108723,-142137]) (.split 4 3234 (.assign 0 3 [290501,312694,325740,200934,200934] [-35239,-13046,0,-124806,-124806]) (.assign 3 9 [94622,111726,130715,130715,155740,162487,123162,123162,123162,123162,123162] [-67865,-50761,-31772,-31772,-6747,0,-39325,-39325,-39325,-39325,-39325])))) (.split 5 3498 (.assign 1 4 [167898,167898,193992,193992,169117,152366] [-6658,-6658,0,0,-5439,-22190]) (.assign 5 7 [99654,99654,116415,123162,127850,127850,127850,127850,127850] [-28196,-28196,-11435,-4688,0,0,0,0,0]))) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])) (.split 6 3597 (.split 1 2013 (.split 6 3498 (.split 0 1617 (.assign 0 1 [389935,365623,337006] [0,-24312,-52929]) (.assign 0 5 [116142,162442,187334,193992,193992,161002,161002] [-69735,-23435,-6658,0,0,-24875,-24875])) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0])) (.split 5 3498 (.assign 1 4 [167898,167898,193992,193992,169117,152366] [-6658,-6658,0,0,-5439,-22190]) (.assign 5 7 [99654,99654,123162,123162,127850,127850,127850,127850,127850] [-28196,-28196,-4688,-4688,0,0,0,0,0]))) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2121 : check table5 jZ976 jZ2120 = true := by decide

def jZ2116 : Tree := .split 3 2970 jZ2118 jZ2120

theorem jZ2117 : check table5 jZ972 jZ2116 = true := by
  rw [jZ2116,check,Bool.and_eq_true,jZ975,jZ977]
  exact ⟨jZ2119,jZ2121⟩

def jZ2112 : Tree := .split 2 2013 jZ2114 jZ2116

theorem jZ2113 : check table5 jZ968 jZ2112 = true := by
  rw [jZ2112,check,Bool.and_eq_true,jZ971,jZ973]
  exact ⟨jZ2115,jZ2117⟩

def jZ978 : Box := packedBox #[1419,1815,2211,2607,3102,3399,3399,3795,3795] #[1815,2607,2607,3333,3333,3597,3795,4216,4216]
theorem jZ979 : goRight jZ966 2 2211 = jZ978 :=
  box_congr _ _ (by decide) (by decide)

def jZ980 : Box := packedBox #[1419,1815,2211,2607,3102,3399,3399,3795,3795] #[1815,2607,2607,3333,3333,3597,3795,3993,3993]
theorem jZ981 : goLeft jZ978 8 3993 = jZ980 :=
  box_congr _ _ (by decide) (by decide)

def jZ2124 : Tree := .assign 2 5 [121441,167247,187530,184838,176295,155107,155107] [-57452,-11646,0,-2692,-11235,-23786,-23786]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2125 : check table5 jZ980 jZ2124 = true := by decide

def jZ982 : Box := packedBox #[1419,1815,2211,2607,3102,3399,3399,3795,3993] #[1815,2607,2607,3333,3333,3597,3795,4216,4216]
theorem jZ983 : goRight jZ978 8 3993 = jZ982 :=
  box_congr _ _ (by decide) (by decide)

def jZ984 : Box := packedBox #[1419,1815,2211,2607,3102,3399,3399,3795,3993] #[1815,2211,2607,3333,3333,3597,3795,4216,4216]
theorem jZ985 : goLeft jZ982 1 2211 = jZ984 :=
  box_congr _ _ (by decide) (by decide)

def jZ986 : Box := packedBox #[1419,1815,2211,2607,3102,3399,3399,3795,3993] #[1815,2211,2607,3333,3333,3597,3597,4216,4216]
theorem jZ987 : goLeft jZ984 6 3597 = jZ986 :=
  box_congr _ _ (by decide) (by decide)

def jZ988 : Box := packedBox #[1419,1815,2211,2607,3102,3399,3399,3795,3993] #[1815,2211,2607,2970,3333,3597,3597,4216,4216]
theorem jZ989 : goLeft jZ986 3 2970 = jZ988 :=
  box_congr _ _ (by decide) (by decide)

def jZ2132 : Tree := .split 6 3498 (.assign 1 4 [151384,191330,202370,202370,182608,182608] [-45041,-5095,0,0,-13817,-13817]) (.split 7 3993 (.split 0 1617 (.split 2 2409 (.split 4 3201 (.assign 0 3 [227083,283794,288711,233658,171309] [-34649,-4917,0,-55053,-90423]) (.split 1 2013 (.split 3 2772 (.assign 0 2 [287332,293671,293671,242189] [0,0,0,-45143]) (.split 8 4092 (.split 2 2310 (.assign 0 2 [273556,303288,303288,199009] [0,0,0,-74547]) (.assign 2 5 [129128,177986,190328,184838,184838,153022,133523] [-39171,0,0,-5490,-5490,-24964,-34776])) (.assign 4 8 [67393,91390,99654,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-9166,0,0,0,0,0,0]))) (.assign 1 4 [164927,183792,202370,202370,169668,169668] [-23960,-5095,0,0,-19219,-19219]))) (.assign 2 5 [141247,170045,190328,184838,184838,145148,104882] [-19008,-1687,0,-5490,-5490,-26584,-55373])) (.assign 0 3 [239208,267735,268948,229954,153802] [-11772,-1213,0,-38994,-97178])) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2133 : check table5 jZ988 jZ2132 = true := by decide

def jZ990 : Box := packedBox #[1419,1815,2211,2970,3102,3399,3399,3795,3993] #[1815,2211,2607,3333,3333,3597,3597,4216,4216]
theorem jZ991 : goRight jZ986 3 2970 = jZ990 :=
  box_congr _ _ (by decide) (by decide)

def jZ2134 : Tree := .split 6 3498 (.assign 1 4 [143006,182952,193992,193992,177513,177513] [-39946,0,0,0,-5439,-5439]) (.split 7 3993 (.split 8 4092 (.assign 2 5 [106572,187129,190328,184838,184838,160545,134960] [-62890,0,0,-5490,-5490,-26584,-34502]) (.split 2 2409 (.split 1 2013 (.split 0 1617 (.split 3 3135 (.split 4 3201 (.split 6 3531 (.assign 1 4 [144863,188094,204344,204344,173302,173302] [-43231,0,0,0,-14792,-14792]) (.split 7 3894 (.split 7 3828 (.assign 2 4 [151935,194920,194344,187134,187134,152233] [-22561,0,-576,-7786,-7786,-22263]) (.assign 5 7 [91390,102044,117739,125581,127850,127850,127850,127850,127850] [-36460,-25806,-10111,-2269,0,0,0,0,0])) (.assign 5 7 [91390,102044,120136,125581,127850,127850,127850,127850,127850] [-36460,-25806,-7714,-2269,0,0,0,0,0]))) (.assign 4 8 [67393,91390,99654,116415,125581,125581,125581,125581,125581,125581] [-58188,-34191,-25927,-9166,0,0,0,0,0,0])) (.assign 3 9 [94622,94622,130715,138979,155740,164906,125581,125581,125581,125581,125581] [-70284,-70284,-34191,-25927,-9166,0,-39325,-39325,-39325,-39325,-39325])) (.split 3 3135 (.assign 0 3 [265144,293671,308429,218729,173996] [-31966,-14758,0,-89700,-123114]) (.assign 3 9 [94622,94622,130715,138979,155740,164906,125581,125581,125581,125581,125581] [-70284,-70284,-34191,-25927,-9166,0,-39325,-39325,-39325,-39325,-39325]))) (.assign 1 4 [154862,173727,193992,193992,164573,164573] [-18865,0,0,0,-9154,-9154])) (.assign 2 5 [131104,187129,190328,184838,184838,160545,120279] [-34405,0,0,-5490,-5490,-26584,-45230]))) (.assign 5 7 [91390,99654,123162,123162,127850,127850,127850,127850,127850] [-36460,-28196,-4688,-4688,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2135 : check table5 jZ990 jZ2134 = true := by decide

def jZ2130 : Tree := .split 3 2970 jZ2132 jZ2134

theorem jZ2131 : check table5 jZ986 jZ2130 = true := by
  rw [jZ2130,check,Bool.and_eq_true,jZ989,jZ991]
  exact ⟨jZ2133,jZ2135⟩

def jZ992 : Box := packedBox #[1419,1815,2211,2607,3102,3399,3597,3795,3993] #[1815,2211,2607,3333,3333,3597,3795,4216,4216]
theorem jZ993 : goRight jZ984 6 3597 = jZ992 :=
  box_congr _ _ (by decide) (by decide)

def jZ2136 : Tree := .assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2137 : check table5 jZ992 jZ2136 = true := by decide

def jZ2128 : Tree := .split 6 3597 jZ2130 jZ2136

theorem jZ2129 : check table5 jZ984 jZ2128 = true := by
  rw [jZ2128,check,Bool.and_eq_true,jZ987,jZ993]
  exact ⟨jZ2131,jZ2137⟩

def jZ994 : Box := packedBox #[1419,2211,2211,2607,3102,3399,3399,3795,3993] #[1815,2607,2607,3333,3333,3597,3795,4216,4216]
theorem jZ995 : goRight jZ982 1 2211 = jZ994 :=
  box_congr _ _ (by decide) (by decide)

def jZ2138 : Tree := .split 6 3597 (.assign 1 4 [175414,175414,193992,193992,164573,164573] [0,0,0,0,-10841,-10841]) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2139 : check table5 jZ994 jZ2138 = true := by decide

def jZ2126 : Tree := .split 1 2211 jZ2128 jZ2138

theorem jZ2127 : check table5 jZ982 jZ2126 = true := by
  rw [jZ2126,check,Bool.and_eq_true,jZ985,jZ995]
  exact ⟨jZ2129,jZ2139⟩

def jZ2122 : Tree := .split 8 3993 jZ2124 jZ2126

theorem jZ2123 : check table5 jZ978 jZ2122 = true := by
  rw [jZ2122,check,Bool.and_eq_true,jZ981,jZ983]
  exact ⟨jZ2125,jZ2127⟩

def jZ2110 : Tree := .split 2 2211 jZ2112 jZ2122

theorem jZ2111 : check table5 jZ966 jZ2110 = true := by
  rw [jZ2110,check,Bool.and_eq_true,jZ969,jZ979]
  exact ⟨jZ2113,jZ2123⟩

def jZ996 : Box := packedBox #[1419,1815,1815,2607,3333,3399,3399,3795,3795] #[1815,2607,2607,3399,3597,3597,3795,4216,4216]
theorem jZ997 : goRight jZ964 4 3333 = jZ996 :=
  box_congr _ _ (by decide) (by decide)

def jZ2140 : Tree := .assign 4 8 [84754,91390,91390,116415,116415,116415,116415,116415,116415,116415] [-31661,-25025,-25025,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2141 : check table5 jZ996 jZ2140 = true := by decide

def jZ2108 : Tree := .split 4 3333 jZ2110 jZ2140

theorem jZ2109 : check table5 jZ964 jZ2108 = true := by
  rw [jZ2108,check,Bool.and_eq_true,jZ967,jZ997]
  exact ⟨jZ2111,jZ2141⟩

def jZ2080 : Tree := .split 0 1419 jZ2082 jZ2108

theorem jZ2081 : check table5 jZ936 jZ2080 = true := by
  rw [jZ2080,check,Bool.and_eq_true,jZ939,jZ965]
  exact ⟨jZ2083,jZ2109⟩

def jZ2012 : Tree := .split 7 3795 jZ2014 jZ2080

theorem jZ2013 : check table5 jZ868 jZ2012 = true := by
  rw [jZ2012,check,Bool.and_eq_true,jZ871,jZ937]
  exact ⟨jZ2015,jZ2081⟩

def jZ1984 : Tree := .split 4 3102 jZ1986 jZ2012

theorem jZ1985 : check table5 jZ840 jZ1984 = true := by
  rw [jZ1984,check,Bool.and_eq_true,jZ843,jZ869]
  exact ⟨jZ1987,jZ2013⟩

def jZ998 : Box := packedBox #[1000,1815,1815,2607,2607,3597,3597,3597,3795] #[1815,2607,2607,3399,3795,3795,3795,4216,4216]
theorem jZ999 : goRight jZ838 5 3597 = jZ998 :=
  box_congr _ _ (by decide) (by decide)

def jZ1000 : Box := packedBox #[1000,1815,1815,2607,2607,3597,3597,3597,3795] #[1815,2607,2607,3201,3201,3795,3795,4216,4216]
theorem jZ1001 : goLeft jZ998 4 3201 = jZ1000 :=
  box_congr _ _ (by decide) (by decide)

def jZ2144 : Tree := .split 7 3894 (.split 0 1419 (.split 1 2211 (.split 2 2211 (.split 4 2904 (.assign 0 3 [175654,298775,298775,238095,238095] [-123121,0,0,-60680,-60680]) (.split 3 2904 (.split 8 3993 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 0 1320 (.assign 0 1 [403515,351145,351145] [0,-52370,-52370]) (.assign 0 2 [262561,298775,298775,201881] [0,0,0,-60680]))) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0])) (.split 8 3993 (.split 0 1221 (.assign 0 1 [410655,354715,354715] [0,-55940,-55940]) (.split 7 3729 (.assign 3 4 [184289,184289,178562,178562,178562,158438] [0,0,-5727,-5727,-5727,-25851]) (.assign 5 7 [106368,106368,113491,116415,127850,127850,127850,127850,127850] [-21482,-21482,-14359,-11435,0,0,0,0,0]))) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0])))) (.split 8 3993 (.assign 2 5 [118843,164649,164649,169755,169755,159557,139325] [-41670,-5106,-5106,0,0,-10198,-21188]) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0]))) (.assign 1 5 [172807,172807,202266,202266,164649,164649,147346] [-29459,-29459,0,0,-37617,-37617,-54920])) (.split 1 2211 (.split 2 2211 (.split 3 2904 (.assign 0 3 [242064,298775,298775,238095,160674] [-24014,0,0,-60680,-105404]) (.split 8 3993 (.split 3 3036 (.assign 0 3 [242064,298775,298775,219093,172742] [-36082,0,0,-79682,-105404]) (.assign 3 4 [173581,173581,171668,171668,169234,162304] [0,0,-1913,-1913,-4347,-11277])) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0]))) (.split 8 3993 (.assign 2 5 [118843,164649,164649,169755,169755,159557,139325] [-41670,-5106,-5106,0,0,-10198,-21188]) (.assign 5 7 [106368,106368,106368,123162,127850,127850,127850,127850,127850] [-21482,-21482,-21482,-4688,0,0,0,0,0]))) (.assign 1 5 [172807,172807,202266,202266,164649,164649,147346] [-29459,-29459,0,0,-37617,-37617,-54920]))) (.assign 5 7 [106368,106368,120136,120136,127850,127850,127850,127850,127850] [-21482,-21482,-7714,-7714,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2145 : check table5 jZ1000 jZ2144 = true := by decide

def jZ1002 : Box := packedBox #[1000,1815,1815,2607,3201,3597,3597,3597,3795] #[1815,2607,2607,3399,3795,3795,3795,4216,4216]
theorem jZ1003 : goRight jZ998 4 3201 = jZ1002 :=
  box_congr _ _ (by decide) (by decide)

def jZ2146 : Tree := .assign 4 8 [67393,106368,106368,106368,116415,116415,116415,116415,116415,116415] [-49022,-10047,-10047,-10047,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2147 : check table5 jZ1002 jZ2146 = true := by decide

def jZ2142 : Tree := .split 4 3201 jZ2144 jZ2146

theorem jZ2143 : check table5 jZ998 jZ2142 = true := by
  rw [jZ2142,check,Bool.and_eq_true,jZ1001,jZ1003]
  exact ⟨jZ2145,jZ2147⟩

def jZ1982 : Tree := .split 5 3597 jZ1984 jZ2142

theorem jZ1983 : check table5 jZ838 jZ1982 = true := by
  rw [jZ1982,check,Bool.and_eq_true,jZ841,jZ999]
  exact ⟨jZ1985,jZ2143⟩

def jZ1004 : Box := packedBox #[1815,1815,1815,2607,2607,3399,3399,3399,3795] #[2607,2607,2607,3399,3795,3795,3795,4216,4216]
theorem jZ1005 : goRight jZ836 0 1815 = jZ1004 :=
  box_congr _ _ (by decide) (by decide)

def jZ1006 : Box := packedBox #[1815,1815,1815,2607,2607,3399,3399,3399,3795] #[2607,2607,2607,3201,3201,3795,3795,4216,4216]
theorem jZ1007 : goLeft jZ1004 4 3201 = jZ1006 :=
  box_congr _ _ (by decide) (by decide)

def jZ2150 : Tree := .assign 0 3 [250618,250618,250618,193371,193371] [0,0,0,-57247,-57247]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2151 : check table5 jZ1006 jZ2150 = true := by decide

def jZ1008 : Box := packedBox #[1815,1815,1815,2607,3201,3399,3399,3399,3795] #[2607,2607,2607,3399,3795,3795,3795,4216,4216]
theorem jZ1009 : goRight jZ1004 4 3201 = jZ1008 :=
  box_congr _ _ (by decide) (by decide)

def jZ1010 : Box := packedBox #[1815,1815,1815,2607,3201,3399,3399,3399,3795] #[2607,2607,2607,3399,3795,3795,3795,3795,4216]
theorem jZ1011 : goLeft jZ1008 7 3795 = jZ1010 :=
  box_congr _ _ (by decide) (by decide)

def jZ2154 : Tree := .split 7 3597 (.assign 0 6 [117523,117523,117523,186954,183151,183151,183151,183151] [-69431,-69431,-69431,0,-3803,-3803,-3803,-3803]) (.split 3 3003 (.split 1 2211 (.split 2 2211 (.assign 0 2 [298775,298775,298775,223956] [0,0,0,-74819]) (.split 2 2409 (.assign 0 2 [283794,283794,283794,223956] [0,0,0,-59838]) (.assign 2 5 [135851,164649,169755,169755,169755,169755,102360] [-16486,-5106,0,0,0,0,-49977]))) (.assign 1 5 [135190,135190,164649,169755,169755,169755,169755] [-34565,-34565,-5106,0,0,0,0])) (.split 5 3597 (.split 2 2211 (.split 3 3201 (.split 8 3993 (.assign 3 4 [173553,177451,177451,173603,173603,161466] [0,0,0,-3848,-3848,-12087]) (.split 4 3399 (.assign 0 3 [298775,298775,298775,193371,158102] [0,0,0,-105404,-140673]) (.assign 4 8 [91390,91390,91390,106368,123162,123162,123162,123162,123162,123162] [-31772,-31772,-31772,-16794,0,0,0,0,0,0]))) (.assign 3 9 [118063,118063,142060,142060,157038,167085,116415,116415,116415,116415,116415] [-49022,-49022,-25025,-25025,-10047,0,-50670,-50670,-50670,-50670,-50670])) (.split 0 2211 (.split 1 2211 (.split 8 3993 (.assign 2 5 [119075,182886,181117,181117,175372,175372,137837] [-40182,0,-1769,-1769,-7514,-7514,-21420]) (.split 6 3597 (.split 3 3201 (.assign 0 5 [160958,160958,211811,233796,186558,186558,186558] [-72838,-72838,-21985,0,-47238,-47238,-47238]) (.assign 3 9 [118063,118063,142060,142060,157038,173832,123162,123162,123162,123162,123162] [-55769,-55769,-31772,-31772,-16794,0,-50670,-50670,-50670,-50670,-50670])) (.split 7 3696 (.assign 0 6 [102124,102124,168937,188076,183712,183712,153752,153752] [-69992,-69992,-19139,0,-4364,-4364,-18364,-18364]) (.assign 4 8 [67393,91390,106368,111879,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-11283,0,0,0,0,0,0])))) (.assign 0 6 [67981,168937,168937,188076,183712,183712,154329,154329] [-120095,-19139,-19139,0,-4364,-4364,-33747,-33747])) (.assign 0 6 [168937,168937,168937,188076,183712,183712,154329,154329] [-19139,-19139,-19139,0,-4364,-4364,-33747,-33747]))) (.assign 4 8 [67393,106368,106368,106368,116415,116415,116415,116415,116415,116415] [-49022,-10047,-10047,-10047,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2155 : check table5 jZ1010 jZ2154 = true := by decide

def jZ1012 : Box := packedBox #[1815,1815,1815,2607,3201,3399,3399,3795,3795] #[2607,2607,2607,3399,3795,3795,3795,4216,4216]
theorem jZ1013 : goRight jZ1008 7 3795 = jZ1012 :=
  box_congr _ _ (by decide) (by decide)

def jZ2156 : Tree := .split 0 2211 (.split 3 3003 (.split 4 3498 (.split 2 2211 (.assign 0 3 [298775,298775,298775,223956,137567] [0,0,0,-74819,-161208]) (.split 4 3333 (.assign 0 3 [250618,250618,254516,227854,174455] [-3898,-3898,0,-26662,-80061]) (.assign 4 8 [84754,91390,91390,116415,116415,116415,116415,116415,116415,116415] [-31661,-25025,-25025,0,0,0,0,0,0,0]))) (.assign 4 8 [99654,99654,99654,116415,116415,116415,116415,116415,116415,116415] [-16761,-16761,-16761,0,0,0,0,0,0,0])) (.split 4 3498 (.split 2 2211 (.split 3 3201 (.split 8 3993 (.split 5 3597 (.assign 3 4 [170507,174405,174405,173603,165364,165364] [-3898,0,0,-802,-9041,-9041]) (.assign 4 8 [67393,106368,106368,116415,116415,116415,116415,116415,116415,116415] [-49022,-10047,-10047,0,0,0,0,0,0,0])) (.split 4 3333 (.assign 0 3 [298775,298775,298775,193371,170557] [0,0,0,-105404,-128218]) (.assign 4 8 [84754,91390,91390,116415,123162,123162,123162,123162,123162,123162] [-38408,-31772,-31772,-6747,0,0,0,0,0,0]))) (.assign 3 9 [103430,103430,127427,127427,152452,152452,116415,116415,116415,116415,116415] [-49022,-49022,-25025,-25025,0,0,-36037,-36037,-36037,-36037,-36037])) (.split 6 3597 (.assign 0 5 [138754,138754,189607,199174,187080,163233,163233] [-49513,-49513,-9567,0,-12094,-25034,-25034]) (.split 1 2211 (.split 8 3993 (.assign 2 5 [112506,176317,180215,174985,174985,161466,161466] [-63811,0,0,-5230,-5230,-14851,-14851]) (.assign 4 8 [67393,91390,106368,116415,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,-6747,0,0,0,0,0,0])) (.split 7 3993 (.assign 1 5 [147285,147285,187467,187080,175372,175372,137837] [-40182,-40182,0,-387,-12095,-12095,-49630]) (.assign 4 8 [67393,91390,106368,123162,123162,123162,123162,123162,123162,123162] [-55769,-31772,-16794,0,0,0,0,0,0,0]))))) (.assign 4 8 [99654,99654,99654,116415,116415,116415,116415,116415,116415,116415] [-16761,-16761,-16761,0,0,0,0,0,0,0]))) (.assign 0 5 [189607,189607,189607,219066,164649,164649,164649] [-29459,-29459,-29459,0,-54417,-54417,-54417])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2157 : check table5 jZ1012 jZ2156 = true := by decide

def jZ2152 : Tree := .split 7 3795 jZ2154 jZ2156

theorem jZ2153 : check table5 jZ1008 jZ2152 = true := by
  rw [jZ2152,check,Bool.and_eq_true,jZ1011,jZ1013]
  exact ⟨jZ2155,jZ2157⟩

def jZ2148 : Tree := .split 4 3201 jZ2150 jZ2152

theorem jZ2149 : check table5 jZ1004 jZ2148 = true := by
  rw [jZ2148,check,Bool.and_eq_true,jZ1007,jZ1009]
  exact ⟨jZ2151,jZ2153⟩

def jZ1980 : Tree := .split 0 1815 jZ1982 jZ2148

theorem jZ1981 : check table5 jZ836 jZ1980 = true := by
  rw [jZ1980,check,Bool.and_eq_true,jZ839,jZ1005]
  exact ⟨jZ1983,jZ2149⟩

def jZ1014 : Box := packedBox #[1000,1815,1815,2607,2607,3399,3795,3795,3795] #[2607,2607,2607,3399,3795,3795,4216,4216,4216]
theorem jZ1015 : goRight jZ834 6 3795 = jZ1014 :=
  box_congr _ _ (by decide) (by decide)

def jZ2158 : Tree := .assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2159 : check table5 jZ1014 jZ2158 = true := by decide

def jZ1978 : Tree := .split 6 3795 jZ1980 jZ2158

theorem jZ1979 : check table5 jZ834 jZ1978 = true := by
  rw [jZ1978,check,Bool.and_eq_true,jZ837,jZ1015]
  exact ⟨jZ1981,jZ2159⟩

def jZ1874 : Tree := .split 1 1815 jZ1876 jZ1978

theorem jZ1875 : check table5 jZ730 jZ1874 = true := by
  rw [jZ1874,check,Bool.and_eq_true,jZ733,jZ835]
  exact ⟨jZ1877,jZ1979⟩

def jZ1016 : Box := packedBox #[1000,1000,1815,2607,2607,3795,3795,3795,3795] #[2607,2607,2607,3399,4216,4216,4216,4216,4216]
theorem jZ1017 : goRight jZ728 5 3795 = jZ1016 :=
  box_congr _ _ (by decide) (by decide)

def jZ2160 : Tree := .assign 5 7 [116415,116415,116415,116415,127850,127850,127850,127850,127850] [-11435,-11435,-11435,-11435,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2161 : check table5 jZ1016 jZ2160 = true := by decide

def jZ1872 : Tree := .split 5 3795 jZ1874 jZ2160

theorem jZ1873 : check table5 jZ728 jZ1872 = true := by
  rw [jZ1872,check,Bool.and_eq_true,jZ731,jZ1017]
  exact ⟨jZ1875,jZ2161⟩

def jZ1244 : Tree := .split 5 3399 jZ1246 jZ1872

theorem jZ1245 : check table5 jZ100 jZ1244 = true := by
  rw [jZ1244,check,Bool.and_eq_true,jZ103,jZ729]
  exact ⟨jZ1247,jZ1873⟩

def jZ1240 : Tree := .split 8 3795 jZ1242 jZ1244

theorem jZ1241 : check table5 jZ96 jZ1240 = true := by
  rw [jZ1240,check,Bool.and_eq_true,jZ99,jZ101]
  exact ⟨jZ1243,jZ1245⟩

def jZ1212 : Tree := .split 6 3399 jZ1214 jZ1240

theorem jZ1213 : check table5 jZ68 jZ1212 = true := by
  rw [jZ1212,check,Bool.and_eq_true,jZ71,jZ97]
  exact ⟨jZ1215,jZ1241⟩

def jZ1208 : Tree := .split 2 1815 jZ1210 jZ1212

theorem jZ1209 : check table5 jZ64 jZ1208 = true := by
  rw [jZ1208,check,Bool.and_eq_true,jZ67,jZ69]
  exact ⟨jZ1211,jZ1213⟩

def jZ1204 : Tree := .split 7 3399 jZ1206 jZ1208

theorem jZ1205 : check table5 jZ60 jZ1204 = true := by
  rw [jZ1204,check,Bool.and_eq_true,jZ63,jZ65]
  exact ⟨jZ1207,jZ1209⟩

def jZ1018 : Box := packedBox #[1000,1000,1000,3399,3399,3399,3399,3399,3399] #[2607,2607,2607,4216,4216,4216,4216,4216,4216]
theorem jZ1019 : goRight jZ58 3 3399 = jZ1018 :=
  box_congr _ _ (by decide) (by decide)

def jZ2162 : Tree := .assign 3 9 [152452,152452,152452,152452,152452,152452,91390,91390,91390,91390,91390] [0,0,0,0,0,0,-61062,-61062,-61062,-61062,-61062]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2163 : check table5 jZ1018 jZ2162 = true := by decide

def jZ1202 : Tree := .split 3 3399 jZ1204 jZ2162

theorem jZ1203 : check table5 jZ58 jZ1202 = true := by
  rw [jZ1202,check,Bool.and_eq_true,jZ61,jZ1019]
  exact ⟨jZ1205,jZ2163⟩

def jZ1020 : Box := packedBox #[1000,1000,2607,2607,2607,2607,2607,2607,3399] #[2607,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ1021 : goRight jZ56 2 2607 = jZ1020 :=
  box_congr _ _ (by decide) (by decide)

def jZ1022 : Box := packedBox #[1000,1000,2607,2607,2607,2607,2607,2607,3399] #[2607,3399,3399,3399,3399,3399,3399,4216,4216]
theorem jZ1023 : goLeft jZ1020 6 3399 = jZ1022 :=
  box_congr _ _ (by decide) (by decide)

def jZ2166 : Tree := .assign 2 5 [190108,190108,190108,190108,190108,114672,114672] [0,0,0,0,0,-75436,-75436]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2167 : check table5 jZ1022 jZ2166 = true := by decide

def jZ1024 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3399,3399] #[2607,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ1025 : goRight jZ1020 6 3399 = jZ1024 :=
  box_congr _ _ (by decide) (by decide)

def jZ1026 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3399,3399] #[2607,2607,4216,4216,4216,4216,4216,4216,4216]
theorem jZ1027 : goLeft jZ1024 1 2607 = jZ1026 :=
  box_congr _ _ (by decide) (by decide)

def jZ1028 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3399,3399] #[2607,2607,3795,3795,3795,3795,3795,3795,4216]
theorem jZ1029 : goLeft jZ1026 7 3795 = jZ1028 :=
  box_congr _ _ (by decide) (by decide)

def jZ2172 : Tree := .assign 2 5 [164649,164649,164649,164649,164649,164649,114672] [0,0,0,0,0,0,-49977]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2173 : check table5 jZ1028 jZ2172 = true := by decide

def jZ1030 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3795,3795] #[2607,2607,4216,4216,4216,4216,4216,4216,4216]
theorem jZ1031 : goRight jZ1026 7 3795 = jZ1030 :=
  box_congr _ _ (by decide) (by decide)

def jZ1032 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3795,3795] #[2607,2607,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1033 : goLeft jZ1030 5 3399 = jZ1032 :=
  box_congr _ _ (by decide) (by decide)

def jZ1034 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3795,3795] #[1815,2607,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1035 : goLeft jZ1032 0 1815 = jZ1034 :=
  box_congr _ _ (by decide) (by decide)

def jZ1036 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3795,3795] #[1815,1815,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1037 : goLeft jZ1034 1 1815 = jZ1036 :=
  box_congr _ _ (by decide) (by decide)

def jZ1038 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3795,3795] #[1815,1815,3399,3399,3399,3399,3993,3993,3993]
theorem jZ1039 : goLeft jZ1036 8 3993 = jZ1038 :=
  box_congr _ _ (by decide) (by decide)

def jZ2182 : Tree := .assign 2 5 [190108,190108,190108,190108,143461,143461,143461] [0,0,0,0,-46647,-46647,-46647]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2183 : check table5 jZ1038 jZ2182 = true := by decide

def jZ1040 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3795,3993] #[1815,1815,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1041 : goRight jZ1036 8 3993 = jZ1040 :=
  box_congr _ _ (by decide) (by decide)

def jZ1042 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3399,3795,3993] #[1815,1815,3399,3399,3399,3399,3795,4216,4216]
theorem jZ1043 : goLeft jZ1040 6 3795 = jZ1042 :=
  box_congr _ _ (by decide) (by decide)

def jZ2186 : Tree := .split 5 3003 (.assign 2 5 [216121,216121,216121,216121,164649,114672,114672] [0,0,0,0,-51472,-101449,-101449]) (.split 1 1419 (.split 5 3201 (.assign 2 5 [202266,202266,202266,212989,175372,125395,125395] [-10723,-10723,-10723,0,-37617,-87594,-87594]) (.split 4 3003 (.split 4 2805 (.split 7 3993 (.assign 2 5 [199633,199633,199633,210961,175977,154789,126000] [-11328,-11328,-11328,0,-34984,-56172,-84961]) (.split 0 1221 (.radial) (.assign 0 3 [214026,214026,232063,232063,232063] [-18037,-18037,0,0,0]))) (.assign 2 5 [181045,181045,198518,202885,175977,126000,126000] [-11328,-11328,-4367,0,-26908,-66373,-66373])) (.assign 2 5 [161316,161316,190108,190713,175977,126000,126000] [-11328,-11328,-605,0,-14736,-46644,-46644]))) (.split 5 3201 (.assign 2 5 [202266,202266,202266,212989,175372,125395,125395] [-10723,-10723,-10723,0,-37617,-87594,-87594]) (.split 0 1419 (.split 4 3003 (.split 7 3993 (.assign 2 5 [198518,198518,198518,209846,175977,154789,126000] [-11328,-11328,-11328,0,-33869,-55057,-83846]) (.split 4 2805 (.assign 0 3 [168880,238683,235373,235373,235373] [-69803,0,-3310,-3310,-3310]) (.assign 2 5 [181045,181045,198518,202885,175977,126000,126000] [-11328,-11328,-4367,0,-26908,-66373,-66373]))) (.assign 2 5 [161316,161316,190108,190713,175977,126000,126000] [-11328,-11328,-605,0,-14736,-46644,-46644])) (.split 4 3003 (.split 7 3993 (.assign 2 5 [198518,198518,198518,209846,175977,154789,126000] [-11328,-11328,-11328,0,-33869,-55057,-83846]) (.split 2 2805 (.assign 0 3 [235373,235373,267022,222790,222790] [-31649,-31649,0,-44232,-44232]) (.assign 2 5 [198518,198518,198518,202885,175977,136512,136512] [-4367,-4367,-4367,0,-26908,-66373,-66373]))) (.assign 2 5 [161316,161316,190108,190713,175977,126000,126000] [-11328,-11328,-605,0,-14736,-46644,-46644])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2187 : check table5 jZ1042 jZ2186 = true := by decide

def jZ1044 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3795,3795,3993] #[1815,1815,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1045 : goRight jZ1040 6 3795 = jZ1044 :=
  box_congr _ _ (by decide) (by decide)

def jZ1046 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3795,3795,3993] #[1815,1815,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1047 : goLeft jZ1044 2 3003 = jZ1046 :=
  box_congr _ _ (by decide) (by decide)

def jZ1048 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3795,3795,3993] #[1419,1419,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1049 : goLeft jZ1046 1 1419 = jZ1048 :=
  box_congr _ _ (by decide) (by decide)

def jZ1050 : Box := packedBox #[1000,1000,2607,2607,2607,2607,3795,3795,3993] #[1221,1419,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1051 : goLeft jZ1048 0 1221 = jZ1050 :=
  box_congr _ _ (by decide) (by decide)

def jZ2194 : Tree := .radial

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2195 : check table5 jZ1050 jZ2194 = true := by decide

def jZ1052 : Box := packedBox #[1221,1221,2607,2607,2607,2607,3795,3795,3993] #[1419,1419,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1053 : goRight jZ1048 0 1221 = jZ1052 :=
  box_congr _ _ (by decide) (by decide)

def jZ1054 : Box := packedBox #[1221,1221,2607,2607,2607,2607,3795,3795,3993] #[1419,1419,3003,3003,3003,3003,4216,4216,4216]
theorem jZ1055 : goLeft jZ1052 5 3003 = jZ1054 :=
  box_congr _ _ (by decide) (by decide)

def jZ2198 : Tree := .assign 0 4 [152389,152389,216121,216121,216121,216121] [-63732,-63732,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2199 : check table5 jZ1054 jZ2198 = true := by decide

def jZ1056 : Box := packedBox #[1221,1221,2607,2607,2607,3003,3795,3795,3993] #[1419,1419,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1057 : goRight jZ1052 5 3003 = jZ1056 :=
  box_congr _ _ (by decide) (by decide)

def jZ1058 : Box := packedBox #[1221,1221,2607,2607,2607,3003,3795,3795,3993] #[1419,1419,3003,3399,3399,3399,3993,3993,4216]
theorem jZ1059 : goLeft jZ1056 7 3993 = jZ1058 :=
  box_congr _ _ (by decide) (by decide)

def jZ2202 : Tree := .assign 2 5 [190108,190108,190108,208113,161466,161466,132677] [-18005,-18005,-18005,0,-46647,-46647,-75436]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2203 : check table5 jZ1058 jZ2202 = true := by decide

def jZ1060 : Box := packedBox #[1221,1221,2607,2607,2607,3003,3795,3993,3993] #[1419,1419,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1061 : goRight jZ1056 7 3993 = jZ1060 :=
  box_congr _ _ (by decide) (by decide)

def jZ1062 : Box := packedBox #[1221,1221,2607,2607,2607,3003,3795,3993,3993] #[1419,1419,3003,3003,3003,3399,4216,4216,4216]
theorem jZ1063 : goLeft jZ1060 4 3003 = jZ1062 :=
  box_congr _ _ (by decide) (by decide)

def jZ2206 : Tree := .split 8 4092 (.assign 2 5 [198518,198518,198518,220840,153816,153816,153816] [-22322,-22322,-22322,0,-67024,-67024,-67024]) (.split 6 3993 (.split 2 2805 (.split 5 3201 (.split 0 1320 (.radial) (.assign 0 4 [181610,181610,229459,222790,222790,153569] [-47849,-47849,0,-6669,-6669,-75890])) (.split 3 2805 (.split 4 2805 (.assign 0 3 [214026,214026,232063,232063,232063] [-18037,-18037,0,0,0]) (.split 0 1320 (.radial) (.assign 0 3 [226354,226354,232063,232063,180650] [-5709,-5709,0,0,-51413]))) (.assign 2 5 [181045,198518,198518,209342,165364,142969,142969] [-28297,-10824,-10824,0,-43978,-66373,-66373]))) (.assign 2 5 [198518,198518,198518,205444,161466,139071,139071] [-6926,-6926,-6926,0,-43978,-66373,-66373])) (.split 2 2805 (.split 5 3201 (.split 0 1320 (.radial) (.assign 0 4 [181610,181610,229459,222790,222790,153569] [-47849,-47849,0,-6669,-6669,-75890])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])) (.assign 2 5 [198518,198518,198518,209837,143464,143464,143464] [-11319,-11319,-11319,0,-66373,-66373,-66373])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2207 : check table5 jZ1062 jZ2206 = true := by decide

def jZ1064 : Box := packedBox #[1221,1221,2607,2607,3003,3003,3795,3993,3993] #[1419,1419,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1065 : goRight jZ1060 4 3003 = jZ1064 :=
  box_congr _ _ (by decide) (by decide)

def jZ2208 : Tree := .split 2 2805 (.split 3 3003 (.split 8 4092 (.assign 2 5 [167786,167786,190108,190108,153816,153816,153816] [-22322,-22322,0,0,-36292,-36292,-36292]) (.split 6 3993 (.split 7 4092 (.assign 2 5 [167786,167786,190108,190108,161466,149499,132677] [-18005,-18005,0,0,-28642,-36292,-53114]) (.split 5 3201 (.split 7 4158 (.assign 2 5 [176682,176682,202266,202266,161466,140842,132677] [-18005,-18005,0,0,-40800,-53845,-62010]) (.split 3 2805 (.split 6 3894 (.split 5 3102 (.assign 2 5 [180167,180167,208959,208959,168636,128857,128857] [-14185,-14185,0,0,-40323,-65495,-65495]) (.split 4 3102 (.assign 2 5 [176530,176530,205322,206904,170218,130439,130439] [-15767,-15767,-1582,0,-36686,-61858,-61858]) (.assign 2 5 [169420,169420,202266,202266,170218,130439,130439] [-15767,-15767,0,0,-32048,-54748,-54748]))) (.assign 6 6 [120136,126893,126893,127850,127850,127850,127850,127850] [-7714,-957,-957,0,0,0,0,0])) (.assign 2 5 [173474,190947,202266,202266,161466,139071,139071] [-24399,-6926,0,0,-40800,-58802,-58802]))) (.split 8 4158 (.assign 2 5 [164524,164524,190108,194006,165364,144740,144740] [-21903,-21903,-3898,0,-28642,-41687,-41687]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.split 4 3201 (.split 5 3201 (.split 7 4092 (.assign 2 5 [179944,179944,202266,202266,153816,153816,136994] [-22322,-22322,0,0,-48450,-48450,-65272]) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])) (.assign 4 8 [67393,67393,123162,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-2419,-2419,0,0,0,0,0,0])))) (.split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644]))) (.assign 2 5 [178789,178789,190108,190108,143464,143464,143464] [-11319,-11319,0,0,-46644,-46644,-46644])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2209 : check table5 jZ1064 jZ2208 = true := by decide

def jZ2204 : Tree := .split 4 3003 jZ2206 jZ2208

theorem jZ2205 : check table5 jZ1060 jZ2204 = true := by
  rw [jZ2204,check,Bool.and_eq_true,jZ1063,jZ1065]
  exact ⟨jZ2207,jZ2209⟩

def jZ2200 : Tree := .split 7 3993 jZ2202 jZ2204

theorem jZ2201 : check table5 jZ1056 jZ2200 = true := by
  rw [jZ2200,check,Bool.and_eq_true,jZ1059,jZ1061]
  exact ⟨jZ2203,jZ2205⟩

def jZ2196 : Tree := .split 5 3003 jZ2198 jZ2200

theorem jZ2197 : check table5 jZ1052 jZ2196 = true := by
  rw [jZ2196,check,Bool.and_eq_true,jZ1055,jZ1057]
  exact ⟨jZ2199,jZ2201⟩

def jZ2192 : Tree := .split 0 1221 jZ2194 jZ2196

theorem jZ2193 : check table5 jZ1048 jZ2192 = true := by
  rw [jZ2192,check,Bool.and_eq_true,jZ1051,jZ1053]
  exact ⟨jZ2195,jZ2197⟩

def jZ1066 : Box := packedBox #[1000,1419,2607,2607,2607,2607,3795,3795,3993] #[1815,1815,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1067 : goRight jZ1046 1 1419 = jZ1066 :=
  box_congr _ _ (by decide) (by decide)

def jZ1068 : Box := packedBox #[1000,1419,2607,2607,2607,2607,3795,3795,3993] #[1815,1815,3003,3003,3003,3003,4216,4216,4216]
theorem jZ1069 : goLeft jZ1066 5 3003 = jZ1068 :=
  box_congr _ _ (by decide) (by decide)

def jZ2212 : Tree := .assign 1 3 [191141,216121,216121,216121,216121] [-24980,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2213 : check table5 jZ1068 jZ2212 = true := by decide

def jZ1070 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3795,3993] #[1815,1815,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1071 : goRight jZ1066 5 3003 = jZ1070 :=
  box_congr _ _ (by decide) (by decide)

def jZ1072 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3795,3993] #[1419,1815,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1073 : goLeft jZ1070 0 1419 = jZ1072 :=
  box_congr _ _ (by decide) (by decide)

def jZ1074 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3795,3993] #[1419,1815,3003,3399,3399,3399,3993,3993,4216]
theorem jZ1075 : goLeft jZ1072 7 3993 = jZ1074 :=
  box_congr _ _ (by decide) (by decide)

def jZ2218 : Tree := .assign 2 5 [190108,190108,190108,208113,161466,161466,132677] [-18005,-18005,-18005,0,-46647,-46647,-75436]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2219 : check table5 jZ1074 jZ2218 = true := by decide

def jZ1076 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3993,3993] #[1419,1815,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1077 : goRight jZ1072 7 3993 = jZ1076 :=
  box_congr _ _ (by decide) (by decide)

def jZ1078 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3993,3993] #[1419,1815,3003,3003,3003,3399,4216,4216,4216]
theorem jZ1079 : goLeft jZ1076 4 3003 = jZ1078 :=
  box_congr _ _ (by decide) (by decide)

def jZ1080 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3993,3993] #[1419,1815,3003,3003,3003,3399,4092,4092,4092]
theorem jZ1081 : goLeft jZ1078 8 4092 = jZ1080 :=
  box_congr _ _ (by decide) (by decide)

def jZ2224 : Tree := .assign 2 5 [198518,198518,198518,220840,153816,153816,153816] [-22322,-22322,-22322,0,-67024,-67024,-67024]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2225 : check table5 jZ1080 jZ2224 = true := by decide

def jZ1082 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3993,4092] #[1419,1815,3003,3003,3003,3399,4216,4216,4216]
theorem jZ1083 : goRight jZ1078 8 4092 = jZ1082 :=
  box_congr _ _ (by decide) (by decide)

def jZ1084 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3993,4092] #[1419,1815,3003,3003,3003,3399,3993,4216,4216]
theorem jZ1085 : goLeft jZ1082 6 3993 = jZ1084 :=
  box_congr _ _ (by decide) (by decide)

def jZ1086 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3993,4092] #[1419,1815,2805,3003,3003,3399,3993,4216,4216]
theorem jZ1087 : goLeft jZ1084 2 2805 = jZ1086 :=
  box_congr _ _ (by decide) (by decide)

def jZ1088 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3795,3993,4092] #[1221,1815,2805,3003,3003,3399,3993,4216,4216]
theorem jZ1089 : goLeft jZ1086 0 1221 = jZ1088 :=
  box_congr _ _ (by decide) (by decide)

def jZ2232 : Tree := .split 3 2805 (.split 5 3201 (.split 7 4092 (.assign 2 5 [208004,208004,208004,226009,161466,149499,132677] [-18005,-18005,-18005,0,-64543,-76510,-93332]) (.split 4 2805 (.assign 0 3 [168880,238683,235373,235373,235373] [-69803,0,-3310,-3310,-3310]) (.split 8 4158 (.assign 2 5 [192475,192475,208004,214930,161466,140842,140842] [-18005,-18005,-6926,0,-53464,-69638,-69638]) (.split 1 1617 (.split 6 3894 (.split 0 1122 (.radial) (.split 4 2904 (.assign 2 5 [192818,192818,210291,215574,168636,128857,128857] [-14185,-14185,-5283,0,-46938,-78146,-78146]) (.assign 2 5 [184267,184267,208004,210260,168636,128857,128857] [-14185,-14185,-2256,0,-41624,-69595,-69595]))) (.assign 6 6 [120136,125581,126893,127850,127850,127850,127850,127850] [-7714,-2269,-957,0,0,0,0,0])) (.assign 1 3 [192865,232063,232063,222790,183562] [-10606,0,0,-9273,-19909]))))) (.split 4 2805 (.assign 0 3 [168880,238683,235373,235373,235373] [-69803,0,-3310,-3310,-3310]) (.split 1 1617 (.split 7 4092 (.assign 2 5 [184927,184927,198518,209342,165364,153397,136575] [-21903,-21903,-10824,0,-43978,-53433,-70255]) (.split 0 1122 (.radial) (.split 8 4158 (.assign 2 5 [182989,182989,198518,209342,165364,144740,144740] [-21903,-21903,-10824,0,-43978,-60152,-60152]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.split 7 4092 (.assign 2 5 [184927,184927,198518,209342,165364,153397,136575] [-21903,-21903,-10824,0,-43978,-53433,-70255]) (.split 0 1122 (.split 8 4158 (.assign 2 5 [182989,182989,198518,209342,165364,144740,144740] [-21903,-21903,-10824,0,-43978,-60152,-60152]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])) (.split 8 4158 (.assign 2 5 [182989,182989,198518,209342,165364,144740,144740] [-21903,-21903,-10824,0,-43978,-60152,-60152]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0]))))))) (.assign 2 5 [181045,198518,198518,205444,161466,139071,139071] [-24399,-6926,-6926,0,-43978,-66373,-66373])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2233 : check table5 jZ1088 jZ2232 = true := by decide

def jZ1090 : Box := packedBox #[1221,1419,2607,2607,2607,3003,3795,3993,4092] #[1419,1815,2805,3003,3003,3399,3993,4216,4216]
theorem jZ1091 : goRight jZ1086 0 1221 = jZ1090 :=
  box_congr _ _ (by decide) (by decide)

def jZ2234 : Tree := .split 3 2805 (.assign 0 3 [199931,238683,235373,235373,173736] [-21347,0,-3310,-3310,-47542]) (.assign 2 5 [181045,198518,198518,205444,161466,139071,139071] [-24399,-6926,-6926,0,-43978,-66373,-66373])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2235 : check table5 jZ1090 jZ2234 = true := by decide

def jZ2230 : Tree := .split 0 1221 jZ2232 jZ2234

theorem jZ2231 : check table5 jZ1086 jZ2230 = true := by
  rw [jZ2230,check,Bool.and_eq_true,jZ1089,jZ1091]
  exact ⟨jZ2233,jZ2235⟩

def jZ1092 : Box := packedBox #[1000,1419,2805,2805,2805,3003,3795,3993,4092] #[1419,1815,3003,3003,3003,3399,3993,4216,4216]
theorem jZ1093 : goRight jZ1084 2 2805 = jZ1092 :=
  box_congr _ _ (by decide) (by decide)

def jZ2236 : Tree := .assign 2 5 [198518,198518,198518,205444,161466,139071,139071] [-6926,-6926,-6926,0,-43978,-66373,-66373]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2237 : check table5 jZ1092 jZ2236 = true := by decide

def jZ2228 : Tree := .split 2 2805 jZ2230 jZ2236

theorem jZ2229 : check table5 jZ1084 jZ2228 = true := by
  rw [jZ2228,check,Bool.and_eq_true,jZ1087,jZ1093]
  exact ⟨jZ2231,jZ2237⟩

def jZ1094 : Box := packedBox #[1000,1419,2607,2607,2607,3003,3993,3993,4092] #[1419,1815,3003,3003,3003,3399,4216,4216,4216]
theorem jZ1095 : goRight jZ1082 6 3993 = jZ1094 :=
  box_congr _ _ (by decide) (by decide)

def jZ2238 : Tree := .split 2 2805 (.split 0 1221 (.split 4 2805 (.assign 0 3 [168880,238683,235373,235373,235373] [-69803,0,-3310,-3310,-3310]) (.split 5 3201 (.split 1 1617 (.split 3 2805 (.split 6 4092 (.split 7 4092 (.split 4 2904 (.assign 2 5 [196700,196700,210291,219022,153816,153816,136994] [-22322,-22322,-8731,0,-65206,-65206,-82028]) (.assign 2 5 [189550,189550,208004,211872,153816,153816,136994] [-22322,-22322,-3868,0,-58056,-58056,-74878])) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0])) (.split 6 4092 (.assign 2 5 [190531,208004,208004,216735,153816,140876,140876] [-26204,-8731,-8731,0,-62919,-75859,-75859]) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0]))) (.assign 1 3 [190261,229459,222790,222790,183562] [-10606,0,-6669,-6669,-17305])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))) (.split 3 2805 (.assign 0 3 [199931,238683,235373,235373,173736] [-21347,0,-3310,-3310,-47542]) (.split 5 3201 (.split 6 4092 (.assign 2 5 [190531,208004,208004,216735,153816,140876,140876] [-26204,-8731,-8731,0,-62919,-75859,-75859]) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])))) (.assign 2 5 [198518,198518,198518,209837,143464,143464,143464] [-11319,-11319,-11319,0,-66373,-66373,-66373])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2239 : check table5 jZ1094 jZ2238 = true := by decide

def jZ2226 : Tree := .split 6 3993 jZ2228 jZ2238

theorem jZ2227 : check table5 jZ1082 jZ2226 = true := by
  rw [jZ2226,check,Bool.and_eq_true,jZ1085,jZ1095]
  exact ⟨jZ2229,jZ2239⟩

def jZ2222 : Tree := .split 8 4092 jZ2224 jZ2226

theorem jZ2223 : check table5 jZ1078 jZ2222 = true := by
  rw [jZ2222,check,Bool.and_eq_true,jZ1081,jZ1083]
  exact ⟨jZ2225,jZ2227⟩

def jZ1096 : Box := packedBox #[1000,1419,2607,2607,3003,3003,3795,3993,3993] #[1419,1815,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1097 : goRight jZ1076 4 3003 = jZ1096 :=
  box_congr _ _ (by decide) (by decide)

def jZ1098 : Box := packedBox #[1000,1419,2607,2607,3003,3003,3795,3993,3993] #[1419,1815,2805,3399,3399,3399,4216,4216,4216]
theorem jZ1099 : goLeft jZ1096 2 2805 = jZ1098 :=
  box_congr _ _ (by decide) (by decide)

def jZ1100 : Box := packedBox #[1000,1419,2607,2607,3003,3003,3795,3993,3993] #[1419,1815,2805,3003,3399,3399,4216,4216,4216]
theorem jZ1101 : goLeft jZ1098 3 3003 = jZ1100 :=
  box_congr _ _ (by decide) (by decide)

def jZ1102 : Box := packedBox #[1000,1419,2607,2607,3003,3003,3795,3993,3993] #[1419,1815,2805,3003,3399,3399,4092,4092,4092]
theorem jZ1103 : goLeft jZ1100 8 4092 = jZ1102 :=
  box_congr _ _ (by decide) (by decide)

def jZ2246 : Tree := .assign 2 5 [167786,167786,190108,190108,153816,153816,153816] [-22322,-22322,0,0,-36292,-36292,-36292]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2247 : check table5 jZ1102 jZ2246 = true := by decide

def jZ1104 : Box := packedBox #[1000,1419,2607,2607,3003,3003,3795,3993,4092] #[1419,1815,2805,3003,3399,3399,4216,4216,4216]
theorem jZ1105 : goRight jZ1100 8 4092 = jZ1104 :=
  box_congr _ _ (by decide) (by decide)

def jZ1106 : Box := packedBox #[1000,1419,2607,2607,3003,3003,3795,3993,4092] #[1419,1815,2805,3003,3399,3399,3993,4216,4216]
theorem jZ1107 : goLeft jZ1104 6 3993 = jZ1106 :=
  box_congr _ _ (by decide) (by decide)

def jZ2250 : Tree := .split 7 4092 (.assign 2 5 [167786,167786,190108,190108,161466,149499,132677] [-18005,-18005,0,0,-28642,-36292,-53114]) (.split 0 1221 (.split 8 4158 (.assign 2 5 [164524,164524,190108,190108,161466,140842,140842] [-18005,-18005,0,0,-28642,-41687,-41687]) (.split 5 3201 (.split 6 3894 (.split 3 2805 (.split 4 3102 (.assign 2 5 [176530,176530,205322,205322,168636,128857,128857] [-14185,-14185,0,0,-36686,-61858,-61858]) (.assign 2 5 [169420,169420,202266,202266,170218,130439,130439] [-15767,-15767,0,0,-32048,-54748,-54748])) (.assign 2 5 [173474,190947,202266,202266,168636,137428,137428] [-22756,-5283,0,0,-33630,-58802,-58802])) (.assign 6 6 [120136,125581,126893,127850,127850,127850,127850,127850] [-7714,-2269,-957,0,0,0,0,0])) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0]))) (.split 8 4158 (.assign 2 5 [164524,164524,190108,190108,161466,140842,140842] [-18005,-18005,0,0,-28642,-41687,-41687]) (.split 5 3201 (.split 6 3894 (.split 3 2805 (.split 4 3102 (.assign 2 5 [176530,176530,205322,205322,168636,128857,128857] [-14185,-14185,0,0,-36686,-61858,-61858]) (.assign 2 5 [169420,169420,202266,202266,170218,130439,130439] [-15767,-15767,0,0,-32048,-54748,-54748])) (.assign 2 5 [173474,190947,202266,202266,168636,137428,137428] [-22756,-5283,0,0,-33630,-58802,-58802])) (.assign 6 6 [120136,125581,126893,127850,127850,127850,127850,127850] [-7714,-2269,-957,0,0,0,0,0])) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2251 : check table5 jZ1106 jZ2250 = true := by decide

def jZ1108 : Box := packedBox #[1000,1419,2607,2607,3003,3003,3993,3993,4092] #[1419,1815,2805,3003,3399,3399,4216,4216,4216]
theorem jZ1109 : goRight jZ1104 6 3993 = jZ1108 :=
  box_congr _ _ (by decide) (by decide)

def jZ2252 : Tree := .split 4 3201 (.split 0 1221 (.split 5 3201 (.split 3 2805 (.split 7 4092 (.assign 2 5 [179944,179944,202266,202266,153816,153816,136994] [-22322,-22322,0,0,-48450,-48450,-65272]) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.split 6 4092 (.assign 2 5 [173474,190947,202266,202266,153816,140876,140876] [-26204,-8731,0,0,-48450,-58802,-58802]) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])) (.split 5 3201 (.split 3 2805 (.split 7 4092 (.assign 2 5 [179944,179944,202266,202266,153816,153816,136994] [-22322,-22322,0,0,-48450,-48450,-65272]) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.split 6 4092 (.assign 2 5 [173474,190947,202266,202266,153816,140876,140876] [-26204,-8731,0,0,-48450,-58802,-58802]) (.assign 6 6 [125581,125581,125581,127850,127850,127850,127850,127850] [-2269,-2269,-2269,0,0,0,0,0]))) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))) (.assign 4 8 [67393,67393,123162,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-2419,-2419,0,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2253 : check table5 jZ1108 jZ2252 = true := by decide

def jZ2248 : Tree := .split 6 3993 jZ2250 jZ2252

theorem jZ2249 : check table5 jZ1104 jZ2248 = true := by
  rw [jZ2248,check,Bool.and_eq_true,jZ1107,jZ1109]
  exact ⟨jZ2251,jZ2253⟩

def jZ2244 : Tree := .split 8 4092 jZ2246 jZ2248

theorem jZ2245 : check table5 jZ1100 jZ2244 = true := by
  rw [jZ2244,check,Bool.and_eq_true,jZ1103,jZ1105]
  exact ⟨jZ2247,jZ2249⟩

def jZ1110 : Box := packedBox #[1000,1419,2607,3003,3003,3003,3795,3993,3993] #[1419,1815,2805,3399,3399,3399,4216,4216,4216]
theorem jZ1111 : goRight jZ1098 3 3003 = jZ1110 :=
  box_congr _ _ (by decide) (by decide)

def jZ2254 : Tree := .split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2255 : check table5 jZ1110 jZ2254 = true := by decide

def jZ2242 : Tree := .split 3 3003 jZ2244 jZ2254

theorem jZ2243 : check table5 jZ1098 jZ2242 = true := by
  rw [jZ2242,check,Bool.and_eq_true,jZ1101,jZ1111]
  exact ⟨jZ2245,jZ2255⟩

def jZ1112 : Box := packedBox #[1000,1419,2805,2805,3003,3003,3795,3993,3993] #[1419,1815,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1113 : goRight jZ1096 2 2805 = jZ1112 :=
  box_congr _ _ (by decide) (by decide)

def jZ2256 : Tree := .assign 2 5 [178789,178789,190108,190108,143464,143464,143464] [-11319,-11319,0,0,-46644,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2257 : check table5 jZ1112 jZ2256 = true := by decide

def jZ2240 : Tree := .split 2 2805 jZ2242 jZ2256

theorem jZ2241 : check table5 jZ1096 jZ2240 = true := by
  rw [jZ2240,check,Bool.and_eq_true,jZ1099,jZ1113]
  exact ⟨jZ2243,jZ2257⟩

def jZ2220 : Tree := .split 4 3003 jZ2222 jZ2240

theorem jZ2221 : check table5 jZ1076 jZ2220 = true := by
  rw [jZ2220,check,Bool.and_eq_true,jZ1079,jZ1097]
  exact ⟨jZ2223,jZ2241⟩

def jZ2216 : Tree := .split 7 3993 jZ2218 jZ2220

theorem jZ2217 : check table5 jZ1072 jZ2216 = true := by
  rw [jZ2216,check,Bool.and_eq_true,jZ1075,jZ1077]
  exact ⟨jZ2219,jZ2221⟩

def jZ1114 : Box := packedBox #[1419,1419,2607,2607,2607,3003,3795,3795,3993] #[1815,1815,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1115 : goRight jZ1070 0 1419 = jZ1114 :=
  box_congr _ _ (by decide) (by decide)

def jZ2258 : Tree := .split 7 3993 (.assign 2 5 [190108,190108,190108,208113,161466,161466,132677] [-18005,-18005,-18005,0,-46647,-46647,-75436]) (.split 4 3003 (.split 2 2805 (.assign 0 3 [235373,235373,267022,222790,222790] [-31649,-31649,0,-44232,-44232]) (.assign 2 5 [198518,198518,198518,209837,143464,143464,143464] [-11319,-11319,-11319,0,-66373,-66373,-66373])) (.split 2 2805 (.split 3 3003 (.split 8 4092 (.assign 2 5 [167786,167786,190108,190108,153816,153816,153816] [-22322,-22322,0,0,-36292,-36292,-36292]) (.split 6 3993 (.split 7 4092 (.assign 2 5 [167786,167786,190108,190108,161466,149499,132677] [-18005,-18005,0,0,-28642,-36292,-53114]) (.split 5 3201 (.split 3 2805 (.assign 0 4 [156569,156569,232063,232063,136660,136660] [0,0,0,0,-19909,-19909]) (.assign 2 5 [173474,190947,202266,202266,161466,139071,139071] [-24399,-6926,0,0,-40800,-58802,-58802])) (.split 8 4158 (.assign 2 5 [164524,164524,190108,194006,165364,144740,144740] [-21903,-21903,-3898,0,-28642,-41687,-41687]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.split 4 3201 (.split 5 3201 (.split 7 4092 (.assign 2 5 [179944,179944,202266,202266,153816,153816,136994] [-22322,-22322,0,0,-48450,-48450,-65272]) (.assign 6 6 [123162,125581,125581,127850,127850,127850,127850,127850] [-4688,-2269,-2269,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0])) (.assign 4 8 [67393,67393,123162,123162,125581,125581,125581,125581,125581,125581] [-58188,-58188,-2419,-2419,0,0,0,0,0,0])))) (.split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644]))) (.assign 2 5 [178789,178789,190108,190108,143464,143464,143464] [-11319,-11319,0,0,-46644,-46644,-46644])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2259 : check table5 jZ1114 jZ2258 = true := by decide

def jZ2214 : Tree := .split 0 1419 jZ2216 jZ2258

theorem jZ2215 : check table5 jZ1070 jZ2214 = true := by
  rw [jZ2214,check,Bool.and_eq_true,jZ1073,jZ1115]
  exact ⟨jZ2217,jZ2259⟩

def jZ2210 : Tree := .split 5 3003 jZ2212 jZ2214

theorem jZ2211 : check table5 jZ1066 jZ2210 = true := by
  rw [jZ2210,check,Bool.and_eq_true,jZ1069,jZ1071]
  exact ⟨jZ2213,jZ2215⟩

def jZ2190 : Tree := .split 1 1419 jZ2192 jZ2210

theorem jZ2191 : check table5 jZ1046 jZ2190 = true := by
  rw [jZ2190,check,Bool.and_eq_true,jZ1049,jZ1067]
  exact ⟨jZ2193,jZ2211⟩

def jZ1116 : Box := packedBox #[1000,1000,3003,3003,3003,3003,3795,3795,3993] #[1815,1815,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1117 : goRight jZ1044 2 3003 = jZ1116 :=
  box_congr _ _ (by decide) (by decide)

def jZ2260 : Tree := .assign 2 5 [190108,190108,190108,190108,143464,143464,143464] [0,0,0,0,-46644,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2261 : check table5 jZ1116 jZ2260 = true := by decide

def jZ2188 : Tree := .split 2 3003 jZ2190 jZ2260

theorem jZ2189 : check table5 jZ1044 jZ2188 = true := by
  rw [jZ2188,check,Bool.and_eq_true,jZ1047,jZ1117]
  exact ⟨jZ2191,jZ2261⟩

def jZ2184 : Tree := .split 6 3795 jZ2186 jZ2188

theorem jZ2185 : check table5 jZ1040 jZ2184 = true := by
  rw [jZ2184,check,Bool.and_eq_true,jZ1043,jZ1045]
  exact ⟨jZ2187,jZ2189⟩

def jZ2180 : Tree := .split 8 3993 jZ2182 jZ2184

theorem jZ2181 : check table5 jZ1036 jZ2180 = true := by
  rw [jZ2180,check,Bool.and_eq_true,jZ1039,jZ1041]
  exact ⟨jZ2183,jZ2185⟩

def jZ1118 : Box := packedBox #[1000,1815,2607,2607,2607,2607,3399,3795,3795] #[1815,2607,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1119 : goRight jZ1034 1 1815 = jZ1118 :=
  box_congr _ _ (by decide) (by decide)

def jZ1120 : Box := packedBox #[1000,1815,2607,2607,2607,2607,3399,3795,3795] #[1815,2607,3399,3399,3399,3399,3993,3993,3993]
theorem jZ1121 : goLeft jZ1118 8 3993 = jZ1120 :=
  box_congr _ _ (by decide) (by decide)

def jZ2264 : Tree := .assign 2 5 [190108,190108,190108,190108,143461,143461,143461] [0,0,0,0,-46647,-46647,-46647]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2265 : check table5 jZ1120 jZ2264 = true := by decide

def jZ1122 : Box := packedBox #[1000,1815,2607,2607,2607,2607,3399,3795,3993] #[1815,2607,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1123 : goRight jZ1118 8 3993 = jZ1122 :=
  box_congr _ _ (by decide) (by decide)

def jZ1124 : Box := packedBox #[1000,1815,2607,2607,2607,2607,3399,3795,3993] #[1815,2607,3399,3399,3399,3399,3795,4216,4216]
theorem jZ1125 : goLeft jZ1122 6 3795 = jZ1124 :=
  box_congr _ _ (by decide) (by decide)

def jZ2268 : Tree := .split 5 3003 (.assign 2 5 [216121,216121,216121,216121,164649,114672,114672] [0,0,0,0,-51472,-101449,-101449]) (.split 0 1419 (.split 5 3201 (.assign 2 5 [202266,202266,202266,212989,175372,125395,125395] [-10723,-10723,-10723,0,-37617,-87594,-87594]) (.split 4 3003 (.split 4 2805 (.assign 0 3 [173406,247735,239899,239899,239899] [-74329,0,-7836,-7836,-7836]) (.assign 2 5 [181045,181045,198518,202885,175977,126000,126000] [-11328,-11328,-4367,0,-26908,-66373,-66373])) (.assign 2 5 [161316,161316,190108,190713,175977,126000,126000] [-11328,-11328,-605,0,-14736,-46644,-46644]))) (.split 4 3003 (.assign 0 3 [198976,231791,223956,223956,223956] [-32815,0,-7835,-7835,-7835]) (.split 3 3003 (.split 4 3201 (.assign 2 5 [166300,166300,195092,195092,175372,125395,125395] [-10723,-10723,0,0,-19720,-51628,-51628]) (.assign 2 5 [154057,154057,190108,190108,175977,126000,126000] [-11328,-11328,0,0,-14131,-39385,-39385])) (.assign 2 5 [161316,190108,190108,190108,175372,143464,143464] [-28792,0,0,0,-14736,-46644,-46644]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2269 : check table5 jZ1124 jZ2268 = true := by decide

def jZ1126 : Box := packedBox #[1000,1815,2607,2607,2607,2607,3795,3795,3993] #[1815,2607,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1127 : goRight jZ1122 6 3795 = jZ1126 :=
  box_congr _ _ (by decide) (by decide)

def jZ1128 : Box := packedBox #[1000,1815,2607,2607,2607,2607,3795,3795,3993] #[1815,2607,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1129 : goLeft jZ1126 2 3003 = jZ1128 :=
  box_congr _ _ (by decide) (by decide)

def jZ1130 : Box := packedBox #[1000,1815,2607,2607,2607,2607,3795,3795,3993] #[1419,2607,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1131 : goLeft jZ1128 0 1419 = jZ1130 :=
  box_congr _ _ (by decide) (by decide)

def jZ2274 : Tree := .split 5 3003 (.assign 1 3 [231791,223956,223956,223956,223956] [0,-7835,-7835,-7835,-7835]) (.split 4 3003 (.split 7 3993 (.assign 2 5 [198518,198518,198518,216523,161466,161466,132677] [-18005,-18005,-18005,0,-55057,-55057,-83846]) (.split 1 2211 (.split 5 3201 (.assign 1 3 [201488,216121,216121,216121,193371] [0,0,0,0,-8117]) (.split 6 3993 (.split 5 3300 (.assign 1 3 [189186,216121,216121,216121,176496] [0,0,0,0,-12690]) (.assign 5 7 [81005,116415,123162,123162,127850,127850,127850,127850,127850] [-46845,-11435,-4688,-4688,0,0,0,0,0])) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0]))) (.assign 1 3 [207210,216121,216121,216121,189607] [0,0,0,0,-17603]))) (.split 7 3993 (.assign 2 5 [172103,172103,190108,190108,161466,161466,132677] [-18005,-18005,0,0,-28642,-28642,-57431]) (.split 3 3003 (.split 5 3201 (.assign 1 3 [201488,216121,216121,208004,208004] [-14633,0,0,-8117,-8117]) (.split 1 2211 (.split 8 4092 (.assign 2 5 [167786,167786,190108,195424,159132,159132,159132] [-27638,-27638,-5316,0,-36292,-36292,-36292]) (.split 6 3993 (.split 7 4092 (.assign 2 5 [167786,167786,190108,194006,165364,153397,136575] [-21903,-21903,-3898,0,-28642,-36292,-53114]) (.split 0 1221 (.split 8 4158 (.assign 2 5 [164524,164524,190108,194006,165364,144740,144740] [-21903,-21903,-3898,0,-28642,-41687,-41687]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])) (.split 8 4158 (.assign 2 5 [164524,164524,190108,194006,165364,144740,144740] [-21903,-21903,-3898,0,-28642,-41687,-41687]) (.assign 5 7 [67393,116415,125581,126893,127850,127850,127850,127850,127850] [-60457,-11435,-2269,-957,0,0,0,0,0])))) (.assign 5 7 [67393,123162,123162,125581,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-2269,0,0,0,0,0]))) (.split 2 2805 (.assign 1 3 [213879,223905,222790,199633,199633] [-10026,0,-1115,-24272,-24272]) (.assign 2 5 [178789,178789,190108,197367,150723,150723,150723] [-18578,-18578,-7259,0,-46644,-46644,-46644])))) (.split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2275 : check table5 jZ1130 jZ2274 = true := by decide

def jZ1132 : Box := packedBox #[1419,1815,2607,2607,2607,2607,3795,3795,3993] #[1815,2607,3003,3399,3399,3399,4216,4216,4216]
theorem jZ1133 : goRight jZ1128 0 1419 = jZ1132 :=
  box_congr _ _ (by decide) (by decide)

def jZ2276 : Tree := .split 4 3003 (.assign 0 3 [198976,231791,223956,223956,223956] [-32815,0,-7835,-7835,-7835]) (.split 3 3003 (.split 7 3993 (.assign 2 5 [172103,172103,190108,190108,161466,161466,132677] [-18005,-18005,0,0,-28642,-28642,-57431]) (.split 1 2211 (.split 5 3201 (.assign 0 4 [144777,201488,216121,216121,193371,193371] [-56711,0,0,0,-8117,-8117]) (.split 6 3993 (.split 7 4092 (.assign 2 5 [167786,167786,190108,194006,165364,153397,136575] [-21903,-21903,-3898,0,-28642,-36292,-53114]) (.split 4 3201 (.split 3 2805 (.assign 0 3 [212252,268963,250513,250513,151800] [-15140,0,-18450,-18450,-75592]) (.assign 2 5 [166300,183773,195092,198990,165364,142969,142969] [-28297,-10824,-3898,0,-33626,-51628,-51628])) (.assign 4 8 [67393,67393,116415,125581,125581,125581,125581,125581,125581,125581] [-58188,-58188,-9166,0,0,0,0,0,0,0]))) (.assign 5 7 [67393,123162,123162,123162,127850,127850,127850,127850,127850] [-60457,-4688,-4688,-4688,0,0,0,0,0]))) (.split 2 2805 (.assign 1 3 [213879,223905,222790,199633,199633] [-10026,0,-1115,-24272,-24272]) (.assign 2 5 [178789,178789,190108,190108,143464,143464,143464] [-11319,-11319,0,0,-46644,-46644,-46644])))) (.split 5 3201 (.assign 2 5 [173474,202266,202266,202266,143464,143464,143464] [-28792,0,0,0,-58802,-58802,-58802]) (.assign 2 5 [161316,190108,190108,197367,150723,150723,150723] [-36051,-7259,-7259,0,-46644,-46644,-46644])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2277 : check table5 jZ1132 jZ2276 = true := by decide

def jZ2272 : Tree := .split 0 1419 jZ2274 jZ2276

theorem jZ2273 : check table5 jZ1128 jZ2272 = true := by
  rw [jZ2272,check,Bool.and_eq_true,jZ1131,jZ1133]
  exact ⟨jZ2275,jZ2277⟩

def jZ1134 : Box := packedBox #[1000,1815,3003,3003,3003,3003,3795,3795,3993] #[1815,2607,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1135 : goRight jZ1126 2 3003 = jZ1134 :=
  box_congr _ _ (by decide) (by decide)

def jZ2278 : Tree := .assign 2 5 [190108,190108,190108,190108,143464,143464,143464] [0,0,0,0,-46644,-46644,-46644]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2279 : check table5 jZ1134 jZ2278 = true := by decide

def jZ2270 : Tree := .split 2 3003 jZ2272 jZ2278

theorem jZ2271 : check table5 jZ1126 jZ2270 = true := by
  rw [jZ2270,check,Bool.and_eq_true,jZ1129,jZ1135]
  exact ⟨jZ2273,jZ2279⟩

def jZ2266 : Tree := .split 6 3795 jZ2268 jZ2270

theorem jZ2267 : check table5 jZ1122 jZ2266 = true := by
  rw [jZ2266,check,Bool.and_eq_true,jZ1125,jZ1127]
  exact ⟨jZ2269,jZ2271⟩

def jZ2262 : Tree := .split 8 3993 jZ2264 jZ2266

theorem jZ2263 : check table5 jZ1118 jZ2262 = true := by
  rw [jZ2262,check,Bool.and_eq_true,jZ1121,jZ1123]
  exact ⟨jZ2265,jZ2267⟩

def jZ2178 : Tree := .split 1 1815 jZ2180 jZ2262

theorem jZ2179 : check table5 jZ1034 jZ2178 = true := by
  rw [jZ2178,check,Bool.and_eq_true,jZ1037,jZ1119]
  exact ⟨jZ2181,jZ2263⟩

def jZ1136 : Box := packedBox #[1815,1815,2607,2607,2607,2607,3399,3795,3795] #[2607,2607,3399,3399,3399,3399,4216,4216,4216]
theorem jZ1137 : goRight jZ1032 0 1815 = jZ1136 :=
  box_congr _ _ (by decide) (by decide)

def jZ2280 : Tree := .assign 0 4 [158102,158102,190108,190108,190108,190108] [-32006,-32006,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2281 : check table5 jZ1136 jZ2280 = true := by decide

def jZ2176 : Tree := .split 0 1815 jZ2178 jZ2280

theorem jZ2177 : check table5 jZ1032 jZ2176 = true := by
  rw [jZ2176,check,Bool.and_eq_true,jZ1035,jZ1137]
  exact ⟨jZ2179,jZ2281⟩

def jZ1138 : Box := packedBox #[1000,1000,2607,2607,2607,3399,3399,3795,3795] #[2607,2607,4216,4216,4216,4216,4216,4216,4216]
theorem jZ1139 : goRight jZ1030 5 3399 = jZ1138 :=
  box_congr _ _ (by decide) (by decide)

def jZ2282 : Tree := .split 2 3399 (.split 4 3399 (.split 5 3795 (.split 1 1815 (.split 8 3993 (.assign 2 5 [164649,164649,164649,185750,164562,164562,164562] [-21101,-21101,-21101,0,-21188,-21188,-21188]) (.split 6 3795 (.split 6 3597 (.assign 2 5 [186954,186954,186954,183151,183151,114672,114672] [0,0,0,-3803,-3803,-72282,-72282]) (.assign 5 7 [91390,106368,116415,123162,127850,127850,127850,127850,127850] [-36460,-21482,-11435,-4688,0,0,0,0,0])) (.assign 5 7 [91390,116415,116415,123162,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-4688,0,0,0,0,0]))) (.split 6 3795 (.split 0 1815 (.split 6 3597 (.assign 2 5 [186954,186954,186954,183151,183151,114672,114672] [0,0,0,-3803,-3803,-72282,-72282]) (.split 0 1419 (.split 7 3993 (.assign 2 5 [164649,164649,164649,169755,169755,148567,119778] [-5106,-5106,-5106,0,0,-21188,-49977]) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])) (.split 7 3993 (.assign 2 5 [164649,164649,164649,169755,169755,148567,119778] [-5106,-5106,-5106,0,0,-21188,-49977]) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0])))) (.split 6 3597 (.assign 0 5 [120677,120677,190108,190108,190108,145726,145726] [-32006,-32006,0,0,0,-6957,-6957]) (.split 4 3003 (.assign 0 3 [231791,231791,223956,223956,223956] [0,0,-7835,-7835,-7835]) (.split 7 3993 (.assign 2 5 [162984,162984,180989,175372,175372,154184,125395] [-10723,-10723,0,-5617,-5617,-19523,-48312]) (.assign 5 7 [91390,106368,123162,123162,127850,127850,127850,127850,127850] [-36460,-21482,-4688,-4688,0,0,0,0,0]))))) (.assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0]))) (.assign 5 7 [116415,116415,116415,116415,127850,127850,127850,127850,127850] [-11435,-11435,-11435,-11435,0,0,0,0,0])) (.assign 4 8 [91390,91390,91390,116415,116415,116415,116415,116415,116415,116415] [-25025,-25025,-25025,0,0,0,0,0,0,0])) (.assign 2 10 [127427,127427,127427,127427,127427,152452,152452,91390,91390,91390,91390,91390] [0,0,0,0,0,0,0,-36037,-36037,-36037,-36037,-36037])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2283 : check table5 jZ1138 jZ2282 = true := by decide

def jZ2174 : Tree := .split 5 3399 jZ2176 jZ2282

theorem jZ2175 : check table5 jZ1030 jZ2174 = true := by
  rw [jZ2174,check,Bool.and_eq_true,jZ1033,jZ1139]
  exact ⟨jZ2177,jZ2283⟩

def jZ2170 : Tree := .split 7 3795 jZ2172 jZ2174

theorem jZ2171 : check table5 jZ1026 jZ2170 = true := by
  rw [jZ2170,check,Bool.and_eq_true,jZ1029,jZ1031]
  exact ⟨jZ2173,jZ2175⟩

def jZ1140 : Box := packedBox #[1000,2607,2607,2607,2607,2607,3399,3399,3399] #[2607,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ1141 : goRight jZ1024 1 2607 = jZ1140 :=
  box_congr _ _ (by decide) (by decide)

def jZ2284 : Tree := .split 6 3795 (.assign 1 6 [164649,164649,164649,164649,164649,164649,114672,114672] [0,0,0,0,0,0,-49977,-49977]) (.split 5 3399 (.assign 1 6 [190108,190108,190108,190108,190108,114672,114672,114672] [0,0,0,0,0,-75436,-75436,-75436]) (.assign 5 7 [91390,116415,116415,116415,127850,127850,127850,127850,127850] [-36460,-11435,-11435,-11435,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2285 : check table5 jZ1140 jZ2284 = true := by decide

def jZ2168 : Tree := .split 1 2607 jZ2170 jZ2284

theorem jZ2169 : check table5 jZ1024 jZ2168 = true := by
  rw [jZ2168,check,Bool.and_eq_true,jZ1027,jZ1141]
  exact ⟨jZ2171,jZ2285⟩

def jZ2164 : Tree := .split 6 3399 jZ2166 jZ2168

theorem jZ2165 : check table5 jZ1020 jZ2164 = true := by
  rw [jZ2164,check,Bool.and_eq_true,jZ1023,jZ1025]
  exact ⟨jZ2167,jZ2169⟩

def jZ1200 : Tree := .split 2 2607 jZ1202 jZ2164

theorem jZ1201 : check table5 jZ56 jZ1200 = true := by
  rw [jZ1200,check,Bool.and_eq_true,jZ59,jZ1021]
  exact ⟨jZ1203,jZ2165⟩

def jZ1196 : Tree := .split 8 3399 jZ1198 jZ1200

theorem jZ1197 : check table5 jZ52 jZ1196 = true := by
  rw [jZ1196,check,Bool.and_eq_true,jZ55,jZ57]
  exact ⟨jZ1199,jZ1201⟩

def jZ1152 : Tree := .split 3 2607 jZ1154 jZ1196

theorem jZ1153 : check table5 jZ8 jZ1152 = true := by
  rw [jZ1152,check,Bool.and_eq_true,jZ11,jZ53]
  exact ⟨jZ1155,jZ1197⟩

def jZ1148 : Tree := .split 4 2607 jZ1150 jZ1152

theorem jZ1149 : check table5 jZ4 jZ1148 = true := by
  rw [jZ1148,check,Bool.and_eq_true,jZ7,jZ9]
  exact ⟨jZ1151,jZ1153⟩

def jZ1144 : Tree := .split 8 2607 jZ1146 jZ1148

theorem jZ1145 : check table5 jZ0 jZ1144 = true := by
  rw [jZ1144,check,Bool.and_eq_true,jZ3,jZ5]
  exact ⟨jZ1147,jZ1149⟩

def jZ1142 : Box := packedBox #[2607,2607,2607,2607,2607,2607,2607,2607,2607] #[4216,4216,4216,4216,4216,4216,4216,4216,4216]
theorem jZ1143 : goRight aB 0 2607 = jZ1142 :=
  box_congr _ _ (by decide) (by decide)

def jZ2286 : Tree := .assign 0 7 [114672,114672,114672,114672,114672,114672,114672,114672,114672] [0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem jZ2287 : check table5 jZ1142 jZ2286 = true := by decide

def uB : Tree := .split 0 2607 jZ1144 jZ2286

theorem uB_ok : check table5 aB uB = true := by
  rw [uB,check,Bool.and_eq_true,jZ1,jZ1143]
  exact ⟨jZ1145,jZ2287⟩

def case5 : Tree := uB
theorem case5_verified : check table5 initialBox5 case5 = true := uB_ok

theorem no_sorted_case5 (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1≤r i) (hm : Monotone r) (hb : initialBox5.Holds r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) : False :=
  certificate_sound table5 case5 table5_verified r θ hr hm hθ hD initialBox5 hb case5_verified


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
end A023393M5

theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H1_R1.H2 := by
  intro r θ hr hθ hD nOuter hc
  exact A023393M5.no_case_exactly_five_unconditional r θ hr hθ hD hc
