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

end
end A023393AngleTick6


set_option autoImplicit false


namespace A023393Assignment
noncomputable section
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


end
end A023393Assignment

namespace A023393M5
noncomputable section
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

end
end A023393M5

namespace A023393Cycles
variable {ι : Type}
def Admits (W : ι → ι → ℤ) (t : ι → ℝ) : Prop :=
  ∀ i j, (W i j : ℝ) ≤ t j - t i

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


theorem reject_if_walk_pos (W : ι → ι → ℤ) (a : ι) (ws : List ι)
    (hc : endpoint a ws = a) (hp : 0 < walkCost W a ws) :
    ¬ ∃ t, Admits W t := by
  rintro ⟨t,h⟩
  have h0 := walk_sound a ws h
  rw [hc,sub_self] at h0
  have hg : (0:ℝ) < (walkCost W a ws : ℝ) := by exact_mod_cast hp
  exact not_le_of_gt hg h0


end A023393Cycles

namespace A023393Orders
open A023393Cycles
variable {ι : Type}
def orderedW (W : ι → ι → ℤ) (C : ℤ) (l : List ι) (i j : Fin l.length) : ℤ :=
  if i.val = j.val then 0 else W (l.get i) (l.get j) - if j.val < i.val then C else 0

def Good (W : ι → ι → ℤ) (C : ℤ) (l : List ι) : Prop :=
  ∃ t, Admits (orderedW W C l) t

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

end A023393Orders

namespace A023393Fast
open A023393Cycles A023393Orders
theorem good_rotate {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p s : List ι) :
    Good W C (p++s) → Good W C (s++p) := by
  rintro ⟨t,ht⟩
  let e (i : Fin (s++p).length) : Fin (p++s).length :=
    if hi : i.val<s.length then ⟨p.length+i.val, by simp only [List.length_append]; omega⟩
    else ⟨i.val-s.length, by have hi' := i.isLt; simp only [List.length_append] at *; omega⟩
  let w (i : Fin (s++p).length) : ℤ := if i.val<s.length then 0 else C
  have get_eq (i : Fin (s++p).length) : (p++s).get (e i) = (s++p).get i := by
    by_cases hi : i.val<s.length
    · simp only [e,dif_pos hi,List.get_eq_getElem]
      rw [List.getElem_append_right (by omega),List.getElem_append_left hi]
      simp
    · simp only [e,dif_neg hi,List.get_eq_getElem]
      have hy := i.isLt
      simp only [List.length_append] at hy
      rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
  have val_left (i : Fin (s++p).length) (hi : i.val<s.length) :
      (e i).val = p.length+i.val := by simp [e,hi]
  have val_right (i : Fin (s++p).length) (hi : ¬ i.val<s.length) :
      (e i).val = i.val-s.length := by simp [e,hi]
  have balance (i j : Fin (s++p).length) :
      orderedW W C (s++p) i j = orderedW W C (p++s) (e i) (e j) + w j - w i := by
    unfold orderedW
    rw [get_eq,get_eq]
    by_cases hi : i.val<s.length <;> by_cases hj : j.val<s.length
    · rw [val_left i hi,val_left j hj]
      have he : p.length+i.val = p.length+j.val ↔ i.val=j.val := by omega
      have hl : p.length+j.val < p.length+i.val ↔ j.val < i.val := by omega
      simp [hl,w,hi,hj]
    · rw [val_left i hi,val_right j hj]
      have hy := j.isLt
      simp only [List.length_append] at hy
      have e1 : i.val≠j.val := by omega
      have e2 : p.length+i.val≠j.val-s.length := by omega
      have l1 : ¬ j.val < i.val := by omega
      have l2 : j.val-s.length<p.length+i.val := by omega
      simp only [e1,e2,l1,l2,if_false,if_true,w,hi,hj,sub_zero]
      omega
    · rw [val_right i hi,val_left j hj]
      have hy := i.isLt
      simp only [List.length_append] at hy
      have e1 : i.val≠j.val := by omega
      have e2 : i.val-s.length≠p.length+j.val := by omega
      have l1 : j.val < i.val := by omega
      have l2 : ¬ p.length+j.val < i.val-s.length := by omega
      simp only [e1,e2,l1,l2,if_false,if_true,w,hi,hj,sub_zero,add_zero]
    · rw [val_right i hi,val_right j hj]
      have he : i.val-s.length = j.val-s.length ↔ i.val=j.val := by omega
      have hl : j.val-s.length < i.val-s.length ↔ j.val < i.val := by omega
      simp [he,hl,w,hi,hj]
  refine ⟨fun i => t (e i)+(w i:ℝ),?_⟩
  intro i j
  rw [balance,Int.cast_sub,Int.cast_add]
  have h := ht (e i) (e j)
  linarith only [h]

end A023393Fast

namespace A023393Trace
open A023393Cycles A023393Orders A023393Fast

def decode (s : String) : List ℕ := s.toList.map fun c => c.toNat-65

theorem endpoint_self_at_end {ι : Type} (a v : ι) (l : List ι) :
    endpoint a (l++[v])=v := by
  induction l generalizing a with
  | nil => rfl
  | cons z zs ih =>
    exact ih z

def cutOK {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p : List ι) : List ℕ → Bool
  | [] => false
  | a::qs =>
    if h : 0<p.length then
      let f (k : ℕ) : Fin p.length := ⟨k%p.length,Nat.mod_lt _ h⟩
      decide (0 < walkCost (orderedW W C p) (f a) (qs.map f++[f a]))
    else false

theorem cutOK_sound {ι : Type} {W : ι → ι → ℤ} {C : ℤ} {p : List ι}
    {path : List ℕ} (hc : cutOK W C p path = true) : ¬ Good W C p := by
  cases path with
  | nil => simp [cutOK] at hc
  | cons a qs =>
    by_cases h : 0<p.length
    · simp only [cutOK,dif_pos h,decide_eq_true_eq] at hc
      let f (k : ℕ) : Fin p.length := ⟨k%p.length,Nat.mod_lt _ h⟩
      exact reject_if_walk_pos (orderedW W C p) (f a) (qs.map f++[f a])
        (endpoint_self_at_end _ _ _) hc
    · simp [cutOK,h] at hc

def cutTail {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p : List ι) : List ℕ → Option (List ℕ)
  | [] => none
  | n::bs =>
    if cutOK W C p (bs.take n) then some (bs.drop n) else none

theorem cutTail_sound {ι : Type} {W : ι → ι → ℤ} {C : ℤ} {p : List ι}
    {bs rest : List ℕ} (hc : cutTail W C p bs = some rest) : ¬ Good W C p := by
  cases bs with
  | nil => simp [cutTail] at hc
  | cons n bs =>
    cases hk : cutOK W C p (bs.take n) with
    | false => simp [cutTail,hk] at hc
    | true => exact cutOK_sound hk

def replay {ι : Type} [BEq ι] (W : ι → ι → ℤ) (C : ℤ) (a : ι) :
    List ι → List ι → List ℕ → Option (List ℕ)
  | [], p, bs => cutTail W C (a::p) bs
  | _::_, _, [] => none
  | x::xs, p, n::bs =>
    if n=0 then
      ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups.foldlM
        (fun tail q => replay W C a xs q tail) bs
    else cutTail W C (a::p) (n::bs)

theorem has_foldlM_some {α σ : Type} (f : σ → α → Option σ) (l : List α)
    (s out : σ) (x : α) (hm : x ∈ l) (hc : l.foldlM f s = some out) :
    ∃ a b, f a x = some b := by
  induction l generalizing s with
  | nil => simp at hm
  | cons y l ih =>
    rw [List.foldlM_cons] at hc
    cases h : f s y with
    | none => simp [h] at hc
    | some t =>
      rcases List.mem_cons.mp hm with he | hm
      · exact ⟨s,t,he.symm ▸ h⟩
      · apply ih t hm
        rw [h] at hc
        exact hc

theorem replay_sound {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι)
    (todo p l : List ι) (hp : p.Sublist l) (hP : (p++todo).Perm l)
    (bs out : List ℕ) (hc : replay W C a todo p bs = some out) :
    ¬ Good W C (a::l) := by
  induction todo generalizing p l bs out with
  | nil =>
    intro hg
    exact (cutTail_sound hc) (good_sublist W C (hp.cons_cons a) hg)
  | cons x todo ih =>
    cases bs with
    | nil => simp [replay] at hc
    | cons n bs =>
      by_cases h : n=0
      · simp only [replay,if_pos h] at hc
        have hcnt : p.count x < l.count x := by
          rw [← hP.count_eq x,List.count_append,List.count_cons_self]
          omega
        obtain ⟨idx,hi,hs⟩ := exists_insert_sublist hp x hcnt
        let q := p.insertIdx idx x
        have he : (q++todo).Perm l := by
          have hq := (List.perm_insertIdx x p hi).append_right todo
          exact hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans hP)
        have hq : q ∈ ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups :=
          List.mem_eraseDups.mpr (List.mem_map.mpr ⟨idx,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
        obtain ⟨in0,out0,hcert⟩ := has_foldlM_some _ _ _ _ _ hq hc
        exact ih q l hs he in0 out0 hcert
      · simp only [replay,if_neg h] at hc
        intro hg
        exact (cutTail_sound hc) (good_sublist W C (hp.cons_cons a) hg)

end A023393Trace

namespace A023393Trace
open A023393Orders
def Part {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo p : List ι) : Prop :=
  ∀ l, p.Sublist l → (p++todo).Perm l → ¬ Good W C (a::l)

def children {ι : Type} [BEq ι] (p : List ι) (x : ι) : List (List ι) :=
  ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups

theorem part_from_replay {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo p : List ι) (bs : List ℕ)
    (hc : replay W C a todo p bs = some []) : Part W C a todo p := by
  intro l hs he
  exact replay_sound W C a todo p l hs he bs [] hc

theorem part_branch {ι : Type} [BEq ι] [LawfulBEq ι]
    {W : ι → ι → ℤ} {C : ℤ} {a : ι} {x : ι} {todo p : List ι} (qs : List (List ι))
    (hout : children p x = qs)
    (hh : ∀ q ∈ qs, Part W C a todo q) : Part W C a (x::todo) p := by
  intro l hp hP
  have hcnt : p.count x < l.count x := by
    rw [← hP.count_eq x,List.count_append,List.count_cons_self]
    omega
  obtain ⟨idx,hi,hs⟩ := exists_insert_sublist hp x hcnt
  let q := p.insertIdx idx x
  have he : (q++todo).Perm l := by
    have hq := (List.perm_insertIdx x p hi).append_right todo
    exact hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans hP)
  have hq : q ∈ children p x :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨idx,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
  rw [hout] at hq
  exact hh q hq l hs he

theorem anchored_part_excludes {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo l : List ι)
    (ht : (a::todo).Perm l) (hc : Part W C a todo []) : ¬ Good W C l := by
  intro hg
  have ha : a ∈ l := ht.mem_iff.mp (by simp)
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ha
  have hh : Good W C (a::(q++p)) := A023393Fast.good_rotate W C p (a::q) hg
  have hg' : (a::todo).Perm (a::(q++p)) := ht.trans List.perm_append_comm
  exact hc (q++p) (List.nil_sublist _) hg'.cons_inv hh

end A023393Trace



namespace A023393Trace

theorem split_last_occurrence {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) :
    ∃ p q : List α, l = p ++ x::q ∧ x ∉ q := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases h' : x ∈ l
    · obtain ⟨p,q,hp,hq⟩ := ih h'
      exact ⟨a::p,q,by simp only [List.cons_append,hp],hq⟩
    · have he := (List.mem_cons.mp h).resolve_right h'
      subst a
      exact ⟨[],l,rfl,h'⟩

/-- The uniquely tagged H (one may tag it independently of its weight row)
can be placed directly in the first gap of the unlabelled outer O seed,
after a cyclic rotation. The omitted interior points are still free. -/
theorem anchored_outer_seed {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (W : α → α → ℤ) (C : ℤ) (o h : α) (m : ℕ) (rest l : List α)
    (hne : o ≠ h) (ht : (o :: (h :: List.replicate m o) ++ rest).Perm l)
    (hs : Part W C o rest (h :: List.replicate m o)) : ¬ A023393Orders.Good W C l := by
  intro hg
  have hMem : h ∈ l := ht.mem_iff.mp (by simp)
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hMem
  have h0 : A023393Orders.Good W C (h :: (v++u)) :=
    A023393Fast.good_rotate W C u (h::v) hg
  have p0 : (o :: (h :: List.replicate m o) ++ rest).Perm (h :: (v++u)) :=
    ht.trans List.perm_append_comm
  have ho : o ∈ v++u := (List.mem_cons.mp (p0.mem_iff.mp (by simp))).resolve_left hne
  obtain ⟨p,q,hpq,hq⟩ := split_last_occurrence ho
  rw [hpq] at h0 p0
  have hn : m+1 ≤ (o :: (h :: List.replicate m o) ++ rest).count o := by
    simp only [List.cons_append,List.count_cons_self,List.count_cons_of_ne hne.symm,List.count_append,
      List.count_replicate_self]
    omega
  have hcnt := p0.count_eq o
  have hRight : (h :: (p ++ (o::q))).count o = p.count o + 1 := by
    simp only [List.count_cons_of_ne hne.symm,List.count_append,List.count_cons_self,
      List.count_eq_zero_of_not_mem hq,Nat.zero_add]
  rw [hRight] at hcnt
  have hp : m ≤ p.count o := by omega
  change A023393Orders.Good W C ((h::p)++(o::q)) at h0
  change (o :: (h :: List.replicate m o) ++ rest).Perm ((h::p)++(o::q)) at p0
  have h1 : A023393Orders.Good W C (o :: (q++(h::p))) :=
    A023393Fast.good_rotate W C (h::p) (o::q) h0
  have p1 : (o :: (h :: List.replicate m o) ++ rest).Perm (o::(q++(h::p))) :=
    p0.trans List.perm_append_comm
  have p2 : (List.replicate m o).Sublist p := List.replicate_sublist_iff.mpr hp
  have sub : (h :: List.replicate m o).Sublist (q++(h::p)) :=
    (p2.cons_cons h).trans (List.sublist_append_right _ _)
  exact hs (q++(h::p)) sub p1.cons_inv h1

theorem part_todo_transport {α : Type}
    {W : α → α → ℤ} {C : ℤ} {a : α} {p todo todo' : List α}
    (hp : todo.Perm todo') (h : Part W C a todo' p) : Part W C a todo p := by
  intro l hl hc
  exact h l hl ((hp.append_left p).symm.trans hc)

end A023393Trace


namespace A023393GapCert
open A023393Trace A023393Orders

inductive Node
  | cut (path : List Nat)
  | split (x : Nat) (cuts : List (List Nat)) (kids : List (Nat × Node))

def liftInsert (idx old : Nat) : Nat := if old < idx then old else old+1

def expandPath (idx : Nat) (path : List Nat) : List Nat :=
  idx :: path.map (liftInsert idx)

def localCut (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat) (p : List Nat)
    (x i : Nat) (path : List Nat) : Bool :=
  cutOK W C (a::p.insertIdx i x) (expandPath (i+1) path)

def check (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat) :
    Nat → List Nat → List Nat → Node → Bool
  | 0,_,_,_ => false
  | _+1,p,_,.cut path => cutOK W C (a::p) path
  | f+1,p,todo,.split x cuts kids =>
    todo.contains x &&
      (List.range (p.length+1)).all (fun i =>
        cuts.any (localCut W C a p x i) ||
          match (kids.find? fun kv => kv.1 == i) with
          | none => false
          | some kv => check W C a f (p.insertIdx i x) (todo.erase x) kv.2)

theorem part_all_inserts {W : ℕ → ℕ → ℤ} {C : ℤ} {a x : Nat} {p todo : List Nat}
    (h : ∀ i, i ≤ p.length → Part W C a todo (p.insertIdx i x)) :
    Part W C a (x::todo) p := by
  intro l hs he
  have hcnt : p.count x < l.count x := by
    rw [← he.count_eq x,List.count_append,List.count_cons_self]
    omega
  obtain ⟨i,hi,hsub⟩ := A023393Orders.exists_insert_sublist hs x hcnt
  have hq := (List.perm_insertIdx x p hi).append_right todo
  have hperm : ((p.insertIdx i x)++todo).Perm l :=
    hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans he)
  exact h i hi l hsub hperm

theorem check_sound (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat)
    (fuel : Nat) (p todo : List Nat) (N : Node)
    (h : check W C a fuel p todo N = true) : Part W C a todo p := by
  induction fuel generalizing p todo N with
  | zero => simp [check] at h
  | succ f ih =>
    cases N with
    | cut path =>
      intro l hp _ hg
      have qc : cutOK W C (a::p) path = true := by simpa only [check] using h
      exact (cutOK_sound qc) (A023393Orders.good_sublist W C (hp.cons_cons a) hg)
    | split x cuts kids =>
      simp only [check,Bool.and_eq_true] at h
      have hx : x ∈ todo := List.contains_iff_mem.mp h.1
      have hperm : todo.Perm (x::todo.erase x) := List.perm_cons_erase hx
      apply A023393Trace.part_todo_transport hperm
      apply part_all_inserts
      intro i hi
      have hv := List.all_eq_true.mp h.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
      rcases Bool.or_eq_true_iff.mp hv with ht | hu
      · obtain ⟨path,_,hpath⟩ := List.any_eq_true.mp ht
        have hcut : ¬ A023393Orders.Good W C (a::p.insertIdx i x) := cutOK_sound hpath
        intro l hP _ hGood
        exact hcut (A023393Orders.good_sublist W C (hP.cons_cons a) hGood)
      · split at hu
        · simp at hu
        · exact ih _ _ _ hu

end A023393GapCert


namespace A023393GapCert

def layerCheck (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat)
    (p todo : List Nat) (x : Nat) (cuts : List (List Nat)) (live : List Nat) : Bool :=
  todo.contains x &&
    (List.range (p.length+1)).all (fun i =>
      live.contains i || cuts.any (localCut W C a p x i))

theorem layer_sound (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat) (p todo : List Nat)
    (x : Nat) (cuts : List (List Nat)) (live : List Nat)
    (h : layerCheck W C a p todo x cuts live = true)
    (hp : ∀ i ∈ live, A023393Trace.Part W C a (todo.erase x) (p.insertIdx i x)) :
    A023393Trace.Part W C a todo p := by
  simp only [layerCheck,Bool.and_eq_true] at h
  have hx : x ∈ todo := List.contains_iff_mem.mp h.1
  apply A023393Trace.part_todo_transport (List.perm_cons_erase hx)
  apply part_all_inserts
  intro i hi
  have hv := List.all_eq_true.mp h.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  rcases Bool.or_eq_true_iff.mp hv with ht | ht
  · exact hp i (List.contains_iff_mem.mp ht)
  · obtain ⟨path,_,hpath⟩ := List.any_eq_true.mp ht
    have hn : ¬ A023393Orders.Good W C (a::p.insertIdx i x) :=
      A023393Trace.cutOK_sound hpath
    intro l hl _ hg
    exact hn (A023393Orders.good_sublist W C (hl.cons_cons a) hg)

end A023393GapCert



namespace A023393GenericWide
noncomputable section
open A023393M5 A023393AngleTick6 A023393Orders

structure Box8 where
  lo : Fin 8 → Nat
  hi : Fin 8 → Nat
  wN : Fin 8 → Fin 8 → Nat

structure Valid (B : Box8) : Prop where
  nSym : ∀ i j : Fin 8, B.wN j i = B.wN i j
  lo_ge : ∀ i : Fin 8, 1000 ≤ B.lo i
  bound7 : B.lo 7 = 5013 ∧ B.hi 7 = 5013 ∧ B.wN 7 7 = 127850
  rows_ok : ∀ i j : Fin 8, i < j →
    let k := B.wN i j
    k=0 ∨ ((TickRow.mk (B.lo i) (B.hi j) k).OK ∧
      (TickRow.mk (min (B.hi i) (B.hi j)) (B.hi j) k).OK)

def grp (i : Fin 14) : Fin 8 :=
  if h : i.val < 7 then ⟨i.val,by omega⟩ else 7
def code (g : Fin 8) : Nat := if g.val < 7 then g.val+1 else 0
def label (i : Fin 14) : Nat := code (grp i)


def uncode (x : Nat) : Fin 8 :=
  if x = 0 then 7 else ⟨(x-1)%7,by have h : (x-1)%7 < 7 := Nat.mod_lt _ (by decide); omega⟩

theorem uncode_code : ∀ i : Fin 8, uncode (code i) = i := by decide

def DW (B : Box8) (x y : Nat) : ℤ := B.wN (uncode x) (uncode y)

theorem dw_labels (B : Box8) (i j : Fin 14) :
    DW B (label i) (label j) = (B.wN (grp i) (grp j) : ℤ) := by
  simp only [DW,label,uncode_code]

theorem grpMono : Monotone grp := by
  intro i j h
  have hv : i.val ≤ j.val := h
  by_cases hJ : j.val < 7
  · have hI : i.val < 7 := hv.trans_lt hJ
    simpa only [grp,dif_pos hI,dif_pos hJ,Fin.le_iff_val_le_val] using hv
  · simp only [grp,dif_neg hJ]
    exact Fin.le_last _

theorem eqGrp {i j : Fin 14} (h : i < j) (hs : grp i = grp j) : grp i = (7 : Fin 8) := by
  have hv : i.val < j.val := h
  by_contra! h0
  have hI : i.val < 7 := by
    by_contra! hN
    exact h0 (dif_neg (not_lt.mpr hN))
  have he := congrArg Fin.val hs
  by_cases hJ : j.val < 7
  · simp only [grp,dif_pos hI,dif_pos hJ] at he
    omega
  · simp only [grp,dif_pos hI,dif_neg hJ] at he
    change i.val = 7 at he
    omega

theorem symD (a b c : ℝ) : D a b c = D b a c := by unfold D; ring

theorem rad_pos {B : Box8} (hV : Valid B) {r : Fin 14 → ℝ} (hB : ∀ i, rad (B.lo (grp i)) ≤ r i ∧ r i ≤ rad (B.hi (grp i)))
    (i : Fin 14) : 0 < r i := by
  have ht : (1000 : ℝ) ≤ (B.lo (grp i) : ℝ) := by exact_mod_cast hV.lo_ge (grp i)
  have hh := (hB i).1
  unfold rad at hh
  linarith only [ht,hh]

theorem pair_ord {B : Box8} (hV : Valid B) {r : Fin 14 → ℝ} (hm : Monotone r)
    (hB : ∀ i, rad (B.lo (grp i)) ≤ r i ∧ r i ≤ rad (B.hi (grp i))) (i j : Fin 14) (hij : i < j)
    (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ Real.pi)
    (hD : 4 ≤ D (r i) (r j) (Real.cos δ) ∧ 4 ≤ D (r i) (r j) (-Real.cos δ)) :
    (B.wN (grp i) (grp j) : ℝ)*Real.pi/1000000 ≤ δ ∧
      δ ≤ Real.pi - (B.wN (grp i) (grp j) : ℝ)*Real.pi/1000000 := by
  rcases lt_or_eq_of_le (grpMono hij.le) with ht | ht
  · have hh := hV.rows_ok (grp i) (grp j) ht
    change B.wN (grp i) (grp j) = 0 ∨ _ at hh
    rcases hh with h0 | ⟨hA,hZ⟩
    · simpa only [h0,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hδ
    · have hj := (hB j).2
      have hu : r i ≤ rad (min (B.hi (grp i)) (B.hi (grp j))) := by
        rcases le_total (B.hi (grp i)) (B.hi (grp j)) with q | q
        · rw [min_eq_left q]
          exact (hB i).2
        · rw [min_eq_right q]
          exact (hm hij.le).trans hj
      exact ordered_box_gaps (rad_pos hV hB i) (hm hij.le) hj ⟨(hB i).1,hu⟩ hδ
        hA.2.1 (row_to_chord hA) (row_to_chord hZ) hD
  · have hi0 := eqGrp hij ht
    have hj0 : grp j = (7 : Fin 8) := ht.symm.trans hi0
    have hbi := hB i
    have hbj := hB j
    rw [hi0,hV.bound7.1,hV.bound7.2.1] at hbi
    rw [hj0,hV.bound7.1,hV.bound7.2.1] at hbj
    have ri : r i = rad 5013 := le_antisymm hbi.2 hbi.1
    have rj : r j = rad 5013 := le_antisymm hbj.2 hbj.1
    have hD0 := hD
    rw [ri,rj] at hD0
    rw [hi0,hj0,hV.bound7.2.2]
    have hRow : (TickRow.mk 5013 5013 127850).OK := by decide
    exact ordered_box_gaps (by norm_num [rad]) le_rfl le_rfl ⟨le_rfl,le_rfl⟩ hδ
      hRow.2.1 (row_to_chord hRow) (row_to_chord hRow) hD0

theorem pair_both {B : Box8} (hV : Valid B) {r : Fin 14 → ℝ} (hm : Monotone r)
    (hB : ∀ i, rad (B.lo (grp i)) ≤ r i ∧ r i ≤ rad (B.hi (grp i))) (i j : Fin 14) (hij : i ≠ j)
    (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ Real.pi)
    (hD : 4 ≤ D (r i) (r j) (Real.cos δ) ∧ 4 ≤ D (r i) (r j) (-Real.cos δ)) :
    (B.wN (grp i) (grp j) : ℝ)*Real.pi/1000000 ≤ δ ∧
      δ ≤ Real.pi - (B.wN (grp i) (grp j) : ℝ)*Real.pi/1000000 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact pair_ord hV hm hB i j h δ hδ hD
  · have hs : 4 ≤ D (r j) (r i) (Real.cos δ) ∧ 4 ≤ D (r j) (r i) (-Real.cos δ) := by
      simpa only [symD (r j) (r i)] using hD
    rw [← hV.nSym (grp i) (grp j)]
    exact pair_ord hV hm hB j i h δ hδ hs


def baseWord : List Nat := 0 :: (7 :: List.replicate 6 0) ++ [1,2,3,4,5,6]

theorem basePerm : baseWord.Perm (List.ofFn label) := by decide


theorem no_angle (B : Box8)
    (noGood : ∀ l, baseWord.Perm l → ¬ Good (DW B) 1000000 l) (t : Fin 14 → ℝ)
    (ht : ∀ i j, i≠j → t i≤t j →
      ((DW B) (label i) (label j) : ℝ)≤t j-t i ∧
      ((DW B) (label j) (label i) : ℝ)≤(1000000:ℝ)-(t j-t i)) : False := by
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration t 14 (Fintype.card_fin _)
  let l := List.ofFn (label ∘ e)
  have hl : l.length = 14 := List.length_ofFn
  let f (i : Fin l.length) := e (Fin.cast hl i)
  let θ (i : Fin l.length) := t (f i)
  have hlabel (i : Fin l.length) : l.get i = label (f i) := by
    change (List.ofFn (label ∘ e))[i.val]'_ = label (e ⟨i.val,by simpa only [hl] using i.isLt⟩)
    simp only [List.getElem_ofFn,Function.comp_apply]
  have hm : Monotone θ := fun _ _ h => he h
  have hG : Good (DW B) 1000000 l := ordered_index_gaps_admit l θ (by
    intro i j hij
    have hf : Function.Injective f := e.injective.comp (Fin.cast_injective hl)
    have hne : f i ≠ f j := fun h => (ne_of_lt hij) (hf h)
    rw [hlabel,hlabel]
    exact ht _ _ hne (hm hij.le))
  have hp : l.Perm (List.ofFn label) := Equiv.Perm.ofFn_comp_perm e label
  exact noGood l (basePerm.trans hp.symm) hG


theorem no_angular_box (B : Box8) (hV : Valid B)
    (N : A023393GapCert.Node)
    (hN : A023393GapCert.check (DW B) 1000000 0 7 (7::List.replicate 6 0) [1,2,3,4,5,6] N = true)
    (r θ : Fin 14 → ℝ) (hm : Monotone r)
    (hB : ∀ i, rad (B.lo (grp i)) ≤ r i ∧ r i ≤ rad (B.hi (grp i)))
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi)
    (hD : ∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) : False := by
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
  have pp := A023393GapCert.check_sound (DW B) 1000000 0 7 (7::List.replicate 6 0) [1,2,3,4,5,6] N hN
  have nh (l : List Nat) (hp : baseWord.Perm l) : ¬ Good (DW B) 1000000 l :=
    A023393Trace.anchored_outer_seed (DW B) 1000000 0 7 6 [1,2,3,4,5,6] l (by decide) hp pp
  apply no_angle B nh t
  intro i j hij hijt
  have hijθ : θ i ≤ θ j := by
    by_contra h
    exact (not_lt_of_ge hijt) (mul_lt_mul_of_pos_right (lt_of_not_ge h) hK)
  have hδ : 0 ≤ θ j-θ i ∧ θ j-θ i ≤ Real.pi :=
    ⟨sub_nonneg.mpr hijθ,by linarith only [(hθ i).1,(hθ j).2]⟩
  have ht := pair_both hV hm hB i j hij (θ j-θ i) hδ (hD i j hij)
  have hU : (B.wN (grp i) (grp j) : ℝ)*Real.pi/1000000 ≤ Real.pi-(θ j-θ i) := by
    linarith only [ht.2]
  have hA := mul_le_mul_of_nonneg_right ht.1 hK.le
  have hB1 := mul_le_mul_of_nonneg_right hU hK.le
  rw [cancel,sub_mul] at hA
  rw [cancel,sub_mul,sub_mul,scalePi] at hB1
  simpa only [dw_labels,Int.cast_natCast,hV.nSym (grp i) (grp j)] using And.intro hA hB1


#print axioms A023393GenericWide.no_angular_box
end
end A023393GenericWide


namespace A023393Radial
noncomputable section
open A023393M5 A023393AngleTick6 A023393GenericWide

structure Bounds where
  lo : Fin 8 → Nat
  hi : Fin 8 → Nat

def radLo (B : Bounds) (i : Fin 8) (q : Nat) : Bounds :=
  ⟨fun j => if j=i then max (B.lo j) q else B.lo j, B.hi⟩

def radHi (B : Bounds) (i : Fin 8) (q : Nat) : Bounds :=
  ⟨B.lo, fun j => if j=i then min (B.hi j) q else B.hi j⟩

def Inside (B : Bounds) (r : Fin 8 → ℝ) : Prop :=
  ∀ i, rad (B.lo i) ≤ r i ∧ r i ≤ rad (B.hi i)

def repr (i : Fin 8) : Fin 14 := ⟨i.val,i.isLt.trans (by decide : 8 < 14)⟩

theorem grp_repr : ∀ i : Fin 8, grp (repr i) = i := by decide

theorem repr_inj : Function.Injective repr := by
  intro i j e
  exact Fin.ext (congrArg (fun x : Fin 14 => x.val) e)

structure Physical (r : Fin 8 → ℝ) (θ : Fin 14 → ℝ) : Prop where
  sorted : Monotone r
  theta : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi
  chord : ∀ i j, i ≠ j →
      4 ≤ D (r (grp i)) (r (grp j)) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r (grp i)) (r (grp j)) (-Real.cos (θ j-θ i))

def Excludes (B : Bounds) : Prop :=
  ∀ r θ, Physical r θ → Inside B r → False

theorem rad_mono : Monotone rad := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem rad_max (a b : Nat) : rad (max a b) = max (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (rad_mono h)]
  · rw [max_eq_left h,max_eq_left (rad_mono h)]

theorem rad_min (a b : Nat) : rad (min a b) = min (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (rad_mono h)]
  · rw [min_eq_right h,min_eq_right (rad_mono h)]

theorem insideLo {B : Bounds} {r : Fin 8 → ℝ} (hB : Inside B r)
    (i : Fin 8) (q : Nat) (hq : rad q ≤ r i) : Inside (radLo B i q) r := by
  intro j
  by_cases h : j=i
  · subst j
    change rad (if i=i then max (B.lo i) q else B.lo i) ≤ r i ∧ r i ≤ rad (B.hi i)
    rw [if_pos rfl,rad_max,max_le_iff]
    exact ⟨⟨(hB i).1,hq⟩,(hB i).2⟩
  · simpa only [radLo,if_neg h] using hB j

theorem insideHi {B : Bounds} {r : Fin 8 → ℝ} (hB : Inside B r)
    (i : Fin 8) (q : Nat) (hq : r i ≤ rad q) : Inside (radHi B i q) r := by
  intro j
  by_cases h : j=i
  · subst j
    change rad (B.lo i) ≤ r i ∧ r i ≤ rad (if i=i then min (B.hi i) q else B.hi i)
    rw [if_pos rfl,rad_min,le_min_iff]
    exact ⟨(hB i).1,(hB i).2,hq⟩
  · simpa only [radHi,if_neg h] using hB j

theorem circle_pair {r : Fin 8 → ℝ} {θ : Fin 14 → ℝ} (P : Physical r θ)
    {i j : Fin 8} (hne : i≠j) : 4 ≤ (r i)^2+(r j)^2 := by
  have hh := P.chord (repr i) (repr j) (fun h => hne (repr_inj h))
  simp only [grp_repr,D] at hh
  linarith only [hh.1,hh.2]

theorem range_nonneg {B : Bounds} {r : Fin 8 → ℝ} (hB : Inside B r) (i : Fin 8) : 0 ≤ r i := by
  have rp : 0 ≤ rad (B.lo i) := by unfold rad; positivity
  exact rp.trans (hB i).1

theorem sqle (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (ha.trans hab))]

theorem pythUpper {B : Bounds} {r : Fin 8 → ℝ} {θ : Fin 14 → ℝ} (P : Physical r θ)
    (hB : Inside B r) {i j : Fin 8} (hne : i≠j)
    (hc : B.hi i * B.hi i + B.hi j * B.hi j < 4000000) : False := by
  have h : (B.hi i : ℝ) * (B.hi i : ℝ) + (B.hi j : ℝ) * (B.hi j : ℝ) < 4000000 := by
    exact_mod_cast hc
  have hu := sqle (r i) (rad (B.hi i)) (range_nonneg hB i) (hB i).2
  have hv := sqle (r j) (rad (B.hi j)) (range_nonneg hB j) (hB j).2
  have hp := circle_pair P hne
  unfold rad at hu hv
  nlinarith only [h,hu,hv,hp]

theorem pythLower {B : Bounds} {r : Fin 8 → ℝ} {θ : Fin 14 → ℝ} (P : Physical r θ)
    (hB : Inside B r) {i j : Fin 8} (hne : i≠j) (q : Nat)
    (hc : q*q+B.hi j*B.hi j ≤ 4000000) : rad q ≤ r i := by
  by_contra! hq
  have h : (q : ℝ)*(q : ℝ)+(B.hi j : ℝ)*(B.hi j : ℝ) ≤ 4000000 := by
    exact_mod_cast hc
  have hu : (r i)^2 < (rad q)^2 := by
    have hpos : 0 < r i + rad q := by linarith only [range_nonneg hB i,hq]
    nlinarith only [mul_pos (sub_pos.mpr hq) hpos]
  have hv := sqle (r j) (rad (B.hi j)) (range_nonneg hB j) (hB j).2
  have hp := circle_pair P hne
  unfold rad at hu hv
  nlinarith only [h,hu,hv,hp]

def boxed (B : Bounds) (W : Fin 8 → Fin 8 → Nat) : Box8 :=
  ⟨B.lo,B.hi,W⟩

def isValid (B : Box8) : Bool := decide (
  (∀ i j : Fin 8, B.wN j i = B.wN i j) ∧
  (∀ i : Fin 8, 1000 ≤ B.lo i) ∧
  (B.lo 7 = 5013 ∧ B.hi 7 = 5013 ∧ B.wN 7 7 = 127850) ∧
  (∀ i j : Fin 8, i < j →
    let k := B.wN i j
    k=0 ∨ ((TickRow.mk (B.lo i) (B.hi j) k).OK ∧
      (TickRow.mk (min (B.hi i) (B.hi j)) (B.hi j) k).OK)))

theorem isValid_sound (B : Box8) (hb : isValid B = true) : Valid B := by
  unfold isValid at hb
  exact ⟨(of_decide_eq_true hb).1,(of_decide_eq_true hb).2.1,
    (of_decide_eq_true hb).2.2.1,(of_decide_eq_true hb).2.2.2⟩

inductive Tree
  | angular (W : Fin 8 → Fin 8 → Nat) (C : A023393GapCert.Node)
  | empty (i : Fin 8)
  | pyth (i j : Fin 8)
  | split (i : Fin 8) (q : Nat) (small big : Tree)
  | monoLo (src dst : Fin 8) (child : Tree)
  | monoHi (src dst : Fin 8) (child : Tree)
  | pythLo (dst src : Fin 8) (q : Nat) (child : Tree)

def check : Nat → Bounds → Tree → Bool
  | 0,_,_ => false
  | _+1,B,.angular W C =>
    isValid (boxed B W) &&
      A023393GapCert.check (DW (boxed B W)) 1000000 0 7 (7::List.replicate 6 0) [1,2,3,4,5,6] C
  | _+1,B,.empty i => decide (B.hi i < B.lo i)
  | _+1,B,.pyth i j => decide (i≠j ∧ B.hi i * B.hi i + B.hi j * B.hi j < 4000000)
  | f+1,B,.split i q small big => check f (radHi B i q) small && check f (radLo B i q) big
  | f+1,B,.monoLo i j t => decide (i ≤ j) && check f (radLo B j (B.lo i)) t
  | f+1,B,.monoHi i j t => decide (j ≤ i) && check f (radHi B j (B.hi i)) t
  | f+1,B,.pythLo i j q t => decide (i≠j ∧ q*q+B.hi j*B.hi j ≤ 4000000) && check f (radLo B i q) t

theorem check_sound (f : Nat) (B : Bounds) (N : Tree) (h : check f B N = true) : Excludes B := by
  induction f generalizing B N with
  | zero => simp [check] at h
  | succ f ih =>
    intro r θ P hB
    cases N with
    | angular W C =>
      simp only [check,Bool.and_eq_true] at h
      exact no_angular_box (boxed B W) (isValid_sound _ h.1) C h.2 (r ∘ grp) θ
        (P.sorted.comp grpMono) (fun i => hB (grp i)) P.theta P.chord
    | empty i =>
      have hnone : B.hi i < B.lo i := of_decide_eq_true (by simpa only [check] using h)
      have hr : rad (B.hi i) < rad (B.lo i) := by
        have hl : (B.hi i : ℝ) < (B.lo i : ℝ) := by exact_mod_cast hnone
        exact div_lt_div_of_pos_right hl (by norm_num)
      exact (not_le_of_gt hr) ((hB i).1.trans (hB i).2)
    | pyth i j =>
      have hcut : i≠j ∧ B.hi i * B.hi i + B.hi j * B.hi j < 4000000 :=
        of_decide_eq_true (by simpa only [check] using h)
      exact pythUpper P hB hcut.1 hcut.2
    | split i q small big =>
      simp only [check,Bool.and_eq_true] at h
      rcases le_total (r i) (rad q) with hs | hb
      · exact ih _ _ h.1 r θ P (insideHi hB i q hs)
      · exact ih _ _ h.2 r θ P (insideLo hB i q hb)
    | monoLo i j t =>
      simp only [check,Bool.and_eq_true] at h
      exact ih _ _ h.2 r θ P (insideLo hB j _ ((hB i).1.trans (P.sorted (of_decide_eq_true h.1))))
    | monoHi i j t =>
      simp only [check,Bool.and_eq_true] at h
      exact ih _ _ h.2 r θ P (insideHi hB j _ ((P.sorted (of_decide_eq_true h.1)).trans (hB i).2))
    | pythLo i j q t =>
      simp only [check,Bool.and_eq_true] at h
      have hp : i≠j ∧ q*q+B.hi j*B.hi j ≤ 4000000 := of_decide_eq_true h.1
      exact ih _ _ h.2 r θ P (insideLo hB i q (pythLower P hB hp.1 q hp.2))

theorem split_coverage (B : Bounds) (i : Fin 8) (q : Nat)
    (small : Excludes (radHi B i q)) (big : Excludes (radLo B i q)) : Excludes B := by
  intro r θ P hB
  rcases le_total (r i) (rad q) with h | h
  · exact small r θ P (insideHi hB i q h)
  · exact big r θ P (insideLo hB i q h)

#print axioms A023393Radial.check_sound
#print axioms A023393Radial.split_coverage
end
end A023393Radial
