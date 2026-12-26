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

theorem ordered_angle_part_no {ι : Type} [BEq ι] [LawfulBEq ι] {n : ℕ}
    (W : ι → ι → ℤ) (C : ℤ) (labels : Fin n → ι)
    (x : ι) (todo : List ι) (htodo : ((x::todo).Perm (List.ofFn labels)))
    (hc : Part W C x todo [])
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
  exact anchored_part_excludes W C x todo l (htodo.trans hperm.symm) hc ht
end A023393Trace


namespace A023393Symbolic7
open A023393Cycles A023393Orders A023393Trace

structure Sig where
  oo : ℤ
  om : ℤ
  oh : ℤ
  mm : ℤ
  mh : ℤ
  hh : ℤ
  desc : ℤ
  deriving DecidableEq

structure Ticks where
  oo : ℤ
  om : ℤ
  oh : ℤ
  mm : ℤ
  mh : ℤ
  hh : ℤ

def zSig : Sig := ⟨0,0,0,0,0,0,0⟩

def plusSig (x y : Sig) : Sig :=
  ⟨x.oo+y.oo,x.om+y.om,x.oh+y.oh,x.mm+y.mm,x.mh+y.mh,x.hh+y.hh,x.desc+y.desc⟩

def ev (w : Ticks) (C : ℤ) (v : Sig) : ℤ :=
  v.oo*w.oo+v.om*w.om+v.oh*w.oh+v.mm*w.mm+v.mh*w.mh+v.hh*w.hh-v.desc*C

theorem ev_plus (w : Ticks) (C : ℤ) (u v : Sig) :
    ev w C (plusSig u v) = ev w C u + ev w C v := by
  simp only [ev,plusSig]
  ring

inductive EdgeKind
  | OO | OM | OH | MM | MH | HH

def edgeKind (x y : ℕ) : EdgeKind :=
  if x = 0 then
    if y = 0 then .OO else if y = 1 then .OM else .OH
  else if x = 1 then
    if y = 0 then .OM else if y = 1 then .MM else .MH
  else if y = 0 then .OH else if y = 1 then .MH else .HH

def unitSig : EdgeKind → ℤ → Sig
  | .OO,d => ⟨1,0,0,0,0,0,d⟩
  | .OM,d => ⟨0,1,0,0,0,0,d⟩
  | .OH,d => ⟨0,0,1,0,0,0,d⟩
  | .MM,d => ⟨0,0,0,1,0,0,d⟩
  | .MH,d => ⟨0,0,0,0,1,0,d⟩
  | .HH,d => ⟨0,0,0,0,0,1,d⟩

def atKind (w : Ticks) : EdgeKind → ℤ
  | .OO => w.oo | .OM => w.om | .OH => w.oh | .MM => w.mm | .MH => w.mh | .HH => w.hh

def W (w : Ticks) (i j : ℕ) : ℤ := atKind w (edgeKind i j)

theorem ev_unit (w : Ticks) (C d : ℤ) (k : EdgeKind) :
    ev w C (unitSig k d) = atKind w k - d*C := by
  cases k <;> simp [ev,unitSig,atKind]

def edgeSig (p : List ℕ) (i j : Fin p.length) : Sig :=
  if i.val = j.val then zSig else
  unitSig (edgeKind (p.get i) (p.get j)) (if j.val < i.val then 1 else 0)

theorem ev_edge (w : Ticks) (C : ℤ) (p : List ℕ) (i j : Fin p.length) :
    ev w C (edgeSig p i j) = orderedW (W w) C p i j := by
  by_cases hh : i.val=j.val
  · simp [edgeSig,orderedW,hh,ev,zSig]
  · simp only [edgeSig,orderedW,if_neg hh,ev_unit,W]
    by_cases h : j.val < i.val <;> simp [h]

def walkSig (p : List ℕ) (a : Fin p.length) : List (Fin p.length) → Sig
  | [] => zSig
  | b::q => plusSig (edgeSig p a b) (walkSig p b q)

theorem ev_walk (w : Ticks) (C : ℤ) (p : List ℕ) (a : Fin p.length) (q : List (Fin p.length)) :
    ev w C (walkSig p a q) = walkCost (orderedW (W w) C p) a q := by
  induction q generalizing a with
  | nil => simp [walkSig,ev,zSig,walkCost]
  | cons b q ih =>
    simp only [walkSig,walkCost,ev_plus,ev_edge,ih]

def mixSig : Sig := ⟨6,1,1,0,1,0,1⟩
def turnSig : Sig := ⟨4,2,2,1,0,0,1⟩

def Hyp (w : Ticks) (C : ℤ) : Prop :=
  C < 6*w.oo+w.om+w.oh+w.mh ∧ C < 4*w.oo+2*w.om+2*w.oh+w.mm

theorem hyp_pos {w : Ticks} {C : ℤ} (h : Hyp w C) (v : Sig)
    (hv : v = mixSig ∨ v = turnSig) : 0 < ev w C v := by
  rcases hv with rfl|rfl
  · have hs := h.1
    simp only [ev,mixSig,zero_mul,one_mul,add_zero] 
    linarith only [hs]
  · have hs := h.2
    simp only [ev,turnSig,zero_mul,one_mul,add_zero]
    linarith only [hs]

def cutOK (p : List ℕ) : List ℕ → Bool
  | [] => false
  | a::qs =>
    if h : 0<p.length then
      let f (k : ℕ) : Fin p.length := ⟨k%p.length,Nat.mod_lt _ h⟩
      let v := walkSig p (f a) (qs.map f++[f a])
      decide (v = mixSig ∨ v = turnSig)
    else false

theorem sym_cut {w : Ticks} {C : ℤ} (hh : Hyp w C) {p : List ℕ}
    {path : List ℕ} (hc : cutOK p path = true) : ¬ Good (W w) C p := by
  cases path with
  | nil => simp [cutOK] at hc
  | cons a qs =>
    by_cases h : 0<p.length
    · simp only [cutOK,dif_pos h,decide_eq_true_eq] at hc
      let f (k : ℕ) : Fin p.length := ⟨k%p.length,Nat.mod_lt _ h⟩
      have hx := hyp_pos hh (walkSig p (f a) (qs.map f++[f a])) hc
      rw [ev_walk] at hx
      exact reject_if_walk_pos (orderedW (W w) C p) (f a) (qs.map f++[f a])
        (endpoint_self_at_end _ _ _) hx
    · simp [cutOK,h] at hc

def cutTail (p : List ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | n::bs => if cutOK p (bs.take n) then some (bs.drop n) else none

theorem tail_sound {w : Ticks} {C : ℤ} (hh : Hyp w C) {p bs rest : List ℕ}
    (hc : cutTail p bs = some rest) : ¬ Good (W w) C p := by
  cases bs with
  | nil => simp [cutTail] at hc
  | cons n bs =>
    cases hk : cutOK p (bs.take n) with
    | false => simp [cutTail,hk] at hc
    | true => exact sym_cut hh hk

def replay (a : ℕ) : List ℕ → List ℕ → List ℕ → Option (List ℕ)
  | [],p,bs => cutTail (a::p) bs
  | _::_,_,[] => none
  | x::xs,p,n::bs =>
    if n=0 then (children p x).foldlM (fun t q => replay a xs q t) bs
    else cutTail (a::p) (n::bs)

theorem sym_replay_sound {w : Ticks} {C : ℤ} (hh : Hyp w C) (a : ℕ)
    (todo p l : List ℕ) (hp : p.Sublist l) (hP : (p++todo).Perm l)
    (bs out : List ℕ) (hc : replay a todo p bs = some out) :
    ¬ Good (W w) C (a::l) := by
  induction todo generalizing p l bs out with
  | nil =>
    intro hg
    exact (tail_sound hh hc) (good_sublist (W w) C (hp.cons_cons a) hg)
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
        have hq : q ∈ children p x :=
          List.mem_eraseDups.mpr (List.mem_map.mpr ⟨idx,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
        obtain ⟨in0,out0,hcert⟩ := has_foldlM_some _ _ _ _ _ hq hc
        exact ih q l hs he in0 out0 hcert
      · simp only [replay,if_neg h] at hc
        intro hg
        exact (tail_sound hh hc) (good_sublist (W w) C (hp.cons_cons a) hg)

theorem part_from_replay {w : Ticks} {C : ℤ} (hh : Hyp w C) (a : ℕ) (todo p bs : List ℕ)
    (hc : replay a todo p bs = some []) : Part (W w) C a todo p := by
  intro l hp hP
  exact sym_replay_sound hh a todo p l hp hP bs [] hc

#print axioms A023393Symbolic7.sym_replay_sound

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r0 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1] [1,0,0,0,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r1 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [1,0,1,0,0,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r2 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,1,0,0,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r3 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,1,0,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r4 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,1,0,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFHIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r5 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,1,0,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r6 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFHIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r7 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r8 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFHIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r9 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIKLJABCDEFHIKJABCEFHIKLJABDEFGHIKJABDEFHIKLJABDEGHIJKJABDEGHIKLJABDEGHJKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r10 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIJLJABCDEFHIJJABCEFHIJLJABDEFGHIJJABDEFHIJLJABDEGHIKLJABDEGHJKLJABDEGHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r11 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEGHIJK")
  decide +kernel

theorem r12 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,1,0,0,0,0] := by
  apply part_branch [[1,0,1,0,0,1,0,0,0,0],[0,1,1,0,0,1,0,0,0,0],[0,1,0,1,0,1,0,0,0,0],[0,1,0,0,1,1,0,0,0,0],[0,1,0,0,1,0,1,0,0,0],[0,1,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,1,0],[0,1,0,0,1,0,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r4 w C h
  · exact r5 w C h
  · exact r6 w C h
  · exact r7 w C h
  · exact r8 w C h
  · exact r9 w C h
  · exact r10 w C h
  · exact r11 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r13 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,1,0,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r14 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,1,0,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r15 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r16 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFHIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r17 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r18 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r19 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFGIJLJABCDEFGIJJABCEFGIJLJABDEFHIJLJABDEFGHIJJABDEFGIJLJABDEFHJKLJABDEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r20 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFHIJK")
  decide +kernel

theorem r21 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,0,1,0,0,0] := by
  apply part_branch [[1,0,1,0,0,0,1,0,0,0],[0,1,1,0,0,0,1,0,0,0],[0,1,0,1,0,0,1,0,0,0],[0,1,0,0,1,0,1,0,0,0],[0,1,0,0,0,1,1,0,0,0],[0,1,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r13 w C h
  · exact r14 w C h
  · exact r15 w C h
  · exact r16 w C h
  · exact r17 w C h
  · exact r18 w C h
  · exact r19 w C h
  · exact r20 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r22 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,1,0,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r23 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,1,0,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r24 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r25 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIKLJABCDEFHIKJABCEFHIKLJABDEFGHIKJABDEFHIKLJABDEGHIJKJABDEGHIKLJABDEGHJKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r26 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r27 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,1,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r28 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r29 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,1,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGIJK")
  decide +kernel

theorem r30 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,0,0,1,0,0] := by
  apply part_branch [[1,0,1,0,0,0,0,1,0,0],[0,1,1,0,0,0,0,1,0,0],[0,1,0,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,1,1,0,0],[0,1,0,0,0,0,1,0,1,0],[0,1,0,0,0,0,1,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r22 w C h
  · exact r23 w C h
  · exact r24 w C h
  · exact r25 w C h
  · exact r26 w C h
  · exact r27 w C h
  · exact r28 w C h
  · exact r29 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r31 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,1,0,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r32 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,1,0,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r33 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r34 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIJLJABCDEFHIJJABCEFHIJLJABDEFGHIJJABDEFHIJLJABDEGHIKLJABDEGHJKLJABDEGHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r35 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFGIJLJABCDEFGIJJABCEFGIJLJABDEFHIJLJABDEFGHIJJABDEFGIJLJABDEFHJKLJABDEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r36 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r37 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r38 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHJK")
  decide +kernel

theorem r39 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,0,0,0,1,0] := by
  apply part_branch [[1,0,1,0,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,1,0],[0,1,0,1,0,0,0,0,1,0],[0,1,0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,1,0],[0,1,0,0,0,0,0,1,1,0],[0,1,0,0,0,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r31 w C h
  · exact r32 w C h
  · exact r33 w C h
  · exact r34 w C h
  · exact r35 w C h
  · exact r36 w C h
  · exact r37 w C h
  · exact r38 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r40 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,0,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHIJ")
  decide +kernel

theorem r41 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1] [0,1,0,0,0,0,0,0] := by
  apply part_branch [[1,0,1,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0],[0,1,0,0,1,0,0,0,0],[0,1,0,0,0,1,0,0,0],[0,1,0,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0],[0,1,0,0,0,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1 w C h
  · exact r2 w C h
  · exact r3 w C h
  · exact r12 w C h
  · exact r21 w C h
  · exact r30 w C h
  · exact r39 w C h
  · exact r40 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r42 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [1,0,0,1,0,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r43 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,1,0,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r44 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,1,0,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r45 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r46 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,1,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r47 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r48 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,1,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r49 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,1,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r50 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r51 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r52 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCDFGIJLJABCEFGIJLJABCDEFGIJJABCDFGIJLJABCEFGHIJJABCEFGIJLJABCEFHJKLJABCEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r53 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFHIJK")
  decide +kernel

theorem r54 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,0,1,0,0,0] := by
  apply part_branch [[1,0,0,1,0,0,1,0,0,0],[0,1,0,1,0,0,1,0,0,0],[0,0,1,1,0,0,1,0,0,0],[0,0,1,0,1,0,1,0,0,0],[0,0,1,0,0,1,1,0,0,0],[0,0,1,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r46 w C h
  · exact r47 w C h
  · exact r48 w C h
  · exact r49 w C h
  · exact r50 w C h
  · exact r51 w C h
  · exact r52 w C h
  · exact r53 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r55 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCDFGHJKJABCEFGHJKJABCDEFGHJJABCDFGHJKJABCEFGIJKJABCEFGHIJJABCEFGHJKJABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r56 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,1,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r57 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r58 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,1,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r59 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r60 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCDFGIJLJABCEFGIJLJABCDEFGIJJABCDFGIJLJABCEFGHIJJABCEFGIJLJABCEFHJKLJABCEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r61 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r62 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r63 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHJK")
  decide +kernel

theorem r64 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,0,0,0,1,0] := by
  apply part_branch [[1,0,0,1,0,0,0,0,1,0],[0,1,0,1,0,0,0,0,1,0],[0,0,1,1,0,0,0,0,1,0],[0,0,1,0,1,0,0,0,1,0],[0,0,1,0,0,1,0,0,1,0],[0,0,1,0,0,0,1,0,1,0],[0,0,1,0,0,0,0,1,1,0],[0,0,1,0,0,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r56 w C h
  · exact r57 w C h
  · exact r58 w C h
  · exact r59 w C h
  · exact r60 w C h
  · exact r61 w C h
  · exact r62 w C h
  · exact r63 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r65 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,0,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIJ")
  decide +kernel

theorem r66 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1] [0,0,1,0,0,0,0,0] := by
  apply part_branch [[1,0,0,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0],[0,0,1,1,0,0,0,0,0],[0,0,1,0,1,0,0,0,0],[0,0,1,0,0,1,0,0,0],[0,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r42 w C h
  · exact r43 w C h
  · exact r44 w C h
  · exact r45 w C h
  · exact r54 w C h
  · exact r55 w C h
  · exact r64 w C h
  · exact r65 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r67 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [1,0,0,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r68 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,1,0,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFHIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r69 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,1,0,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r70 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFHIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r71 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r72 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFHIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r73 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIKLJABCDEFHIKJABCEFHIKLJABDEFGHIKJABDEFHIKLJABDEGHIJKJABDEGHIKLJABDEGHJKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r74 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIJLJABCDEFHIJJABCEFHIJLJABDEFGHIJJABDEFHIJLJABDEGHIKLJABDEGHJKLJABDEGHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r75 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEGHIJK")
  decide +kernel

theorem r76 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,1,0,0,0,0] := by
  apply part_branch [[1,0,1,0,0,1,0,0,0,0],[0,1,1,0,0,1,0,0,0,0],[0,1,0,1,0,1,0,0,0,0],[0,1,0,0,1,1,0,0,0,0],[0,1,0,0,1,0,1,0,0,0],[0,1,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,1,0],[0,1,0,0,1,0,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r68 w C h
  · exact r69 w C h
  · exact r70 w C h
  · exact r71 w C h
  · exact r72 w C h
  · exact r73 w C h
  · exact r74 w C h
  · exact r75 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r77 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r78 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,1,1,0,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r79 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,1,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r80 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r81 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIKLJABCDEFHIKJABCEFHIKLJABDEFGHIKJABDEFHIKLJABDEGHIJKJABDEGHIKLJABDEGHJKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r82 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r83 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r84 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r85 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,1,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r86 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r87 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,1,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGIJK")
  decide +kernel

theorem r88 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,1,0,0,1,0,0] := by
  apply part_branch [[1,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,1,0,0],[0,0,1,0,1,0,0,1,0,0],[0,0,0,1,1,0,0,1,0,0],[0,0,0,1,0,1,0,1,0,0],[0,0,0,1,0,0,1,1,0,0],[0,0,0,1,0,0,1,0,1,0],[0,0,0,1,0,0,1,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r80 w C h
  · exact r81 w C h
  · exact r82 w C h
  · exact r83 w C h
  · exact r84 w C h
  · exact r85 w C h
  · exact r86 w C h
  · exact r87 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r89 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r90 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIJLJABCDEFHIJJABCEFHIJLJABDEFGHIJJABDEFHIJLJABDEGHIKLJABDEGHJKLJABDEGHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r91 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r92 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r93 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r94 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r95 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r96 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHJK")
  decide +kernel

theorem r97 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,1,0,0,0,1,0] := by
  apply part_branch [[1,0,0,0,1,0,0,0,1,0],[0,1,0,0,1,0,0,0,1,0],[0,0,1,0,1,0,0,0,1,0],[0,0,0,1,1,0,0,0,1,0],[0,0,0,1,0,1,0,0,1,0],[0,0,0,1,0,0,1,0,1,0],[0,0,0,1,0,0,0,1,1,0],[0,0,0,1,0,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r89 w C h
  · exact r90 w C h
  · exact r91 w C h
  · exact r92 w C h
  · exact r93 w C h
  · exact r94 w C h
  · exact r95 w C h
  · exact r96 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r98 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,1,0,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIJ")
  decide +kernel

theorem r99 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1] [0,0,0,1,0,0,0,0] := by
  apply part_branch [[1,0,0,0,1,0,0,0,0],[0,1,0,0,1,0,0,0,0],[0,0,1,0,1,0,0,0,0],[0,0,0,1,1,0,0,0,0],[0,0,0,1,0,1,0,0,0],[0,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r67 w C h
  · exact r76 w C h
  · exact r77 w C h
  · exact r78 w C h
  · exact r79 w C h
  · exact r88 w C h
  · exact r97 w C h
  · exact r98 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r100 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [1,0,0,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r101 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,1,0,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r102 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,1,0,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r103 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r104 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFHIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r105 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r106 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r107 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFGIJLJABCDEFGIJJABCEFGIJLJABDEFHIJLJABDEFGHIJJABDEFGIJLJABDEFHJKLJABDEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r108 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFHIJK")
  decide +kernel

theorem r109 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,0,1,0,0,0] := by
  apply part_branch [[1,0,1,0,0,0,1,0,0,0],[0,1,1,0,0,0,1,0,0,0],[0,1,0,1,0,0,1,0,0,0],[0,1,0,0,1,0,1,0,0,0],[0,1,0,0,0,1,1,0,0,0],[0,1,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r101 w C h
  · exact r102 w C h
  · exact r103 w C h
  · exact r104 w C h
  · exact r105 w C h
  · exact r106 w C h
  · exact r107 w C h
  · exact r108 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r110 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,1,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r111 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r112 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,1,0,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r113 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,1,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r114 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r115 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r116 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCDFGIJLJABCEFGIJLJABCDEFGIJJABCDFGIJLJABCEFGHIJJABCEFGIJLJABCEFHJKLJABCEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r117 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFHIJK")
  decide +kernel

theorem r118 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,0,1,0,0,0] := by
  apply part_branch [[1,0,0,1,0,0,1,0,0,0],[0,1,0,1,0,0,1,0,0,0],[0,0,1,1,0,0,1,0,0,0],[0,0,1,0,1,0,1,0,0,0],[0,0,1,0,0,1,1,0,0,0],[0,0,1,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r110 w C h
  · exact r111 w C h
  · exact r112 w C h
  · exact r113 w C h
  · exact r114 w C h
  · exact r115 w C h
  · exact r116 w C h
  · exact r117 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r119 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,1,0,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r120 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,1,1,0,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r121 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r122 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r123 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFGIJLJABCDEFGIJJABCEFGIJLJABDEFHIJLJABDEFGHIJJABDEFGIJLJABDEFHJKLJABDEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r124 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCDFGIJLJABCEFGIJLJABCDEFGIJJABCDFGIJLJABCEFGHIJJABCEFGIJLJABCEFHJKLJABCEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r125 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r126 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,0,1,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r127 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,0,1,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r128 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,0,1,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r129 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,0,1,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHJK")
  decide +kernel

theorem r130 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,1,0,0,1,0] := by
  apply part_branch [[1,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,1,0],[0,0,0,1,0,1,0,0,1,0],[0,0,0,0,1,1,0,0,1,0],[0,0,0,0,1,0,1,0,1,0],[0,0,0,0,1,0,0,1,1,0],[0,0,0,0,1,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r122 w C h
  · exact r123 w C h
  · exact r124 w C h
  · exact r125 w C h
  · exact r126 w C h
  · exact r127 w C h
  · exact r128 w C h
  · exact r129 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r131 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,1,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIJ")
  decide +kernel

theorem r132 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1] [0,0,0,0,1,0,0,0] := by
  apply part_branch [[1,0,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0],[0,0,0,1,0,1,0,0,0],[0,0,0,0,1,1,0,0,0],[0,0,0,0,1,0,1,0,0],[0,0,0,0,1,0,0,1,0],[0,0,0,0,1,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r100 w C h
  · exact r109 w C h
  · exact r118 w C h
  · exact r119 w C h
  · exact r120 w C h
  · exact r121 w C h
  · exact r130 w C h
  · exact r131 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r133 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [1,0,0,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r134 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,1,0,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r135 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,1,0,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r136 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r137 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIKLJABCDEFHIKJABCEFHIKLJABDEFGHIKJABDEFHIKLJABDEGHIJKJABDEGHIKLJABDEGHJKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r138 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r139 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,1,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r140 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r141 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,1,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGIJK")
  decide +kernel

theorem r142 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,0,0,1,0,0] := by
  apply part_branch [[1,0,1,0,0,0,0,1,0,0],[0,1,1,0,0,0,0,1,0,0],[0,1,0,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,1,1,0,0],[0,1,0,0,0,0,1,0,1,0],[0,1,0,0,0,0,1,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r134 w C h
  · exact r135 w C h
  · exact r136 w C h
  · exact r137 w C h
  · exact r138 w C h
  · exact r139 w C h
  · exact r140 w C h
  · exact r141 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r143 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCDFGHJKJABCEFGHJKJABCDEFGHJJABCDFGHJKJABCEFGIJKJABCEFGHIJJABCEFGHJKJABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r144 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r145 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIKLJABCDEFHIKJABCEFHIKLJABDEFGHIKJABDEFHIKLJABDEGHIJKJABDEGHIKLJABDEGHJKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r146 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r147 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,1,0,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r148 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r149 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,1,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r150 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r151 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,1,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGIJK")
  decide +kernel

theorem r152 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,1,0,0,1,0,0] := by
  apply part_branch [[1,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,1,0,0],[0,0,1,0,1,0,0,1,0,0],[0,0,0,1,1,0,0,1,0,0],[0,0,0,1,0,1,0,1,0,0],[0,0,0,1,0,0,1,1,0,0],[0,0,0,1,0,0,1,0,1,0],[0,0,0,1,0,0,1,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r144 w C h
  · exact r145 w C h
  · exact r146 w C h
  · exact r147 w C h
  · exact r148 w C h
  · exact r149 w C h
  · exact r150 w C h
  · exact r151 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r153 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,1,0,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r154 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,0,1,1,0,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r155 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r156 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,0,1,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIJ")
  decide +kernel

theorem r157 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1] [0,0,0,0,0,1,0,0] := by
  apply part_branch [[1,0,0,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0],[0,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0],[0,0,0,0,1,0,1,0,0],[0,0,0,0,0,1,1,0,0],[0,0,0,0,0,1,0,1,0],[0,0,0,0,0,1,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r133 w C h
  · exact r142 w C h
  · exact r143 w C h
  · exact r152 w C h
  · exact r153 w C h
  · exact r154 w C h
  · exact r155 w C h
  · exact r156 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r158 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [1,0,0,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r159 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,1,0,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r160 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,1,0,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r161 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r162 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIJLJABCDEFHIJJABCEFHIJLJABDEFGHIJJABDEFHIJLJABDEGHIKLJABDEGHJKLJABDEGHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r163 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFGIJLJABCDEFGIJJABCEFGIJLJABDEFHIJLJABDEFGHIJJABDEFGIJLJABDEFHJKLJABDEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r164 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r165 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r166 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABDEFGHJK")
  decide +kernel

theorem r167 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,1,0,0,0,0,0,1,0] := by
  apply part_branch [[1,0,1,0,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,1,0],[0,1,0,1,0,0,0,0,1,0],[0,1,0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,1,0],[0,1,0,0,0,0,0,1,1,0],[0,1,0,0,0,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r159 w C h
  · exact r160 w C h
  · exact r161 w C h
  · exact r162 w C h
  · exact r163 w C h
  · exact r164 w C h
  · exact r165 w C h
  · exact r166 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r168 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,1,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r169 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,1,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r170 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,1,0,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r171 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r172 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCDFGIJLJABCEFGIJLJABCDEFGIJJABCDFGIJLJABCEFGHIJJABCEFGIJLJABCEFHJKLJABCEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r173 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r174 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r175 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCEFGHJK")
  decide +kernel

theorem r176 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,1,0,0,0,0,1,0] := by
  apply part_branch [[1,0,0,1,0,0,0,0,1,0],[0,1,0,1,0,0,0,0,1,0],[0,0,1,1,0,0,0,0,1,0],[0,0,1,0,1,0,0,0,1,0],[0,0,1,0,0,1,0,0,1,0],[0,0,1,0,0,0,1,0,1,0],[0,0,1,0,0,0,0,1,1,0],[0,0,1,0,0,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r168 w C h
  · exact r169 w C h
  · exact r170 w C h
  · exact r171 w C h
  · exact r172 w C h
  · exact r173 w C h
  · exact r174 w C h
  · exact r175 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r177 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r178 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFHIJLJABCDEFHIJJABCEFHIJLJABDEFGHIJJABDEFHIJLJABDEGHIKLJABDEGHJKLJABDEGHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r179 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r180 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,1,0,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r181 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r182 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r183 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r184 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDFGHJK")
  decide +kernel

theorem r185 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,1,0,0,0,1,0] := by
  apply part_branch [[1,0,0,0,1,0,0,0,1,0],[0,1,0,0,1,0,0,0,1,0],[0,0,1,0,1,0,0,0,1,0],[0,0,0,1,1,0,0,0,1,0],[0,0,0,1,0,1,0,0,1,0],[0,0,0,1,0,0,1,0,1,0],[0,0,0,1,0,0,0,1,1,0],[0,0,0,1,0,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r177 w C h
  · exact r178 w C h
  · exact r179 w C h
  · exact r180 w C h
  · exact r181 w C h
  · exact r182 w C h
  · exact r183 w C h
  · exact r184 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r186 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [1,0,0,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r187 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,1,0,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCEFGIJLJABCDEFGIJJABCEFGIJLJABDEFHIJLJABDEFGHIJJABDEFGIJLJABDEFHJKLJABDEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r188 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,1,0,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "AJABCDFGIJLJABCEFGIJLJABCDEFGIJJABCDFGIJLJABCEFGHIJJABCEFGIJLJABCEFHJKLJABCEFHIKL")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r189 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,1,0,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r190 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,0,1,1,0,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r191 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,0,1,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r192 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,0,1,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGIJK")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r193 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1] [0,0,0,0,1,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEGHJK")
  decide +kernel

theorem r194 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,1,0,0,1,0] := by
  apply part_branch [[1,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,1,0],[0,0,0,1,0,1,0,0,1,0],[0,0,0,0,1,1,0,0,1,0],[0,0,0,0,1,0,1,0,1,0],[0,0,0,0,1,0,0,1,1,0],[0,0,0,0,1,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r186 w C h
  · exact r187 w C h
  · exact r188 w C h
  · exact r189 w C h
  · exact r190 w C h
  · exact r191 w C h
  · exact r192 w C h
  · exact r193 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r195 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,0,1,0,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r196 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,0,0,1,1,0] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFHIJ")
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r197 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1] [0,0,0,0,0,0,1,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGIJ")
  decide +kernel

theorem r198 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1] [0,0,0,0,0,0,1,0] := by
  apply part_branch [[1,0,0,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0],[0,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,0,1,0],[0,0,0,0,1,0,0,1,0],[0,0,0,0,0,1,0,1,0],[0,0,0,0,0,0,1,1,0],[0,0,0,0,0,0,1,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r158 w C h
  · exact r167 w C h
  · exact r176 w C h
  · exact r185 w C h
  · exact r194 w C h
  · exact r195 w C h
  · exact r196 w C h
  · exact r197 w C h

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem r199 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1] [0,0,0,0,0,0,0,1] := by
  apply A023393Symbolic7.part_from_replay h 2 _ _ (decode "JABCDEFGHI")
  decide +kernel

theorem r200 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [1,1,1,1] [0,0,0,0,0,0,0] := by
  apply part_branch [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (by decide)

  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r0 w C h
  · exact r41 w C h
  · exact r66 w C h
  · exact r99 w C h
  · exact r132 w C h
  · exact r157 w C h
  · exact r198 w C h
  · exact r199 w C h

theorem r201 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [0,1,1,1,1] [0,0,0,0,0,0] := by
  apply part_branch [[0,0,0,0,0,0,0]] (by decide)
  intro q hq
  simp only [List.mem_singleton] at hq
  subst q
  exact r200 w C h

theorem r202 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [0,0,1,1,1,1] [0,0,0,0,0] := by
  apply part_branch [[0,0,0,0,0,0]] (by decide)
  intro q hq
  simp only [List.mem_singleton] at hq
  subst q
  exact r201 w C h

theorem r203 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [0,0,0,1,1,1,1] [0,0,0,0] := by
  apply part_branch [[0,0,0,0,0]] (by decide)
  intro q hq
  simp only [List.mem_singleton] at hq
  subst q
  exact r202 w C h

theorem r204 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [0,0,0,0,1,1,1,1] [0,0,0] := by
  apply part_branch [[0,0,0,0]] (by decide)
  intro q hq
  simp only [List.mem_singleton] at hq
  subst q
  exact r203 w C h

theorem r205 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [0,0,0,0,0,1,1,1,1] [0,0] := by
  apply part_branch [[0,0,0]] (by decide)
  intro q hq
  simp only [List.mem_singleton] at hq
  subst q
  exact r204 w C h

theorem r206 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [0,0,0,0,0,0,1,1,1,1] [0] := by
  apply part_branch [[0,0]] (by decide)
  intro q hq
  simp only [List.mem_singleton] at hq
  subst q
  exact r205 w C h

theorem r207 (w : Ticks) (C : ℤ) (h : Hyp w C) : Part (W w) C 2 [0,0,0,0,0,0,0,1,1,1,1] [] := by
  apply part_branch [[0]] (by decide)
  intro q hq
  simp only [List.mem_singleton] at hq
  subst q
  exact r206 w C h


def lab (i : Fin 12) : Nat := if i.val < 7 then 0 else if i.val < 11 then 1 else 2
def todo : List Nat := [0,0,0,0,0,0,0,1,1,1,1]
theorem perm_lab : (2::todo).Perm (List.ofFn lab) := by decide

/-- Two linear inequalities alone forbid seven outer angles, four marked
angles and one high angle. No assumption of a common exact mark radius. -/
theorem no_two_stencils (w : Ticks) (C : ℤ) (hc : Hyp w C) (t : Fin 12 → ℝ)
    (hr : ∀ i j, i ≠ j → t i ≤ t j →
      (W w (lab i) (lab j) : ℝ) ≤ t j-t i ∧
      (W w (lab j) (lab i) : ℝ) ≤ (C:ℝ)-(t j-t i)) : False :=
  ordered_angle_part_no (W w) C lab 2 todo perm_lab (r207 w C hc) t hr

#print axioms A023393Symbolic7.no_two_stencils
end A023393Symbolic7
