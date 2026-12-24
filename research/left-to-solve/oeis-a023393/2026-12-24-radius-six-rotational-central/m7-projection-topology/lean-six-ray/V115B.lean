import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.OfFn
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


namespace A023393ProjectionSmall
open A023393Orders A023393Trace A023393AngleTick6 A023393M5
noncomputable section

structure Rays {n : ℕ} (r θ : Fin n → ℝ) : Prop where
  ru : Monotone r
  unit : ∀ i, 1 ≤ r i
  angle : ∀ i, θ i ∈ Set.Icc 0 Real.pi
  pair : ∀ i j, i≠j →
    4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
    4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))

structure Chart (n : ℕ) where
  lo : Fin n → Nat
  hi : Fin n → Nat
  tag : Fin n → Nat
  W : Nat → Nat → Nat

def chartReal {n : ℕ} (B : Chart n) (x y : Nat) : ℤ := B.W x y

def In {n : ℕ} (B : Chart n) (r : Fin n → ℝ) : Prop :=
  ∀ i, rad (B.lo i) ≤ r i ∧ r i ≤ rad (B.hi i)

def MatrixOK {n : ℕ} (B : Chart n) : Prop :=
  (∀ i j : Fin n, B.W (B.tag i) (B.tag j) = B.W (B.tag j) (B.tag i)) ∧
  ∀ i j : Fin n, i<j →
    let k := B.W (B.tag i) (B.tag j)
    k=0 ∨ ((TickRow.mk (B.lo i) (B.hi j) k).OK ∧
      (TickRow.mk (min (B.hi i) (B.hi j)) (B.hi j) k).OK)

theorem smallD_sym (a b c : ℝ) : D a b c = D b a c := by unfold D; ring

theorem gapAB {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r) (i j : Fin n) (hij : i<j)
    {δ : ℝ} (hd : 0≤δ ∧ δ≤Real.pi)
    (hD : 4 ≤ D (r i) (r j) (Real.cos δ) ∧ 4 ≤ D (r i) (r j) (-Real.cos δ)) :
    (B.W (B.tag i) (B.tag j) : ℝ)*Real.pi/1000000 ≤ δ ∧
      δ ≤ Real.pi-(B.W (B.tag i) (B.tag j) : ℝ)*Real.pi/1000000 := by
  rcases hB.2 i j hij with hz | ⟨hA,hZ⟩
  · simpa only [hz,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hd
  · have hs : r i ≤ rad (min (B.hi i) (B.hi j)) := by
      rcases le_total (B.hi i) (B.hi j) with h | h
      · simpa only [min_eq_left h] using (hr i).2
      · rw [min_eq_right h]
        exact (P.ru hij.le).trans (hr j).2
    have hp : 0<r i := (by norm_num : (0:ℝ)<1).trans_le (P.unit i)
    exact ordered_box_gaps hp (P.ru hij.le) (hr j).2 ⟨(hr i).1,hs⟩ hd
      hA.2.1 (row_to_chord hA) (row_to_chord hZ) hD

theorem gapAny {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r) (i j : Fin n) (hij : i≠j)
    {δ : ℝ} (hd : 0≤δ ∧ δ≤Real.pi)
    (hD : 4 ≤ D (r i) (r j) (Real.cos δ) ∧ 4 ≤ D (r i) (r j) (-Real.cos δ)) :
    (B.W (B.tag i) (B.tag j) : ℝ)*Real.pi/1000000 ≤ δ ∧
      δ ≤ Real.pi-(B.W (B.tag i) (B.tag j) : ℝ)*Real.pi/1000000 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact gapAB B hB P hr i j h hd hD
  · have hX : 4 ≤ D (r j) (r i) (Real.cos δ) ∧ 4 ≤ D (r j) (r i) (-Real.cos δ) := by
      simpa only [smallD_sym (r j) (r i)] using hD
    rw [hB.1 i j]
    exact gapAB B hB P hr j i h hd hX

theorem word_good {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r) :
    ∃ l : List Nat, (List.ofFn B.tag).Perm l ∧ Good (chartReal B) 1000000 l := by
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration θ n (Fintype.card_fin _)
  let l := List.ofFn (B.tag ∘ e)
  have hl : l.length=n := List.length_ofFn
  let f (i : Fin l.length) := e (Fin.cast hl i)
  let θt (i : Fin l.length) := θ (f i)
  have ht : Monotone θt := fun _ _ h => he h
  let K : ℝ := 1000000/Real.pi
  have hK : 0<K := div_pos (by norm_num) Real.pi_pos
  have hp : Real.pi≠0 := Real.pi_pos.ne'
  have cancel (z : ℝ) : z*Real.pi/1000000*K=z := by dsimp [K];field_simp [hp]
  have scalePi : Real.pi*K=1000000 := by dsimp [K];field_simp [hp]
  have hlabel (i : Fin l.length) : l.get i=B.tag (f i) := by
    change (List.ofFn (B.tag ∘ e))[i.val]'_ = B.tag (e ⟨i.val,by simpa only [hl] using i.isLt⟩)
    simp only [List.getElem_ofFn,Function.comp_apply]
  refine ⟨l,(Equiv.Perm.ofFn_comp_perm e B.tag).symm,?_⟩
  apply ordered_index_gaps_admit l (fun i => θt i*K)
  intro i j hij
  have hf : Function.Injective f := e.injective.comp (Fin.cast_injective hl)
  have hne : f i≠f j := fun h => (ne_of_lt hij) (hf h)
  have hs : 0≤θt j-θt i ∧ θt j-θt i≤Real.pi :=
    ⟨sub_nonneg.mpr (ht hij.le),by linarith only [(P.angle (f i)).1,(P.angle (f j)).2]⟩
  have hD := P.pair (f i) (f j) hne
  have hh := gapAny B hB P hr (f i) (f j) hne hs hD
  have hU : (B.W (B.tag (f i)) (B.tag (f j)) : ℝ)*Real.pi/1000000 ≤ Real.pi-(θt j-θt i) := by
    linarith only [hh.2]
  have hA := mul_le_mul_of_nonneg_right hh.1 hK.le
  have hZ := mul_le_mul_of_nonneg_right hU hK.le
  rw [cancel,sub_mul] at hA
  rw [cancel,sub_mul,sub_mul,scalePi] at hZ
  rw [hlabel,hlabel]
  have hC : ((1000000 : ℤ) : ℝ) = (1000000 : ℝ) := by norm_num
  simpa only [chartReal,Int.cast_natCast,hC,hB.1 (f j) (f i)] using And.intro hA hZ

theorem word_good_any {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r)
    (e : Equiv.Perm (Fin n)) (he : Monotone (θ ∘ e)) :
    Good (chartReal B) 1000000 (List.ofFn (B.tag ∘ e)) := by
  let l := List.ofFn (B.tag ∘ e)
  have hl : l.length=n := List.length_ofFn
  let f (i : Fin l.length) := e (Fin.cast hl i)
  let θt (i : Fin l.length) := θ (f i)
  have ht : Monotone θt := fun _ _ h => he h
  let K : ℝ := 1000000/Real.pi
  have hK : 0<K := div_pos (by norm_num) Real.pi_pos
  have hp : Real.pi≠0 := Real.pi_pos.ne'
  have cancel (z : ℝ) : z*Real.pi/1000000*K=z := by dsimp [K];field_simp [hp]
  have scalePi : Real.pi*K=1000000 := by dsimp [K];field_simp [hp]
  have hlabel (i : Fin l.length) : l.get i=B.tag (f i) := by
    change (List.ofFn (B.tag ∘ e))[i.val]'_ = B.tag (e ⟨i.val,by simpa only [hl] using i.isLt⟩)
    simp only [List.getElem_ofFn,Function.comp_apply]
  change Good (chartReal B) 1000000 l
  apply ordered_index_gaps_admit l (fun i => θt i*K)
  intro i j hij
  have hf : Function.Injective f := e.injective.comp (Fin.cast_injective hl)
  have hne : f i≠f j := fun h => (ne_of_lt hij) (hf h)
  have hs : 0≤θt j-θt i ∧ θt j-θt i≤Real.pi :=
    ⟨sub_nonneg.mpr (ht hij.le),by linarith only [(P.angle (f i)).1,(P.angle (f j)).2]⟩
  have hD := P.pair (f i) (f j) hne
  have hh := gapAny B hB P hr (f i) (f j) hne hs hD
  have hU : (B.W (B.tag (f i)) (B.tag (f j)) : ℝ)*Real.pi/1000000 ≤ Real.pi-(θt j-θt i) := by
    linarith only [hh.2]
  have hA := mul_le_mul_of_nonneg_right hh.1 hK.le
  have hZ := mul_le_mul_of_nonneg_right hU hK.le
  rw [cancel,sub_mul] at hA
  rw [cancel,sub_mul,sub_mul,scalePi] at hZ
  rw [hlabel,hlabel]
  have hC : ((1000000 : ℤ) : ℝ) = (1000000 : ℝ) := by norm_num
  simpa only [chartReal,Int.cast_natCast,hC,hB.1 (f j) (f i)] using And.intro hA hZ

theorem chart_excludes {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    (hn : ∀ l, (List.ofFn B.tag).Perm l → ¬ Good (chartReal B) 1000000 l)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r) : False := by
  obtain ⟨l,hp,hg⟩ := word_good B hB P hr
  exact (hn l hp) hg

theorem sq_pair {n : ℕ} {r θ : Fin n → ℝ} (P : Rays r θ) {i j : Fin n} (hij : i≠j) :
    4 ≤ (r i)^2+(r j)^2 := by
  have hh := P.pair i j hij
  simp only [D] at hh
  linarith only [hh.1,hh.2]

theorem safePush {r s V c : ℝ} (hr : 0<r) (hs : 0≤s) (hRV : r≤V) (hSV : s≤V)
    (hcut : V^2-4≤r*V) (hD : 4≤D r s c) : 4≤D V s c := by
  have hsq : s^2≤V^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hSV) (add_nonneg hs (hs.trans hSV))]
  have hD' : 4≤r^2+s^2-2*r*s*c := hD
  have hb : 2*s*c≤V+r := by
    by_contra! h
    nlinarith only [hsq,hcut,hD',mul_pos hr (sub_pos.mpr h)]
  unfold D
  nlinarith only [hD',mul_nonneg (sub_nonneg.mpr hRV) (sub_nonneg.mpr hb)]

def sat (J V x : ℝ) : ℝ := if J≤x then V else x

theorem sat_unit {J V x : ℝ} (hx : 1≤x) (hV : x≤V) : 1≤sat J V x := by
  unfold sat
  split
  · exact hx.trans hV
  · exact hx

theorem sat_upper {J V x : ℝ} (hV : x≤V) : sat J V x≤V := by unfold sat; split <;> first | exact le_rfl | exact hV

theorem sat_pair {J V x y c : ℝ} (hx : 1≤x) (hy : 1≤y) (hX : x≤V) (hY : y≤V)
    (hcut : V^2-4≤J*V) (hD : 4≤D x y c) : 4≤D (sat J V x) (sat J V y) c := by
  have hV := hx.trans hX
  have hD' : 4≤D (sat J V x) y c := by
    unfold sat
    split
    · rename_i h
      exact safePush (by linarith only [hx]) (by linarith only [hy]) hX hY
        (hcut.trans (mul_le_mul_of_nonneg_right h (by linarith only [hV]))) hD
    · exact hD
  rw [smallD_sym]
  rw [smallD_sym] at hD'
  unfold sat
  by_cases hyJ : J≤y
  · rw [if_pos hyJ]
    exact safePush (by linarith only [hy]) (by
      have h := sat_unit (J:=J) hx hX
      unfold sat at h
      linarith only [h]) hY (sat_upper (J:=J) hX)
      (hcut.trans (mul_le_mul_of_nonneg_right hyJ (by linarith only [hV]))) hD'
  · rw [if_neg hyJ]
    exact hD'

#print axioms A023393ProjectionSmall.word_good
#print axioms A023393ProjectionSmall.chart_excludes
#print axioms A023393ProjectionSmall.sat_pair
end
end A023393ProjectionSmall

namespace A023393ProjectionSmall
open A023393Orders A023393Trace A023393AngleTick6 A023393M5
noncomputable section

theorem continuously_sorted_sat {J V : ℝ} {n : Nat} {r θ : Fin n → ℝ}
    (P : Rays r θ) (hv : ∀ i, r i≤V) (hcut : V^2-4≤J*V) :
    Rays (sat J V ∘ r) θ := by
  refine ⟨?_,fun i => sat_unit (P.unit i) (hv i),P.angle,?_⟩
  · intro i j hij
    change sat J V (r i)≤sat J V (r j)
    by_cases h : J≤r j
    · simpa only [sat,if_pos h] using sat_upper (J:=J) (hv i)
    · have hi : ¬ J≤r i := fun h0 => h (h0.trans (P.ru hij))
      simp only [sat,if_neg hi,if_neg h]
      exact P.ru hij
  · intro i j hij
    have hD := P.pair i j hij
    exact ⟨sat_pair (P.unit i) (P.unit j) (hv i) (hv j) hcut hD.1,
      sat_pair (P.unit i) (P.unit j) (hv i) (hv j) hcut hD.2⟩

theorem sat_nonouter {J V x : ℝ} (hx : sat J V x≠V) : sat J V x<J := by
  by_cases h : J≤x
  · exact False.elim (hx (if_pos h))
  · simpa only [sat,if_neg h] using lt_of_not_ge h

def fromTables (n : Nat) (L H G : List Nat) (W : Nat→Nat→Nat) : Chart n :=
  ⟨fun i=>L.getD i.val 0,fun i=>H.getD i.val 0,fun i=>G.getD i.val 0,W⟩

def uniform (n : Nat) (L H W : Nat) : Chart n :=
  ⟨fun _=>L,fun _=>H,fun _=>0,fun _ _=>W⟩

def offset (m n a : Nat) (ha : a+m≤n) (i : Fin m) : Fin n :=
  ⟨a+i.val,by have h := i.isLt;omega⟩

theorem offset_strict (m n a : Nat) (ha : a+m≤n) : StrictMono (offset m n a ha) := by
  intro i j h
  change a+i.val<a+j.val
  exact Nat.add_lt_add_left h _

theorem vertical_subset {m n : Nat} {e : Fin m → Fin n} (he : StrictMono e)
    {r θ : Fin n → ℝ} (P : Rays r θ) : Rays (r∘e) (θ∘e) :=
  ⟨P.ru.comp he.monotone,fun i=>P.unit (e i),fun i=>P.angle (e i),
    fun i j hij=>P.pair (e i) (e j) (fun h=>hij (he.injective h))⟩

theorem sq_small (a b : ℝ) (ha : 0≤a) (h : a≤b) : a^2≤b^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha (ha.trans h))]

theorem pair_lowers {n : Nat} {r θ : Fin n→ℝ} (P : Rays r θ)
    {i j : Fin n} (hne : i≠j) {a b : ℝ} (hb : r j≤b)
    (h : a^2+b^2≤4) : a≤r i := by
  by_contra! ha
  have hr : 0≤r i := (by norm_num : (0:ℝ)≤1).trans (P.unit i)
  have hq : 0≤r j := (by norm_num : (0:ℝ)≤1).trans (P.unit j)
  have hs : (r i)^2<a^2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha) (by linarith only [ha,hr] : 0<r i+a)]
  exact (not_le_of_gt (add_lt_add_of_lt_of_le hs (sq_small _ _ hq hb))) (h.trans (sq_pair P hne))

theorem two_small_absurd {n : Nat} {r θ : Fin n→ℝ} (P : Rays r θ)
    {i j : Fin n} (hne : i≠j) {J : ℝ} (hi : r i≤J) (hj : r j≤J) (hJ : 2*J^2<4) : False := by
  have h0 : 0≤r i := (by norm_num : (0:ℝ)≤1).trans (P.unit i)
  have h1 : 0≤r j := (by norm_num : (0:ℝ)≤1).trans (P.unit j)
  nlinarith only [sq_pair P hne,sq_small _ _ h0 hi,sq_small _ _ h1 hj,hJ]

theorem uniform_block {n L H d : Nat} (B : MatrixOK (uniform n L H d))
    (h : ∀ l, (List.replicate n (0:Nat)).Perm l → ¬ Good (fun _ _ => (d:ℤ)) 1000000 l)
    {r θ : Fin n→ℝ} (P : Rays r θ) (hR : ∀ i, rad L≤r i ∧ r i≤rad H) : False := by
  apply chart_excludes (uniform n L H d) B _ P hR
  intro l hp
  have hp' : (List.replicate n (0:Nat)).Perm l := by
    simpa only [uniform,List.ofFn_const] using hp
  exact h l hp'

end
end A023393ProjectionSmall

namespace A023393OppositeSix
open A023393ProjectionSmall A023393M5 A023393Orders A023393Trace
noncomputable section

def tag (i : Fin 6) : Nat := if i=0 then 1 else if i=1 then 2 else 0

def goodTail : List Nat := [0,0,1,0,0]

def badTails : List (List Nat) := [[0,0,0,0,1],[1,0,0,0,0],[0,1,0,0,0],[0,0,0,1,0]]

def Opposite (l : List Nat) : Prop :=
  ∃ p q : List Nat, l=p++q ∧ q++p=2::goodTail

theorem five_catalog {l : List Nat} (hp : ([1,0,0,0,0] : List Nat).Perm l) :
    l ∈ goodTail::badTails := by
  have h1 : (1 : Nat) ∈ l := hp.mem_iff.mp (by decide)
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h1
  have h2 : (List.replicate 4 (0 : Nat)).Perm (u++v) :=
    (hp.trans List.perm_middle).cons_inv
  have hz : u++v = List.replicate 4 (0 : Nat) := List.perm_replicate.mp h2.symm
  have hl : u.length+v.length=4 := by
    simpa only [List.length_append,List.length_replicate] using congrArg List.length hz
  have heU : u = List.replicate u.length (0 : Nat) := by
    apply List.eq_replicate_of_mem
    intro x hx
    have hh : x ∈ u++v := List.mem_append.mpr (Or.inl hx)
    rw [hz] at hh
    exact List.eq_of_mem_replicate hh
  have heV : v = List.replicate v.length (0 : Nat) := by
    apply List.eq_replicate_of_mem
    intro x hx
    have hh : x ∈ u++v := List.mem_append.mpr (Or.inr hx)
    rw [hz] at hh
    exact List.eq_of_mem_replicate hh
  have hc : u.length=0 ∨ u.length=1 ∨ u.length=2 ∨ u.length=3 ∨ u.length=4 := by omega
  rcases hc with h | h | h | h | h
  · have vlen : v.length=4 := by omega
    have u' : u = List.replicate 0 (0 : Nat) := heU.trans (by rw [h])
    have v' : v = List.replicate 4 (0 : Nat) := heV.trans (by rw [vlen])
    rw [u',v']
    decide +kernel
  · have vlen : v.length=3 := by omega
    have u' : u = List.replicate 1 (0 : Nat) := heU.trans (by rw [h])
    have v' : v = List.replicate 3 (0 : Nat) := heV.trans (by rw [vlen])
    rw [u',v']
    decide +kernel
  · have vlen : v.length=2 := by omega
    have u' : u = List.replicate 2 (0 : Nat) := heU.trans (by rw [h])
    have v' : v = List.replicate 2 (0 : Nat) := heV.trans (by rw [vlen])
    rw [u',v']
    decide +kernel
  · have vlen : v.length=1 := by omega
    have u' : u = List.replicate 3 (0 : Nat) := heU.trans (by rw [h])
    have v' : v = List.replicate 1 (0 : Nat) := heV.trans (by rw [vlen])
    rw [u',v']
    decide +kernel
  · have vlen : v.length=0 := by omega
    have u' : u = List.replicate 4 (0 : Nat) := heU.trans (by rw [h])
    have v' : v = List.replicate 0 (0 : Nat) := heV.trans (by rw [vlen])
    rw [u',v']
    decide +kernel

theorem from_bad (W : Nat → Nat → ℤ) {l : List Nat}
    (bad : ∀ b ∈ badTails, ¬ Good W 1000000 (2::b))
    (hp : ([2,1,0,0,0,0] : List Nat).Perm l) (hg : Good W 1000000 l) : Opposite l := by
  have hx : (2 : Nat) ∈ l := hp.mem_iff.mp (by decide)
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hx
  have hgood : Good W 1000000 (2::(q++p)) :=
    A023393Fast.good_rotate W 1000000 p (2::q) hg
  have hperm : ([2,1,0,0,0,0] : List Nat).Perm (2::(q++p)) :=
    hp.trans List.perm_append_comm
  have hlook : q++p ∈ goodTail::badTails := five_catalog hperm.cons_inv
  rcases List.mem_cons.mp hlook with he | hbad
  · exact ⟨p,2::q,rfl,by change 2::(q++p) = 2::goodTail; rw [he]⟩
  · exact False.elim (bad _ hbad hgood)

theorem tag_perm (e : Equiv.Perm (Fin 6)) :
    ([2,1,0,0,0,0] : List Nat).Perm (List.ofFn (tag∘e)) :=
  (by decide +kernel : ([2,1,0,0,0,0] : List Nat).Perm (List.ofFn tag)).trans
    (Equiv.Perm.ofFn_comp_perm e tag).symm

theorem five_out_uniform (l : List Nat) (h : (List.replicate 5 0).Perm l) :
    ¬ Good (fun _ _ => 200067) 1000000 l := by
  rw [← List.replicate_perm.mp h]
  apply cutOK_sound (path := [0,1,2,3,4])
  decide +kernel

theorem three_in_uniform (l : List Nat) (h : (List.replicate 3 0).Perm l) :
    ¬ Good (fun _ _ => 333504) 1000000 l := by
  rw [← List.replicate_perm.mp h]
  apply cutOK_sound (path := [0,1,2])
  decide +kernel

def Window (r : Fin 6 → ℝ) (l0 l1 h0 h1 : Nat) : Prop :=
  (rad l0 ≤ r 0 ∧ r 0 ≤ rad h0) ∧ (rad l1 ≤ r 1 ∧ r 1 ≤ rad h1)

namespace Cell0
def WN (a b : Nat) : Nat := (([[200067,144799,144799],[144799,0,333504],[144799,333504,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell0

theorem node1 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1499 1000 1999 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1499 ≤ r 0 := h.1.1
  have c1 : rad 1499 ≤ r 1 := c0.trans (P.ru (by decide : (0 : Fin 6) ≤ 1))
  have d0 : r 0 ≤ rad 1999 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1499,1499,3235,3235,3235,3235] [1999,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell0.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell0.WN a b : ℤ)) Cell0.bad (tag_perm e) hx

namespace Cell1
def WN (a b : Nat) : Nat := (([[200067,37428,188972],[37428,0,377860],[188972,377860,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell1

theorem node5 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1249 1830 1499 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1249 ≤ r 0 := h.1.1
  have c1 : rad 1830 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1499 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1249,1830,3235,3235,3235,3235] [1499,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell1.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell1.WN a b : ℤ)) Cell1.bad (tag_perm e) hx

namespace Cell2
def WN (a b : Nat) : Nat := (([[200067,37428,171503],[37428,0,405993],[171503,405993,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell2

theorem node6 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1249 1661 1499 1830) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1249 ≤ r 0 := h.1.1
  have c1 : rad 1661 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1499 := h.1.2
  have d1 : r 1 ≤ rad 1830 := h.2.2
  let B := fromTables 6 [1249,1661,3235,3235,3235,3235] [1499,1830,3235,3235,3235,3235] [1,2,0,0,0,0] Cell2.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell2.WN a b : ℤ)) Cell2.bad (tag_perm e) hx

theorem node4 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1249 1661 1499 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1249 ≤ r 0 := h.1.1
  have c1 : rad 1661 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1499 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1830) (r 1) with hf | hb
  · exact node5 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node6 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

namespace Cell3
def WN (a b : Nat) : Nat := (([[200067,24597,199514],[24597,0,399083],[199514,399083,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell3

theorem node17 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1241 1988 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1241 ≤ r 0 := h.1.1
  have c1 : rad 1988 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1241,1988,3235,3235,3235,3235] [1249,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell3.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell3.WN a b : ℤ)) Cell3.bad (tag_perm e) hx

namespace Cell4
def WN (a b : Nat) : Nat := (([[200067,14228,199779],[14228,0,399754],[199779,399754,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell4

theorem node20 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1237 1993 1241 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1237 ≤ r 0 := h.1.1
  have c1 : rad 1993 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1241 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1237,1993,3235,3235,3235,3235] [1241,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell4.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell4.WN a b : ℤ)) Cell4.bad (tag_perm e) hx

namespace Cell5
def WN (a b : Nat) : Nat := (([[200067,0,199779],[0,0,400090],[199779,400090,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell5

theorem node21 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1233 1993 1237 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1233 ≤ r 0 := h.1.1
  have c1 : rad 1993 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1237 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1233,1993,3235,3235,3235,3235] [1237,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell5.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell5.WN a b : ℤ)) Cell5.bad (tag_perm e) hx

theorem node19 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1233 1993 1241 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1233 ≤ r 0 := h.1.1
  have c1 : rad 1993 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1241 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1237) (r 0) with hf | hb
  · exact node20 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node21 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

namespace Cell6
def WN (a b : Nat) : Nat := (([[200067,0,199514],[0,0,401061],[199514,401061,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell6

theorem node22 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1233 1988 1241 1993) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1233 ≤ r 0 := h.1.1
  have c1 : rad 1988 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1241 := h.1.2
  have d1 : r 1 ≤ rad 1993 := h.2.2
  let B := fromTables 6 [1233,1988,3235,3235,3235,3235] [1241,1993,3235,3235,3235,3235] [1,2,0,0,0,0] Cell6.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell6.WN a b : ℤ)) Cell6.bad (tag_perm e) hx

theorem node18 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1233 1988 1241 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1233 ≤ r 0 := h.1.1
  have c1 : rad 1988 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1241 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1993) (r 1) with hf | hb
  · exact node19 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node22 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

theorem node16 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1233 1988 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1233 ≤ r 0 := h.1.1
  have c1 : rad 1988 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1241) (r 0) with hf | hb
  · exact node17 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node18 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

namespace Cell7
def WN (a b : Nat) : Nat := (([[200067,0,198918],[0,0,401459],[198918,401459,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell7

theorem node23 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1233 1977 1249 1988) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1233 ≤ r 0 := h.1.1
  have c1 : rad 1977 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1988 := h.2.2
  let B := fromTables 6 [1233,1977,3235,3235,3235,3235] [1249,1988,3235,3235,3235,3235] [1,2,0,0,0,0] Cell7.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell7.WN a b : ℤ)) Cell7.bad (tag_perm e) hx

theorem node15 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1233 1977 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1233 ≤ r 0 := h.1.1
  have c1 : rad 1977 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1988) (r 1) with hf | hb
  · exact node16 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node23 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

namespace Cell8
def WN (a b : Nat) : Nat := (([[200067,0,199514],[0,0,400425],[199514,400425,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell8

theorem node25 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1217 1988 1233 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1217 ≤ r 0 := h.1.1
  have c1 : rad 1988 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1233 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1217,1988,3235,3235,3235,3235] [1233,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell8.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell8.WN a b : ℤ)) Cell8.bad (tag_perm e) hx

namespace Cell9
def WN (a b : Nat) : Nat := (([[200067,0,198918],[0,0,402843],[198918,402843,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell9

theorem node26 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1217 1977 1233 1988) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1217 ≤ r 0 := h.1.1
  have c1 : rad 1977 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1233 := h.1.2
  have d1 : r 1 ≤ rad 1988 := h.2.2
  let B := fromTables 6 [1217,1977,3235,3235,3235,3235] [1233,1988,3235,3235,3235,3235] [1,2,0,0,0,0] Cell9.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell9.WN a b : ℤ)) Cell9.bad (tag_perm e) hx

theorem node24 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1217 1977 1233 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1217 ≤ r 0 := h.1.1
  have c1 : rad 1977 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1233 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1988) (r 1) with hf | hb
  · exact node25 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node26 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

theorem node14 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1217 1977 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1217 ≤ r 0 := h.1.1
  have c1 : rad 1977 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1233) (r 0) with hf | hb
  · exact node15 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node24 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

namespace Cell10
def WN (a b : Nat) : Nat := (([[200067,0,197728],[0,0,403839],[197728,403839,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell10

theorem node27 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1217 1956 1249 1977) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1217 ≤ r 0 := h.1.1
  have c1 : rad 1956 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1977 := h.2.2
  let B := fromTables 6 [1217,1956,3235,3235,3235,3235] [1249,1977,3235,3235,3235,3235] [1,2,0,0,0,0] Cell10.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell10.WN a b : ℤ)) Cell10.bad (tag_perm e) hx

theorem node13 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1217 1956 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1217 ≤ r 0 := h.1.1
  have c1 : rad 1956 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1977) (r 1) with hf | hb
  · exact node14 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node27 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

namespace Cell11
def WN (a b : Nat) : Nat := (([[200067,0,198918],[0,0,401765],[198918,401765,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell11

theorem node29 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1186 1977 1217 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1186 ≤ r 0 := h.1.1
  have c1 : rad 1977 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1217 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1186,1977,3235,3235,3235,3235] [1217,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell11.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell11.WN a b : ℤ)) Cell11.bad (tag_perm e) hx

namespace Cell12
def WN (a b : Nat) : Nat := (([[200067,0,197728],[0,0,406692],[197728,406692,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell12

theorem node30 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1186 1956 1217 1977) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1186 ≤ r 0 := h.1.1
  have c1 : rad 1956 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1217 := h.1.2
  have d1 : r 1 ≤ rad 1977 := h.2.2
  let B := fromTables 6 [1186,1956,3235,3235,3235,3235] [1217,1977,3235,3235,3235,3235] [1,2,0,0,0,0] Cell12.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell12.WN a b : ℤ)) Cell12.bad (tag_perm e) hx

theorem node28 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1186 1956 1217 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1186 ≤ r 0 := h.1.1
  have c1 : rad 1956 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1217 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1977) (r 1) with hf | hb
  · exact node29 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node30 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

theorem node12 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1186 1956 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1186 ≤ r 0 := h.1.1
  have c1 : rad 1956 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1217) (r 0) with hf | hb
  · exact node13 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node28 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

namespace Cell13
def WN (a b : Nat) : Nat := (([[200067,0,195133],[0,0,408395],[195133,408395,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell13

theorem node31 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1186 1914 1249 1956) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1186 ≤ r 0 := h.1.1
  have c1 : rad 1914 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1956 := h.2.2
  let B := fromTables 6 [1186,1914,3235,3235,3235,3235] [1249,1956,3235,3235,3235,3235] [1,2,0,0,0,0] Cell13.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell13.WN a b : ℤ)) Cell13.bad (tag_perm e) hx

theorem node11 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1186 1914 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1186 ≤ r 0 := h.1.1
  have c1 : rad 1914 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1956) (r 1) with hf | hb
  · exact node12 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node31 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

namespace Cell14
def WN (a b : Nat) : Nat := (([[200067,0,197728],[0,0,404357],[197728,404357,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell14

theorem node33 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1124 1956 1186 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1124 ≤ r 0 := h.1.1
  have c1 : rad 1956 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1186 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1124,1956,3235,3235,3235,3235] [1186,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell14.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell14.WN a b : ℤ)) Cell14.bad (tag_perm e) hx

namespace Cell15
def WN (a b : Nat) : Nat := (([[200067,0,195133],[0,0,414346],[195133,414346,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell15

theorem node34 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1124 1914 1186 1956) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1124 ≤ r 0 := h.1.1
  have c1 : rad 1914 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1186 := h.1.2
  have d1 : r 1 ≤ rad 1956 := h.2.2
  let B := fromTables 6 [1124,1914,3235,3235,3235,3235] [1186,1956,3235,3235,3235,3235] [1,2,0,0,0,0] Cell15.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell15.WN a b : ℤ)) Cell15.bad (tag_perm e) hx

theorem node32 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1124 1914 1186 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1124 ≤ r 0 := h.1.1
  have c1 : rad 1914 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1186 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1956) (r 1) with hf | hb
  · exact node33 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node34 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

theorem node10 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1124 1914 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1124 ≤ r 0 := h.1.1
  have c1 : rad 1914 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1186) (r 0) with hf | hb
  · exact node11 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node32 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

namespace Cell16
def WN (a b : Nat) : Nat := (([[200067,0,188972],[0,0,417565],[188972,417565,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell16

theorem node35 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1124 1830 1249 1914) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1124 ≤ r 0 := h.1.1
  have c1 : rad 1830 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1914 := h.2.2
  let B := fromTables 6 [1124,1830,3235,3235,3235,3235] [1249,1914,3235,3235,3235,3235] [1,2,0,0,0,0] Cell16.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell16.WN a b : ℤ)) Cell16.bad (tag_perm e) hx

theorem node9 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1124 1830 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1124 ≤ r 0 := h.1.1
  have c1 : rad 1830 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1914) (r 1) with hf | hb
  · exact node10 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node35 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

namespace Cell17
def WN (a b : Nat) : Nat := (([[200067,0,195133],[0,0,409521],[195133,409521,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell17

theorem node37 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1914 1124 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1914 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1124 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  let B := fromTables 6 [1000,1914,3235,3235,3235,3235] [1124,1999,3235,3235,3235,3235] [1,2,0,0,0,0] Cell17.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell17.WN a b : ℤ)) Cell17.bad (tag_perm e) hx

namespace Cell18
def WN (a b : Nat) : Nat := (([[200067,0,188972],[0,0,430807],[188972,430807,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell18

theorem node38 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1830 1124 1914) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1830 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1124 := h.1.2
  have d1 : r 1 ≤ rad 1914 := h.2.2
  let B := fromTables 6 [1000,1830,3235,3235,3235,3235] [1124,1914,3235,3235,3235,3235] [1,2,0,0,0,0] Cell18.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell18.WN a b : ℤ)) Cell18.bad (tag_perm e) hx

theorem node36 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1830 1124 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1830 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1124 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1914) (r 1) with hf | hb
  · exact node37 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node38 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

theorem node8 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1830 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1830 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1124) (r 0) with hf | hb
  · exact node9 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node36 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

namespace Cell19
def WN (a b : Nat) : Nat := (([[200067,0,171503],[0,0,436189],[171503,436189,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell19

theorem node39 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1661 1249 1830) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1661 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1830 := h.2.2
  let B := fromTables 6 [1000,1661,3235,3235,3235,3235] [1249,1830,3235,3235,3235,3235] [1,2,0,0,0,0] Cell19.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell19.WN a b : ℤ)) Cell19.bad (tag_perm e) hx

theorem node7 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1661 1249 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1661 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1249 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1830) (r 1) with hf | hb
  · exact node8 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node39 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

theorem node3 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1661 1499 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1661 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1499 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1249) (r 0) with hf | hb
  · exact node4 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node7 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

namespace Cell20
def WN (a b : Nat) : Nat := (([[200067,82017,91051],[82017,0,435157],[91051,435157,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell20

theorem node41 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1306 1324 1499 1661) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1306 ≤ r 0 := h.1.1
  have c1 : rad 1324 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1499 := h.1.2
  have d1 : r 1 ≤ rad 1661 := h.2.2
  let B := fromTables 6 [1306,1324,3235,3235,3235,3235] [1499,1661,3235,3235,3235,3235] [1,2,0,0,0,0] Cell20.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell20.WN a b : ℤ)) Cell20.bad (tag_perm e) hx

namespace Cell21
def WN (a b : Nat) : Nat := (([[200067,0,147873],[0,0,465688],[147873,465688,0]] : List (List Nat)).getD a []).getD b 0
theorem bad (l : List Nat) (hl : l ∈ badTails) :
    ¬ Good (fun a b => (WN a b : ℤ)) 1000000 (2::l) := by
  simp only [badTails,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with he | he | he | he <;> subst l
  · apply cutOK_sound (path := [5,0,1,2,3])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [5,0,2,3,4])
    decide +kernel
  · apply cutOK_sound (path := [0,1,2,3,4])
    decide +kernel
end Cell21

theorem node42 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1114 1324 1306 1661) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1114 ≤ r 0 := h.1.1
  have c1 : rad 1514 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) h.1.2 (by norm_num [rad])
  have d0 : r 0 ≤ rad 1306 := h.1.2
  have d1 : r 1 ≤ rad 1661 := h.2.2
  let B := fromTables 6 [1114,1514,3235,3235,3235,3235] [1306,1661,3235,3235,3235,3235] [1,2,0,0,0,0] Cell21.WN
  have hm : MatrixOK B := by unfold MatrixOK; decide +kernel
  have hi : In B r := by
    intro i
    fin_cases i
    · exact ⟨c0,d0⟩
    · exact ⟨c1,d1⟩
    · change rad 3235 ≤ r 2 ∧ r 2 ≤ rad 3235
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 3 ∧ r 3 ≤ rad 3235
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 4 ∧ r 4 ≤ rad 3235
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3235 ≤ r 5 ∧ r 5 ≤ rad 3235
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have htag : B.tag = tag := by funext i; fin_cases i <;> rfl
  have hx := word_good_any B hm P hi e he
  rw [htag] at hx
  exact from_bad (fun a b => (Cell21.WN a b : ℤ)) Cell21.bad (tag_perm e) hx

theorem node40 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1324 1499 1661) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1114 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) h.2.2 (by norm_num [rad])
  have c1 : rad 1324 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1499 := h.1.2
  have d1 : r 1 ≤ rad 1661 := h.2.2
  rcases le_total (rad 1306) (r 0) with hf | hb
  · exact node41 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node42 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

theorem node2 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1000 1499 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1324 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) h.1.2 (by norm_num [rad])
  have d0 : r 0 ≤ rad 1499 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1661) (r 1) with hf | hb
  · exact node3 P e he hout ⟨⟨c0,d0⟩,⟨hf,d1⟩⟩
  · exact node40 P e he hout ⟨⟨c0,d0⟩,⟨c1,hb⟩⟩

theorem node0 {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e))
    (hout : ∀ i : Fin 6, (2 : Fin 6) ≤ i → r i = rad 3235)
    (h : Window r 1000 1000 1999 1999) : Opposite (List.ofFn (tag∘e)) := by
  have c0 : rad 1000 ≤ r 0 := h.1.1
  have c1 : rad 1000 ≤ r 1 := h.2.1
  have d0 : r 0 ≤ rad 1999 := h.1.2
  have d1 : r 1 ≤ rad 1999 := h.2.2
  rcases le_total (rad 1499) (r 0) with hf | hb
  · exact node1 P e he hout ⟨⟨hf,d0⟩,⟨c1,d1⟩⟩
  · exact node2 P e he hout ⟨⟨c0,hb⟩,⟨c1,d1⟩⟩

theorem opposite_projection {r θ : Fin 6 → ℝ} (P : Rays r θ)
    (hr : ∀ i,r i ≤ rad 3235)
    (e : Equiv.Perm (Fin 6)) (he : Monotone (θ∘e)) :
    Opposite (List.ofFn (tag∘e)) := by
  let q : Fin 6 → ℝ := sat (rad 1999) (rad 3235) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 6) : q i ≤ rad 3235 := sat_upper (J := rad 1999) (hr i)
  have h1 : q 1 ≠ rad 3235 := by
    intro hh
    let f := offset 5 6 1 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 5 6 1 (by decide)) Q
    apply uniform_block (n:=5) (L:=3235) (H:=3235) (d:=200067) ?_ five_out_uniform HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : (1 : Fin 6) ≤ f i := by change 1 ≤ 1+i.val; omega
      have hj : q (f i) = rad 3235 := by
        refine le_antisymm (hV (f i)) ?_
        rw [←hh]
        exact Q.ru hi
      change rad 3235 ≤ q (f i) ∧ q (f i) ≤ rad 3235
      rw [hj]
      exact ⟨le_rfl,le_rfl⟩
  have h2 : q 2 = rad 3235 := by
    by_contra h
    let f := offset 3 6 0 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 3 6 0 (by decide)) Q
    have h2J : q 2 < rad 1999 := sat_nonouter (J:=rad 1999) (V:=rad 3235) (x:=r 2) h
    apply uniform_block (n:=3) (L:=1000) (H:=1999) (d:=333504) ?_ three_in_uniform HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : f i ≤ (2 : Fin 6) := by change 0+i.val ≤ 2; have hbound := i.isLt; omega
      exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit (f i)),
        (Q.ru hi).trans h2J.le⟩
  have hout (i : Fin 6) (hi : (2 : Fin 6) ≤ i) : q i = rad 3235 := by
    refine le_antisymm (hV i) ?_
    rw [←h2]
    exact Q.ru hi
  have h1J : q 1 ≤ rad 1999 := (sat_nonouter (J:=rad 1999) (V:=rad 3235) (x:=r 1) h1).le
  have h0J : q 0 ≤ rad 1999 := (Q.ru (by decide : (0 : Fin 6) ≤ 1)).trans h1J
  have unit (i : Fin 6) : rad 1000 ≤ q i := (by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit i)
  exact node0 Q e he hout ⟨⟨unit 0,h0J⟩,⟨unit 1,h1J⟩⟩

#print axioms A023393ProjectionSmall.word_good_any
#print axioms A023393OppositeSix.from_bad
#print axioms A023393OppositeSix.node0
#print axioms A023393OppositeSix.opposite_projection

end
end A023393OppositeSix
