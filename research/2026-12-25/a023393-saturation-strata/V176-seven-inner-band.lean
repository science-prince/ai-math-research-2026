import Mathlib.Algebra.BigOperators.Fin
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


namespace A023393SmallProjectionWords

namespace M140D0
def matrix : List (List Nat) := [[194052,0,115731],[0,0,457623],[115731,457623,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,5,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D0


namespace M140D1
def matrix : List (List Nat) := [[194052,0,112787],[0,0,497504],[112787,497504,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,5,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D1


namespace M140D2
def matrix : List (List Nat) := [[194052,0,112182],[0,0,499481],[112182,499481,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,5,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D2


namespace M140D3
def matrix : List (List Nat) := [[194052,9550,111265],[9550,0,498845],[111265,498845,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[4,5,0,1],[1,2,3,4]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D3


namespace M140D4
def matrix : List (List Nat) := [[194052,19075,109391],[19075,0,497577],[109391,497577,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[4,5,0,1],[1,2,3,4]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D4


namespace M140D5
def matrix : List (List Nat) := [[194052,0,112485],[0,0,495004],[112485,495004,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,5,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D5


namespace M140D6
def matrix : List (List Nat) := [[194052,30078,102387],[30078,0,490272],[102387,490272,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[4,5,0,1],[1,2,3,4]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D6


namespace M140D7
def matrix : List (List Nat) := [[194052,54067,84755],[54067,0,481022],[84755,481022,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[4,5,0,1],[1,2,3,4]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D7


namespace M140D8
def matrix : List (List Nat) := [[194052,81929,81929],[81929,0,463267],[81929,463267,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[4,5,0,1],[1,2,3,4]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D8


namespace M140D9
def matrix : List (List Nat) := [[194052,0,115731],[0,0,420738],[115731,420738,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,5,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D9


namespace M140D10
def matrix : List (List Nat) := [[194052,0,154378],[0,0,351781],[154378,351781,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,5,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D10


namespace M140D11
def matrix : List (List Nat) := [[194052,131750,131750],[131750,0,310794],[131750,310794,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,5,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 4 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 4 [1] l (by decide) hp part
end M140D11


namespace M141D0
def matrix : List (List Nat) := [[194052,0,0,0],[0,0,351781,351781],[0,351781,0,310794],[0,351781,310794,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1,2] [3,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [] [(0,(.split 2 [[1,2],[2,3,4,5,1]] [])),(1,(.split 2 [[1,2],[2,3,4,5,1]] [])),(2,(.split 2 [[1,3],[3,1]] [])),(3,(.split 2 [[1,4],[4,1]] [])),(4,(.split 2 [[5,1],[1,2,3,4,5]] []))])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (3 :: List.replicate 3 0) ++ [1,2]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 3 3 [1,2] l (by decide) hp part
end M141D0


namespace M141D1
def matrix : List (List Nat) := [[194052,131750,131750,131750],[131750,0,310794,310794],[131750,310794,0,310794],[131750,310794,310794,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1,2] [3,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[1,2,3,4,0],[2,3,4,0,1]] [(2,(.split 2 [[1,3,4,5],[3,4,5,1],[5,0,1,3]] [])),(3,(.split 2 [[1,2,3,4],[4,5,0,1]] [])),(4,(.split 2 [[1,2,3,4,5],[3,4,5,1],[5,1,2,3]] []))])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (3 :: List.replicate 3 0) ++ [1,2]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 3 3 [1,2] l (by decide) hp part
end M141D1


namespace M142D0
def matrix : List (List Nat) := [[193932,0,0,0],[0,0,351259,351259],[0,351259,0,310319],[0,351259,310319,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1,2] [3,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [] [(0,(.split 2 [[1,2],[2,3,4,5,1]] [])),(1,(.split 2 [[1,2],[2,3,4,5,1]] [])),(2,(.split 2 [[1,3],[3,1]] [])),(3,(.split 2 [[1,4],[4,1]] [])),(4,(.split 2 [[5,1],[1,2,3,4,5]] []))])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (3 :: List.replicate 3 0) ++ [1,2]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 3 3 [1,2] l (by decide) hp part
end M142D0


namespace M142D1
def matrix : List (List Nat) := [[193932,131399,131399,131399],[131399,0,310319,310319],[131399,310319,0,310319],[131399,310319,310319,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1,2] [3,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[1,2,3,4,0],[2,3,4,0,1]] [(2,(.split 2 [[1,3,4,5],[3,4,5,1],[5,0,1,3]] [])),(3,(.split 2 [[1,2,3,4],[4,5,0,1]] [])),(4,(.split 2 [[1,2,3,4,5],[3,4,5,1],[5,1,2,3]] []))])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (3 :: List.replicate 3 0) ++ [1,2]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 3 3 [1,2] l (by decide) hp part
end M142D1


theorem FourteenOuter (l : List Nat) (h : (List.replicate 6 0).Perm l) :
    ¬ A023393Orders.Good (fun _ _ => 194052) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393Trace.cutOK_sound (path:=[0,1,2,3,4,5])
  decide +kernel


theorem FourteenInner (l : List Nat) (h : (List.replicate 4 0).Perm l) :
    ¬ A023393Orders.Good (fun _ _ => 310794) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393Trace.cutOK_sound (path:=[0,1,2,3])
  decide +kernel

end A023393SmallProjectionWords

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

namespace A023393SmallProjectionWords

namespace M8
def matrix : List (List Nat) := [[252766,247355],[247355,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [] [1,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (1 :: List.replicate 2 0) ++ []).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 1 2 [] l (by decide) hp part
end M8


namespace M10
def matrix : List (List Nat) := [[230088,155118],[155118,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [] [1,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (1 :: List.replicate 3 0) ++ []).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 1 3 [] l (by decide) hp part
end M10


namespace M120
def matrix : List (List Nat) := [[208193,0,187738],[0,0,368240],[187738,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M120


namespace M121
def matrix : List (List Nat) := [[208193,105015,186799],[105015,0,368240],[186799,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[1,2,3,4],[2,3,4,1],[3,4,0,1],[4,0,1,2,3]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M121


namespace M122
def matrix : List (List Nat) := [[208193,109355,182564],[109355,0,368240],[182564,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[1,2,3,4],[2,3,4,1],[3,4,0,1],[4,0,1,2,3]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M122


namespace M123
def matrix : List (List Nat) := [[208193,125489,166482],[125489,0,368240],[166482,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[1,2,3,4],[2,3,4,1],[3,4,0,1],[4,0,1,2,3]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M123


namespace M124
def matrix : List (List Nat) := [[208193,156559,156559],[156559,0,368240],[156559,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem part : A023393Trace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply A023393GapCert.check_sound W 1000000 0 6 _ _ (.split 1 [[1,2,3,4],[2,3,4,1],[3,4,0,1],[4,0,1,2,3]] [])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393Orders.Good W 1000000 l := by
  exact A023393Trace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M124


theorem EightOuter (l : List Nat) (h : (List.replicate 4 0).Perm l) :
    ¬ A023393Orders.Good (fun _ _ => 252766) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393Trace.cutOK_sound (path:=[0,1,2,3])
  decide +kernel


theorem TenOuter (l : List Nat) (h : (List.replicate 5 0).Perm l) :
    ¬ A023393Orders.Good (fun _ _ => 230088) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393Trace.cutOK_sound (path:=[0,1,2,3,4])
  decide +kernel


theorem TwelveOuter (l : List Nat) (h : (List.replicate 5 0).Perm l) :
    ¬ A023393Orders.Good (fun _ _ => 208193) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393Trace.cutOK_sound (path:=[0,1,2,3,4])
  decide +kernel


theorem TwelveInner (l : List Nat) (h : (List.replicate 3 0).Perm l) :
    ¬ A023393Orders.Good (fun _ _ => 368240) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393Trace.cutOK_sound (path:=[0,1,2])
  decide +kernel


end A023393SmallProjectionWords

namespace A023393ProjectionThresholds
open A023393ProjectionSmall A023393M5 A023393Orders A023393Trace A023393SmallProjectionWords
noncomputable section

end
end A023393ProjectionThresholds

namespace A023393ProjectionThresholds
open A023393ProjectionSmall A023393M5 A023393Orders A023393Trace A023393SmallProjectionWords
noncomputable section
theorem M14P0T3 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1072≤r 0 ∧ r 0≤rad 1319) ∧ (rad 1244≤r 1 ∧ r 1≤rad 1688)) : False := by
  have b1_0 : rad 1503≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  let B := fromTables 7 [1072,1503,3332,3332,3332,3332,3332] [1319,1688,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D0.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D0.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T9 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1319≤r 0 ∧ r 0≤rad 1330) ∧ (rad 1482≤r 1 ∧ r 1≤rad 1503)) : False := by
  have b1_0 : rad 1493≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  let B := fromTables 7 [1319,1493,3332,3332,3332,3332,3332] [1330,1503,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D1.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D1.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T13 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1331≤r 0 ∧ r 0≤rad 1333) ∧ (rad 1488≤r 1 ∧ r 1≤rad 1492)) : False := by
  have b1_0 : rad 1491≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  let B := fromTables 7 [1331,1491,3332,3332,3332,3332,3332] [1333,1492,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D2.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D2.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T14 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1333≤r 0 ∧ r 0≤rad 1336) ∧ (rad 1488≤r 1 ∧ r 1≤rad 1492)) : False := by
  let B := fromTables 7 [1333,1488,3332,3332,3332,3332,3332] [1336,1492,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D3.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D3.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨hB.2.1,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T12 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1331≤r 0 ∧ r 0≤rad 1336) ∧ (rad 1482≤r 1 ∧ r 1≤rad 1492)) : False := by
  have b1_0 : rad 1488≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  rcases le_total (r 0) (rad 1333) with hf | hb
  · exact M14P0T13 P hout ⟨⟨hB.1.1,hf⟩,⟨b1_0,hB.2.2⟩⟩
  · exact M14P0T14 P hout ⟨⟨hb,hB.1.2⟩,⟨b1_0,hB.2.2⟩⟩

theorem M14P0T15 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1336≤r 0 ∧ r 0≤rad 1342) ∧ (rad 1482≤r 1 ∧ r 1≤rad 1492)) : False := by
  let B := fromTables 7 [1336,1482,3332,3332,3332,3332,3332] [1342,1492,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D4.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D4.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨hB.2.1,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T11 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1330≤r 0 ∧ r 0≤rad 1342) ∧ (rad 1482≤r 1 ∧ r 1≤rad 1492)) : False := by
  have b0_0 : rad 1331≤r 0 := pair_lowers P (i:=0) (j:=1) (by decide) (hB.2.2) (by norm_num [rad])
  rcases le_total (r 0) (rad 1336) with hf | hb
  · exact M14P0T12 P hout ⟨⟨b0_0,hf⟩,⟨hB.2.1,hB.2.2⟩⟩
  · exact M14P0T15 P hout ⟨⟨hb,hB.1.2⟩,⟨hB.2.1,hB.2.2⟩⟩

theorem M14P0T16 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1330≤r 0 ∧ r 0≤rad 1342) ∧ (rad 1492≤r 1 ∧ r 1≤rad 1503)) : False := by
  let B := fromTables 7 [1330,1492,3332,3332,3332,3332,3332] [1342,1503,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D5.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D5.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨hB.2.1,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T10 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1330≤r 0 ∧ r 0≤rad 1342) ∧ (rad 1482≤r 1 ∧ r 1≤rad 1503)) : False := by
  rcases le_total (r 1) (rad 1492) with hf | hb
  · exact M14P0T11 P hout ⟨⟨hB.1.1,hB.1.2⟩,⟨hB.2.1,hf⟩⟩
  · exact M14P0T16 P hout ⟨⟨hB.1.1,hB.1.2⟩,⟨hb,hB.2.2⟩⟩

theorem M14P0T8 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1319≤r 0 ∧ r 0≤rad 1342) ∧ (rad 1461≤r 1 ∧ r 1≤rad 1503)) : False := by
  have b1_0 : rad 1482≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  rcases le_total (r 0) (rad 1330) with hf | hb
  · exact M14P0T9 P hout ⟨⟨hB.1.1,hf⟩,⟨b1_0,hB.2.2⟩⟩
  · exact M14P0T10 P hout ⟨⟨hb,hB.1.2⟩,⟨b1_0,hB.2.2⟩⟩

theorem M14P0T17 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1342≤r 0 ∧ r 0≤rad 1365) ∧ (rad 1461≤r 1 ∧ r 1≤rad 1503)) : False := by
  let B := fromTables 7 [1342,1461,3332,3332,3332,3332,3332] [1365,1503,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D6.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D6.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨hB.2.1,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T7 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1319≤r 0 ∧ r 0≤rad 1365) ∧ (rad 1417≤r 1 ∧ r 1≤rad 1503)) : False := by
  have b1_0 : rad 1461≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  rcases le_total (r 0) (rad 1342) with hf | hb
  · exact M14P0T8 P hout ⟨⟨hB.1.1,hf⟩,⟨b1_0,hB.2.2⟩⟩
  · exact M14P0T17 P hout ⟨⟨hb,hB.1.2⟩,⟨b1_0,hB.2.2⟩⟩

theorem M14P0T18 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1365≤r 0 ∧ r 0≤rad 1411) ∧ (rad 1417≤r 1 ∧ r 1≤rad 1503)) : False := by
  let B := fromTables 7 [1365,1417,3332,3332,3332,3332,3332] [1411,1503,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D7.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D7.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨hB.2.1,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T6 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1319≤r 0 ∧ r 0≤rad 1411) ∧ (rad 1319≤r 1 ∧ r 1≤rad 1503)) : False := by
  have b1_0 : rad 1417≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  rcases le_total (r 0) (rad 1365) with hf | hb
  · exact M14P0T7 P hout ⟨⟨hB.1.1,hf⟩,⟨b1_0,hB.2.2⟩⟩
  · exact M14P0T18 P hout ⟨⟨hb,hB.1.2⟩,⟨b1_0,hB.2.2⟩⟩

theorem M14P0T19 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1411≤r 0 ∧ r 0≤rad 1503) ∧ (rad 1319≤r 1 ∧ r 1≤rad 1503)) : False := by
  have b1_0 : rad 1411≤r 1 := (hB.1.1).trans (P.ru (by decide))
  let B := fromTables 7 [1411,1411,3332,3332,3332,3332,3332] [1503,1503,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D8.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D8.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T5 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1319≤r 0 ∧ r 0≤rad 1566) ∧ (rad 1319≤r 1 ∧ r 1≤rad 1503)) : False := by
  have b0_0 : r 0≤rad 1503 := (P.ru (by decide)).trans (hB.2.2)
  rcases le_total (r 0) (rad 1411) with hf | hb
  · exact M14P0T6 P hout ⟨⟨hB.1.1,hf⟩,⟨hB.2.1,hB.2.2⟩⟩
  · exact M14P0T19 P hout ⟨⟨hb,b0_0⟩,⟨hB.2.1,hB.2.2⟩⟩

theorem M14P0T20 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1319≤r 0 ∧ r 0≤rad 1566) ∧ (rad 1503≤r 1 ∧ r 1≤rad 1688)) : False := by
  let B := fromTables 7 [1319,1503,3332,3332,3332,3332,3332] [1566,1688,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D9.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D9.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨hB.2.1,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T4 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1319≤r 0 ∧ r 0≤rad 1566) ∧ (rad 1244≤r 1 ∧ r 1≤rad 1688)) : False := by
  have b1_0 : rad 1319≤r 1 := (hB.1.1).trans (P.ru (by decide))
  rcases le_total (r 1) (rad 1503) with hf | hb
  · exact M14P0T5 P hout ⟨⟨hB.1.1,hB.1.2⟩,⟨b1_0,hf⟩⟩
  · exact M14P0T20 P hout ⟨⟨hB.1.1,hB.1.2⟩,⟨hb,hB.2.2⟩⟩

theorem M14P0T2 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1000≤r 0 ∧ r 0≤rad 1566) ∧ (rad 1244≤r 1 ∧ r 1≤rad 1688)) : False := by
  have b0_0 : rad 1072≤r 0 := pair_lowers P (i:=0) (j:=1) (by decide) (hB.2.2) (by norm_num [rad])
  rcases le_total (r 0) (rad 1319) with hf | hb
  · exact M14P0T3 P hout ⟨⟨b0_0,hf⟩,⟨hB.2.1,hB.2.2⟩⟩
  · exact M14P0T4 P hout ⟨⟨hb,hB.1.2⟩,⟨hB.2.1,hB.2.2⟩⟩

theorem M14P0T21 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1000≤r 0 ∧ r 0≤rad 1566) ∧ (rad 1688≤r 1 ∧ r 1≤rad 2132)) : False := by
  let B := fromTables 7 [1000,1688,3332,3332,3332,3332,3332] [1566,2132,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D10.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D10.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨hB.2.1,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T1 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1000≤r 0 ∧ r 0≤rad 1566) ∧ (rad 1000≤r 1 ∧ r 1≤rad 2132)) : False := by
  have b1_0 : rad 1244≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  rcases le_total (r 1) (rad 1688) with hf | hb
  · exact M14P0T2 P hout ⟨⟨hB.1.1,hB.1.2⟩,⟨b1_0,hf⟩⟩
  · exact M14P0T21 P hout ⟨⟨hB.1.1,hB.1.2⟩,⟨hb,hB.2.2⟩⟩

theorem M14P0T22 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1566≤r 0 ∧ r 0≤rad 2132) ∧ (rad 1000≤r 1 ∧ r 1≤rad 2132)) : False := by
  have b1_0 : rad 1566≤r 1 := (hB.1.1).trans (P.ru (by decide))
  let B := fromTables 7 [1566,1566,3332,3332,3332,3332,3332] [2132,2132,3332,3332,3332,3332,3332] [1,2,0,0,0,0,0] M140D11.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M140D11.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.2⟩
    · change rad 3332≤r 2 ∧ r 2≤rad 3332
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P0T0 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1000≤r 0 ∧ r 0≤rad 2132) ∧ (rad 1000≤r 1 ∧ r 1≤rad 2132)) : False := by
  rcases le_total (r 0) (rad 1566) with hf | hb
  · exact M14P0T1 P hout ⟨⟨hB.1.1,hf⟩,⟨hB.2.1,hB.2.2⟩⟩
  · exact M14P0T22 P hout ⟨⟨hb,hB.1.2⟩,⟨hB.2.1,hB.2.2⟩⟩

theorem M14P1T1 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (3:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1000≤r 0 ∧ r 0≤rad 1566) ∧ (rad 1000≤r 1 ∧ r 1≤rad 2132) ∧ (rad 1000≤r 2 ∧ r 2≤rad 2132)) : False := by
  have b1_0 : rad 1244≤r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  have b2_1 : rad 1244≤r 2 := (b1_0).trans (P.ru (by decide))
  let B := fromTables 7 [1000,1244,1244,3332,3332,3332,3332] [1566,2132,2132,3332,3332,3332,3332] [1,2,3,0,0,0,0] M141D0.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(3::List.replicate 3 0)++[1,2]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M141D0.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.1.2⟩
    · exact ⟨b2_1,hB.2.2.2⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P1T2 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (3:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1566≤r 0 ∧ r 0≤rad 2132) ∧ (rad 1000≤r 1 ∧ r 1≤rad 2132) ∧ (rad 1000≤r 2 ∧ r 2≤rad 2132)) : False := by
  have b1_0 : rad 1566≤r 1 := (hB.1.1).trans (P.ru (by decide))
  have b2_1 : rad 1566≤r 2 := (b1_0).trans (P.ru (by decide))
  let B := fromTables 7 [1566,1566,1566,3332,3332,3332,3332] [2132,2132,2132,3332,3332,3332,3332] [1,2,3,0,0,0,0] M141D1.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(3::List.replicate 3 0)++[1,2]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M141D1.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.1.2⟩
    · exact ⟨b2_1,hB.2.2.2⟩
    · change rad 3332≤r 3 ∧ r 3≤rad 3332
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 4 ∧ r 4≤rad 3332
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 5 ∧ r 5≤rad 3332
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3332≤r 6 ∧ r 6≤rad 3332
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem M14P1T0 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (3:Fin 7) ≤ i → r i=rad 3332) (hB : (rad 1000≤r 0 ∧ r 0≤rad 2132) ∧ (rad 1000≤r 1 ∧ r 1≤rad 2132) ∧ (rad 1000≤r 2 ∧ r 2≤rad 2132)) : False := by
  rcases le_total (r 0) (rad 1566) with hf | hb
  · exact M14P1T1 P hout ⟨⟨hB.1.1,hf⟩,⟨hB.2.1.1,hB.2.1.2⟩,⟨hB.2.2.1,hB.2.2.2⟩⟩
  · exact M14P1T2 P hout ⟨⟨hb,hB.1.2⟩,⟨hB.2.1.1,hB.2.1.2⟩,⟨hB.2.2.1,hB.2.2.2⟩⟩

theorem no14 {r θ : Fin 7→ℝ} (P : Rays r θ) (hr : ∀ i,r i≤rad 3332) : False := by
  let q : Fin 7→ℝ := sat (rad 2132) (rad 3332) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 7) : q i≤rad 3332 := sat_upper (J:=rad 2132) (hr i)
  have h1 : q 1≠rad 3332 := by
    intro hh
    let f := offset 6 7 1 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 6 7 1 (by decide)) Q
    apply uniform_block (n:=6) (L:=3332) (H:=3332) (d:=194052) ?_ FourteenOuter HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : (1:Fin 7)≤f i := by change 1≤1+i.val; omega
      have hq : q (f i)=rad 3332 := by
        refine le_antisymm (hV (f i)) ?_
        rw [←hh]
        exact Q.ru hi
      change rad 3332≤q (f i) ∧ q (f i)≤rad 3332
      rw [hq]
      exact ⟨le_rfl,le_rfl⟩
  have h3 : q 3=rad 3332 := by
    by_contra h
    let f := offset 4 7 0 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 4 7 0 (by decide)) Q
    have h3J : q 3<rad 2132 := sat_nonouter (J:=rad 2132) (V:=rad 3332) (x:=r 3) h
    apply uniform_block (n:=4) (L:=1000) (H:=2132) (d:=310794) ?_ FourteenInner HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : f i≤(3:Fin 7) := by change 0+i.val≤3; have h0 := i.isLt; omega
      exact ⟨(by norm_num [rad] : rad 1000≤1).trans (Q.unit (f i)),(Q.ru hi).trans h3J.le⟩
  have l0 (i : Fin 7) : rad 1000≤q i := (by norm_num [rad] : rad 1000≤1).trans (Q.unit i)
  have h1U : q 1≤rad 2132 := (sat_nonouter (J:=rad 2132) (V:=rad 3332) (x:=r 1) h1).le
  have h0U : q 0≤rad 2132 := (Q.ru (by decide : (0:Fin 7)≤1)).trans h1U
  by_cases h2 : q 2=rad 3332
  · have he (i : Fin 7) (hi : (2:Fin 7) ≤ i) : q i=rad 3332 := by
      refine le_antisymm (hV i) ?_
      rw [←h2]
      exact Q.ru hi
    exact M14P0T0 Q he ⟨⟨l0 0,h0U⟩,⟨l0 1,h1U⟩⟩
  · have he (i : Fin 7) (hi : (3:Fin 7) ≤ i) : q i=rad 3332 := by
      refine le_antisymm (hV i) ?_
      rw [←h3]
      exact Q.ru hi
    have h2U : q 2≤rad 2132 := (sat_nonouter (J:=rad 2132) (V:=rad 3332) (x:=r 2) h2).le
    exact M14P1T0 Q he ⟨⟨l0 0,h0U⟩,⟨l0 1,h1U⟩,⟨l0 2,h2U⟩⟩

#print axioms A023393ProjectionThresholds.no14
end
end A023393ProjectionThresholds
namespace A023393ProjectionThresholds
open A023393ProjectionSmall A023393M5 A023393Orders A023393Trace A023393SmallProjectionWords
noncomputable section

theorem no8 {r θ : Fin 4→ℝ} (P : Rays r θ) (hr : ∀ i,r i≤rad 2586) : False := by
  let q : Fin 4→ℝ := sat (rad 1040) (rad 2586) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 4) : q i≤rad 2586 := sat_upper (J:=rad 1040) (hr i)
  have h0 : q 0≠rad 2586 := by
    intro hzero
    have hout (i : Fin 4) : q i=rad 2586 := by
      refine le_antisymm (hV i) ?_
      rw [← hzero]
      exact Q.ru (Fin.zero_le _)
    apply uniform_block (n:=4) (L:=2586) (H:=2586) (d:=252766) ?_ EightOuter Q ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i; rw [hout i]
      exact ⟨le_rfl,le_rfl⟩
  have h1 : q 1=rad 2586 := by
    by_contra h
    exact two_small_absurd Q (i:=0) (j:=1) (by decide) (sat_nonouter h0).le (sat_nonouter h).le
      (by norm_num [rad])
  have hO (i : Fin 4) (hi : (1:Fin 4) ≤ i) : q i=rad 2586 := by
    refine le_antisymm (hV i) ?_
    rw [← h1]
    exact Q.ru hi
  let B := fromTables 4 [1000,2586,2586,2586] [1040,2586,2586,2586] [1,0,0,0] M8.WN
  apply chart_excludes B ?_ ?_ Q ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    exact M8.no_order l ((by decide : (0::(1::List.replicate 2 0)++[]).Perm (List.ofFn B.tag)).trans hp)
  · intro i
    fin_cases i
    · exact ⟨(by norm_num [rad] : rad 1000≤1).trans (Q.unit 0),(sat_nonouter h0).le⟩
    · change rad 2586≤q 1 ∧ q 1≤rad 2586
      rw [hO 1 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2586≤q 2 ∧ q 2≤rad 2586
      rw [hO 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2586≤q 3 ∧ q 3≤rad 2586
      rw [hO 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩


theorem no10 {r θ : Fin 5→ℝ} (P : Rays r θ) (hr : ∀ i,r i≤rad 2828) : False := by
  let q : Fin 5→ℝ := sat (rad 1414) (rad 2828) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 5) : q i≤rad 2828 := sat_upper (J:=rad 1414) (hr i)
  have h0 : q 0≠rad 2828 := by
    intro hzero
    have hout (i : Fin 5) : q i=rad 2828 := by
      refine le_antisymm (hV i) ?_
      rw [← hzero]
      exact Q.ru (Fin.zero_le _)
    apply uniform_block (n:=5) (L:=2828) (H:=2828) (d:=230088) ?_ TenOuter Q ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i; rw [hout i]
      exact ⟨le_rfl,le_rfl⟩
  have h1 : q 1=rad 2828 := by
    by_contra h
    exact two_small_absurd Q (i:=0) (j:=1) (by decide) (sat_nonouter h0).le (sat_nonouter h).le
      (by norm_num [rad])
  have hO (i : Fin 5) (hi : (1:Fin 5) ≤ i) : q i=rad 2828 := by
    refine le_antisymm (hV i) ?_
    rw [← h1]
    exact Q.ru hi
  let B := fromTables 5 [1000,2828,2828,2828,2828] [1414,2828,2828,2828,2828] [1,0,0,0,0] M10.WN
  apply chart_excludes B ?_ ?_ Q ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    exact M10.no_order l ((by decide : (0::(1::List.replicate 3 0)++[]).Perm (List.ofFn B.tag)).trans hp)
  · intro i
    fin_cases i
    · exact ⟨(by norm_num [rad] : rad 1000≤1).trans (Q.unit 0),(sat_nonouter h0).le⟩
    · change rad 2828≤q 1 ∧ q 1≤rad 2828
      rw [hO 1 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2828≤q 2 ∧ q 2≤rad 2828
      rw [hO 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2828≤q 3 ∧ q 3≤rad 2828
      rw [hO 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2828≤q 4 ∧ q 4≤rad 2828
      rw [hO 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem finish12_0 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1000≤r 0) (h0H : r 0≤rad 1218)
    (h1L : rad 1586≤r 1) (h1H : r 1≤rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1000,1586,3113,3113,3113,3113] [1218,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M120.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M120.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113≤r 2 ∧ r 2≤rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 3 ∧ r 3≤rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 4 ∧ r 4≤rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 5 ∧ r 5≤rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩


theorem finish12_1 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1218≤r 0) (h0H : r 0≤rad 1228)
    (h1L : rad 1578≤r 1) (h1H : r 1≤rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1218,1578,3113,3113,3113,3113] [1228,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M121.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M121.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113≤r 2 ∧ r 2≤rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 3 ∧ r 3≤rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 4 ∧ r 4≤rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 5 ∧ r 5≤rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩


theorem finish12_2 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1228≤r 0) (h0H : r 0≤rad 1271)
    (h1L : rad 1544≤r 1) (h1H : r 1≤rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1228,1544,3113,3113,3113,3113] [1271,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M122.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M122.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113≤r 2 ∧ r 2≤rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 3 ∧ r 3≤rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 4 ∧ r 4≤rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 5 ∧ r 5≤rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩


theorem finish12_3 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1271≤r 0) (h0H : r 0≤rad 1388)
    (h1L : rad 1439≤r 1) (h1H : r 1≤rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1271,1439,3113,3113,3113,3113] [1388,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M123.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M123.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113≤r 2 ∧ r 2≤rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 3 ∧ r 3≤rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 4 ∧ r 4≤rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 5 ∧ r 5≤rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩


theorem finish12_4 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1388≤r 0) (h0H : r 0≤rad 1829)
    (h1L : rad 1388≤r 1) (h1H : r 1≤rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1388,1388,3113,3113,3113,3113] [1829,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M124.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M124.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113≤r 2 ∧ r 2≤rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 3 ∧ r 3≤rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 4 ∧ r 4≤rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113≤r 5 ∧ r 5≤rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem no12 {r θ : Fin 6→ℝ} (P : Rays r θ) (hr : ∀ i,r i≤rad 3113) : False := by
  let q : Fin 6→ℝ := sat (rad 1829) (rad 3113) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 6) : q i≤rad 3113 := sat_upper (J:=rad 1829) (hr i)
  have h1 : q 1≠rad 3113 := by
    intro hh
    let f := offset 5 6 1 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 5 6 1 (by decide)) Q
    apply uniform_block (n:=5) (L:=3113) (H:=3113) (d:=208193) ?_ TwelveOuter HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : (1:Fin 6)≤f i := by
        change 1≤1+i.val
        omega
      have hq : q (f i)=rad 3113 := by
        refine le_antisymm (hV (f i)) ?_
        rw [←hh]
        exact Q.ru hi
      change rad 3113≤q (f i) ∧ q (f i)≤rad 3113
      rw [hq]
      exact ⟨le_rfl,le_rfl⟩
  have h2 : q 2=rad 3113 := by
    by_contra h
    let f := offset 3 6 0 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 3 6 0 (by decide)) Q
    have h2J : q 2<rad 1829 := sat_nonouter (J:=rad 1829) (V:=rad 3113) (x:=r 2) h
    apply uniform_block (n:=3) (L:=1000) (H:=1829) (d:=368240) ?_ TwelveInner HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : f i≤(2:Fin 6) := by
        change 0+i.val≤2
        have h := i.isLt
        omega
      exact ⟨(by norm_num [rad] : rad 1000≤1).trans (Q.unit (f i)),
        (Q.ru hi).trans h2J.le⟩
  have he (i : Fin 6) (hi : (2:Fin 6) ≤ i) : q i=rad 3113 := by
    refine le_antisymm (hV i) ?_
    rw [←h2]
    exact Q.ru hi
  have h0L : rad 1000≤q 0 := (by norm_num [rad] : rad 1000≤1).trans (Q.unit 0)
  have h1U : q 1≤rad 1829 := (sat_nonouter (J:=rad 1829) (V:=rad 3113) (x:=r 1) h1).le
  have h0U : q 0≤rad 1829 := (Q.ru (by decide : (0:Fin 6)≤1)).trans h1U
  by_cases A : q 0≤rad 1218
  · exact finish12_0 Q h0L A (pair_lowers Q (i:=1) (j:=0) (by decide) A (by norm_num [rad])) h1U he
  · have A' : rad 1218≤q 0 := (lt_of_not_ge A).le
    by_cases B : q 0≤rad 1228
    · exact finish12_1 Q A' B (pair_lowers Q (i:=1) (j:=0) (by decide) B (by norm_num [rad])) h1U he
    · have B' : rad 1228≤q 0 := (lt_of_not_ge B).le
      by_cases C : q 0≤rad 1271
      · exact finish12_2 Q B' C (pair_lowers Q (i:=1) (j:=0) (by decide) C (by norm_num [rad])) h1U he
      · have C' : rad 1271≤q 0 := (lt_of_not_ge C).le
        by_cases E : q 0≤rad 1388
        · exact finish12_3 Q C' E (pair_lowers Q (i:=1) (j:=0) (by decide) E (by norm_num [rad])) h1U he
        · have E' : rad 1388≤q 0 := (lt_of_not_ge E).le
          exact finish12_4 Q E' h0U (E'.trans (Q.ru (by decide : (0:Fin 6)≤1))) h1U he

#print axioms A023393ProjectionThresholds.no8
#print axioms A023393ProjectionThresholds.no10
#print axioms A023393ProjectionThresholds.no12
end
end A023393ProjectionThresholds


namespace A023393LowSeven
open scoped BigOperators
open A023393ProjectionSmall A023393M5 A023393Orders A023393Trace
open A023393SmallProjectionWords A023393ProjectionThresholds
noncomputable section

theorem lt_turn_rotate {n : Nat} (q t : Fin n → ℝ) {K : ℝ} (hn : 2 ≤ n)
    (h : ∀ i j, i.val ≠ j.val →
      q i + q j - (if j.val < i.val then K else 0) ≤ t j - t i) :
    2*(∑ i, q i) ≤ K := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
  let e : Equiv.Perm (Fin (m+2)) := finRotate (m+2)
  have hlast (i : Fin (m+2)) : ((e i).val < i.val) ↔ i=Fin.last (m+1) := by
    by_cases hi : i=Fin.last (m+1)
    · subst i
      change ((finRotate (m+2) (Fin.last (m+1))).val < (Fin.last (m+1)).val) ↔ _
      rw [finRotate_last]
      simp
    · have hg := lt_finRotate_iff_ne_last i |>.mpr hi
      have he : i.val < (e i).val := hg
      simp only [hi, iff_false]
      exact not_lt_of_ge he.le
  have hne (i : Fin (m+2)) : i.val ≠ (e i).val := by
    by_cases hi : i=Fin.last (m+1)
    · have he := (hlast i).mpr hi
      exact (ne_of_gt he)
    · have hg := lt_finRotate_iff_ne_last i |>.mpr hi
      exact ne_of_lt (show i.val < (e i).val from hg)
  have hw : (∑ i : Fin (m+2), if (e i).val < i.val then K else 0) = K := by
    simp [hlast]
  have hQ : (∑ i, q (e i)) = ∑ i, q i := Equiv.sum_comp e q
  have hT : (∑ i, t (e i)) = ∑ i, t i := Equiv.sum_comp e t
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i (e i) (hne i))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hw,hQ,hT,sub_self] at hs
  linarith only [hs]

def charges (q : Nat → Nat) : Nat → Nat → Nat := fun x y => q x + q y

theorem charge_chart {n : Nat} (B : Chart n) (q : Nat → Nat)
    (hW : B.W = charges q) (hB : MatrixOK B) (hn : 2 ≤ n)
    (hQ : 1000000 < 2*(∑ i, q (B.tag i)))
    {r θ : Fin n→ℝ} (P : Rays r θ) (hR : In B r) : False := by
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration θ n (Fintype.card_fin _)
  let Q (i : Fin n) : ℝ := (q (B.tag (e i)) : ℝ)*Real.pi/1000000
  have hg (i j : Fin n) (h : i < j) :
      Q i+Q j ≤ θ (e j)-θ (e i) ∧ θ (e j)-θ (e i) ≤ Real.pi-(Q i+Q j) := by
    have hne : e i ≠ e j := fun h' => (ne_of_lt h) (e.injective h')
    have hd : 0 ≤ θ (e j)-θ (e i) ∧ θ (e j)-θ (e i) ≤ Real.pi :=
      ⟨sub_nonneg.mpr (he h.le),by linarith only [(P.angle (e i)).1,(P.angle (e j)).2]⟩
    have H := gapAny B hB P hR (e i) (e j) hne hd (P.pair _ _ hne)
    rw [hW] at H
    dsimp only [charges] at H
    have hEq : ((((q (B.tag (e i)) + q (B.tag (e j))) : Nat) : ℝ) * Real.pi / 1000000)
        = Q i + Q j := by
      change ((q (B.tag (e i)) + q (B.tag (e j)) : Nat) : ℝ) * Real.pi / 1000000 =
        (q (B.tag (e i)) : ℝ) * Real.pi / 1000000 + (q (B.tag (e j)) : ℝ) * Real.pi / 1000000
      rw [Nat.cast_add]
      ring
    simpa only [hEq] using H
  have hturn := lt_turn_rotate Q (θ ∘ e) hn (K:=Real.pi) (by
    intro i j hi
    rcases lt_or_gt_of_ne hi with h | h
    · have hij : i < j := h
      simpa only [if_neg (not_lt_of_ge h.le),sub_zero,Function.comp_apply] using (hg i j hij).1
    · have hij : j < i := h
      simp only [if_pos h,Function.comp_apply]
      linarith only [(hg j i hij).2])
  have sumQ : (∑ i, Q i) = ((∑ i, q (B.tag i)) : ℝ)*Real.pi/1000000 := by
    calc
      (∑ i, Q i) = (∑ i : Fin n, (q (B.tag (e i)) : ℝ))*(Real.pi/1000000) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        change (q (B.tag (e i)) : ℝ)*Real.pi/1000000 =
          (q (B.tag (e i)) : ℝ)*(Real.pi/1000000)
        ring
      _ = _ := by
        rw [Equiv.sum_comp e (fun i => (q (B.tag i) : ℝ))]
        ring
  rw [sumQ] at hturn
  have hQ' : (1000000:ℝ) < 2*((∑ i, q (B.tag i)) : ℝ) := by exact_mod_cast hQ
  have hmul := mul_lt_mul_of_pos_right hQ' Real.pi_pos
  nlinarith only [hturn,hmul]

def outerFiveFirst : A023393GapCert.Node :=
  .split 1 [[1,2,3,0],[2,3,0,1],[3,4,0,1],[4,5,0,1],[1,2,3,4]] []

def outerFiveMatrix (u v w : Nat) (i j : Nat) : Nat :=
  (([[193932,u,v],[u,0,w],[v,w,0]] : List (List Nat)).getD i []).getD j 0

def outerFiveBox (a b A B u v w : Nat) : Chart 7 :=
  fromTables 7 (a::b::List.replicate 5 3334) (A::B::List.replicate 5 3334)
    [1,2,0,0,0,0,0] (outerFiveMatrix u v w)

theorem five_box {a b A B u v w : Nat}
    (hB : MatrixOK (outerFiveBox a b A B u v w))
    (hC : A023393GapCert.check (fun x y => (outerFiveMatrix u v w x y:ℤ)) 1000000 0
      3 [2,0,0,0,0] [1] outerFiveFirst = true)
    {r θ : Fin 7 → ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3334)
    (ha : rad a ≤ r 0 ∧ r 0 ≤ rad A) (hb : rad b ≤ r 1 ∧ r 1 ≤ rad B) : False := by
  let X := outerFiveBox a b A B u v w
  refine chart_excludes X hB ?_ P ?_
  · intro l hp
    have ht : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn X.tag) := by
      change (0::(2::List.replicate 4 0)++[1]).Perm [1,2,0,0,0,0,0]
      decide
    have hc := A023393GapCert.check_sound
      (fun x y => (outerFiveMatrix u v w x y:ℤ)) 1000000 0 3 [2,0,0,0,0] [1]
      outerFiveFirst hC
    exact anchored_outer_seed _ 1000000 0 2 4 [1] l (by decide) (ht.trans hp) hc
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · change rad 3334 ≤ r 2 ∧ r 2 ≤ rad 3334
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 3 ∧ r 3 ≤ rad 3334
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 4 ∧ r 4 ≤ rad 3334
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 5 ∧ r 5 ≤ rad 3334
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 6 ∧ r 6 ≤ rad 3334
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem five_projected_lower {r θ : Fin 7 → ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (2:Fin 7) ≤ i → r i=rad 3334) : rad 1489 < r 1 := by
  by_contra! h1
  have hu : r 0 ≤ rad 1489 := (P.ru (by decide : (0:Fin 7) ≤ 1)).trans h1
  have h0 : rad 1335 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) h1 (by norm_num [rad])
  have hB : rad 1414 ≤ r 1 := by
    by_contra! hN
    exact two_small_absurd P (i:=0) (j:=1) (by decide)
      ((P.ru (by decide : (0:Fin 7) ≤ 1)).trans hN.le) hN.le (by norm_num [rad])
  by_cases hA : r 0 ≤ rad 1344
  · have hb : rad 1481 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) hA (by norm_num [rad])
    exact five_box (a:=1335) (b:=1481) (A:=1344) (B:=1489) (u:=9540) (v:=108328) (w:=497859)
      (by unfold MatrixOK outerFiveBox; decide +kernel) (by decide +kernel) P hout ⟨h0,hA⟩ ⟨hb,h1⟩
  by_cases hA' : r 0 ≤ rad 1354
  · have hb : rad 1471 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) hA' (by norm_num [rad])
    exact five_box (a:=1344) (b:=1471) (A:=1354) (B:=1489) (u:=30046) (v:=105039) (w:=495752)
      (by unfold MatrixOK outerFiveBox; decide +kernel) (by decide +kernel) P hout
      ⟨(lt_of_not_ge hA).le,hA'⟩ ⟨hb,h1⟩
  by_cases hA'' : r 0 ≤ rad 1373
  · have hb : rad 1454 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) hA'' (by norm_num [rad])
    exact five_box (a:=1354) (b:=1454) (A:=1373) (B:=1489) (u:=42298) (v:=99046) (w:=491789)
      (by unfold MatrixOK outerFiveBox; decide +kernel) (by decide +kernel) P hout
      ⟨(lt_of_not_ge hA').le,hA''⟩ ⟨hb,h1⟩
  by_cases hA''' : r 0 ≤ rad 1412
  · have hb : rad 1416 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) hA''' (by norm_num [rad])
    exact five_box (a:=1373) (b:=1416) (A:=1412) (B:=1489) (u:=58556) (v:=83273) (w:=483811)
      (by unfold MatrixOK outerFiveBox; decide +kernel) (by decide +kernel) P hout
      ⟨(lt_of_not_ge hA'').le,hA'''⟩ ⟨hb,h1⟩
  exact five_box (a:=1412) (b:=1414) (A:=1489) (B:=1489) (u:=81363) (v:=82325) (w:=468607)
    (by unfold MatrixOK outerFiveBox; decide +kernel) (by decide +kernel) P hout
    ⟨(lt_of_not_ge hA''').le,hu⟩ ⟨hB,h1⟩

theorem FourteenOuter334 (l : List Nat) (h : (List.replicate 6 0).Perm l) :
    ¬ Good (fun _ _ => 193932) 1000000 l := by
  rw [← List.replicate_perm.mp h]
  apply cutOK_sound (path:=[0,1,2,3,4,5])
  decide +kernel

theorem FourteenInner334 (l : List Nat) (h : (List.replicate 4 0).Perm l) :
    ¬ Good (fun _ _ => 310319) 1000000 l := by
  rw [← List.replicate_perm.mp h]
  apply cutOK_sound (path:=[0,1,2,3])
  decide +kernel

theorem Three334T1 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (3:Fin 7) ≤ i → r i=rad 3334) (hB : (rad 1000 ≤ r 0 ∧ r 0 ≤ rad 1567) ∧ (rad 1000 ≤ r 1 ∧ r 1 ≤ rad 2135) ∧ (rad 1000 ≤ r 2 ∧ r 2 ≤ rad 2135)) : False := by
  have b1_0 : rad 1242 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) (hB.1.2) (by norm_num [rad])
  have b2_1 : rad 1242 ≤ r 2 := (b1_0).trans (P.ru (by decide))
  let B := fromTables 7 [1000,1242,1242,3334,3334,3334,3334] [1567,2135,2135,3334,3334,3334,3334] [1,2,3,0,0,0,0] M142D0.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(3::List.replicate 3 0)++[1,2]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M142D0.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.1.2⟩
    · exact ⟨b2_1,hB.2.2.2⟩
    · change rad 3334 ≤ r 3 ∧ r 3 ≤ rad 3334
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 4 ∧ r 4 ≤ rad 3334
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 5 ∧ r 5 ≤ rad 3334
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 6 ∧ r 6 ≤ rad 3334
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem Three334T2 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (3:Fin 7) ≤ i → r i=rad 3334) (hB : (rad 1567 ≤ r 0 ∧ r 0 ≤ rad 2135) ∧ (rad 1000 ≤ r 1 ∧ r 1 ≤ rad 2135) ∧ (rad 1000 ≤ r 2 ∧ r 2 ≤ rad 2135)) : False := by
  have b1_0 : rad 1567 ≤ r 1 := (hB.1.1).trans (P.ru (by decide))
  have b2_1 : rad 1567 ≤ r 2 := (b1_0).trans (P.ru (by decide))
  let B := fromTables 7 [1567,1567,1567,3334,3334,3334,3334] [2135,2135,2135,3334,3334,3334,3334] [1,2,3,0,0,0,0] M142D1.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(3::List.replicate 3 0)++[1,2]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M142D1.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨hB.1.1,hB.1.2⟩
    · exact ⟨b1_0,hB.2.1.2⟩
    · exact ⟨b2_1,hB.2.2.2⟩
    · change rad 3334 ≤ r 3 ∧ r 3 ≤ rad 3334
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 4 ∧ r 4 ≤ rad 3334
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 5 ∧ r 5 ≤ rad 3334
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3334 ≤ r 6 ∧ r 6 ≤ rad 3334
      rw [hout 6 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem Three334T0 {r θ : Fin 7→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 7, (3:Fin 7) ≤ i → r i=rad 3334) (hB : (rad 1000 ≤ r 0 ∧ r 0 ≤ rad 2135) ∧ (rad 1000 ≤ r 1 ∧ r 1 ≤ rad 2135) ∧ (rad 1000 ≤ r 2 ∧ r 2 ≤ rad 2135)) : False := by
  rcases le_total (r 0) (rad 1567) with hf | hb
  · exact Three334T1 P hout ⟨⟨hB.1.1,hf⟩,⟨hB.2.1.1,hB.2.1.2⟩,⟨hB.2.2.1,hB.2.2.2⟩⟩
  · exact Three334T2 P hout ⟨⟨hb,hB.1.2⟩,⟨hB.2.1.1,hB.2.1.2⟩,⟨hB.2.2.1,hB.2.2.2⟩⟩

theorem projection_334 {r θ : Fin 7→ℝ} (P : Rays r θ) (hr : ∀ i,r i ≤ rad 3334) :
    rad 1489 < r 1 ∧ r 1 ≤ rad 2135 ∧ rad 2135 ≤ r 2 := by
  let q : Fin 7→ℝ := sat (rad 2135) (rad 3334) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 7) : q i ≤ rad 3334 := sat_upper (J:=rad 2135) (hr i)
  have h1 : q 1 ≠ rad 3334 := by
    intro hh
    let f := offset 6 7 1 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 6 7 1 (by decide)) Q
    apply uniform_block (n:=6) (L:=3334) (H:=3334) (d:=193932) ?_ FourteenOuter334 HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : (1:Fin 7) ≤ f i := by change 1 ≤ 1+i.val; omega
      have hq : q (f i)=rad 3334 := by
        refine le_antisymm (hV (f i)) ?_
        rw [←hh]
        exact Q.ru hi
      change rad 3334 ≤ q (f i) ∧ q (f i) ≤ rad 3334
      rw [hq]
      exact ⟨le_rfl,le_rfl⟩
  have h3 : q 3=rad 3334 := by
    by_contra h
    let f := offset 4 7 0 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 4 7 0 (by decide)) Q
    have h3J : q 3 < rad 2135 := sat_nonouter (J:=rad 2135) (V:=rad 3334) (x:=r 3) h
    apply uniform_block (n:=4) (L:=1000) (H:=2135) (d:=310319) ?_ FourteenInner334 HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : f i ≤ (3:Fin 7) := by change 0+i.val ≤ 3; have h0 := i.isLt; omega
      exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit (f i)),(Q.ru hi).trans h3J.le⟩

  have h1lt : r 1 < rad 2135 := by
    by_contra! hh
    exact h1 (if_pos hh)
  have h2 : q 2=rad 3334 := by
    by_contra h
    have he (i : Fin 7) (hi : (3:Fin 7) ≤ i) : q i=rad 3334 := by
      refine le_antisymm (hV i) ?_
      rw [←h3]
      exact Q.ru hi
    have l0 (i : Fin 7) : rad 1000 ≤ q i := (by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit i)
    have h2U : q 2 ≤ rad 2135 := (sat_nonouter (J:=rad 2135) (V:=rad 3334) (x:=r 2) h).le
    have h1U : q 1 ≤ rad 2135 := (Q.ru (by decide : (1:Fin 7) ≤ 2)).trans h2U
    have h0U : q 0 ≤ rad 2135 := (Q.ru (by decide : (0:Fin 7) ≤ 1)).trans h1U
    exact Three334T0 Q he ⟨⟨l0 0,h0U⟩,⟨l0 1,h1U⟩,⟨l0 2,h2U⟩⟩
  have h2le : rad 2135 ≤ r 2 := by
    by_contra! hh
    have h' : q 2=r 2 := if_neg (not_le_of_gt hh)
    rw [h'] at h2
    norm_num [rad] at hh h2
    linarith only [hh,h2]
  have he (i : Fin 7) (hi : (2:Fin 7) ≤ i) : q i=rad 3334 := by
    refine le_antisymm (hV i) ?_
    rw [←h2]
    exact Q.ru hi
  have h0 : rad 1489 < q 1 := five_projected_lower Q he
  have hh : q 1=r 1 := if_neg (not_le_of_gt h1lt)
  rw [hh] at h0
  exact ⟨h0,h1lt.le,h2le⟩


theorem six_smallest_charge {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0 : rad 1489 ≤ r 0 ∧ r 0 ≤ rad 2135) (h1 : rad 2135 ≤ r 1 ∧ r 1 ≤ rad 3231)
    (h2 : rad 2586 ≤ r 2 ∧ r 2 ≤ rad 3250) (h3 : rad 2828 ≤ r 3 ∧ r 3 ≤ rad 3291)
    (h4 : rad 3113 ≤ r 4 ∧ r 4 ≤ rad 3334) (h5 : rad 3332 ≤ r 5 ∧ r 5 ≤ rad 3334) : False := by
  let q (i : Nat) := ([13800,97000,99300,98200,96900,96900] : List Nat).getD i 0
  let B := fromTables 6 [1489,2135,2586,2828,3113,3332] [2135,3231,3250,3291,3334,3334]
    [0,1,2,3,4,5] (charges q)
  refine charge_chart B q rfl ?_ (by decide) ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · simp [Fin.sum_univ_succ, B, q, fromTables]
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

def suffixCharge (w : Nat) (i : Nat) : Nat := if i=0 then w else if i=1 then 20720 else 63925

def suffixChart (m a w : Nat) : Chart (m+8) :=
  ⟨fun i=>if i.val < m then a else if i.val=m then 3332 else 5013,
    fun i=>if i.val ≤ m then 3334 else 5013,
    fun i=>if i.val < m then 0 else if i.val=m then 1 else 2,
    charges (suffixCharge w)⟩

theorem suffix_cut {m a w : Nat} (hm : m ≤ 6) (hB : MatrixOK (suffixChart m a w))
    (hQ : 1000000 < 2*(∑ i, suffixCharge w ((suffixChart m a w).tag i)))
    {r θ : Fin 14→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 14, (7:Fin 14) ≤ i → r i=rad 5013)
    (h6 : rad 3332 ≤ r 6 ∧ r 6 ≤ rad 3334)
    (h : rad a ≤ r ⟨6-m,by omega⟩) : False := by
  let f : Fin (m+8) → Fin 14 := offset (m+8) 14 (6-m) (by omega)
  let B := suffixChart m a w
  refine charge_chart B (suffixCharge w) rfl hB (by omega) hQ
    (vertical_subset (offset_strict (m+8) 14 (6-m) (by omega)) P) ?_
  intro i
  have fi : (f i).val = 6-m+i.val := rfl
  by_cases hi : i.val < m
  · have hf0 : (⟨6-m,by omega⟩ : Fin 14) ≤ f i := by
      change 6-m ≤ (f i).val
      omega
    have hf6 : f i ≤ (6:Fin 14) := by
      change (f i).val ≤ 6
      omega
    have hl : i.val ≤ m := hi.le
    change rad (if i.val < m then a else if i.val=m then 3332 else 5013) ≤ r (f i) ∧
      r (f i) ≤ rad (if i.val ≤ m then 3334 else 5013)
    rw [if_pos hi,if_pos hl]
    exact ⟨h.trans (P.ru hf0),(P.ru hf6).trans h6.2⟩
  by_cases hi' : i.val=m
  · have hf6 : f i=(6:Fin 14) := by apply Fin.ext; change (f i).val=6; omega
    have hl : i.val ≤ m := hi'.le
    change rad (if i.val < m then a else if i.val=m then 3332 else 5013) ≤ r (f i) ∧
      r (f i) ≤ rad (if i.val ≤ m then 3334 else 5013)
    rwa [if_neg hi,if_pos hi',if_pos hl,hf6]
  · have hf7 : (7:Fin 14) ≤ f i := by change 7 ≤ (f i).val; omega
    have hl : ¬ i.val ≤ m := by omega
    change rad (if i.val < m then a else if i.val=m then 3332 else 5013) ≤ r (f i) ∧
      r (f i) ≤ rad (if i.val ≤ m then 3334 else 5013)
    simp only [if_neg hi,if_neg hi',if_neg hl,hout _ hf7,le_refl,and_self]

theorem no_seven_outer_low {r θ : Fin 14→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 14, (7:Fin 14) ≤ i → r i=rad 5013)
    (h3 : rad 2586 ≤ r 3) (h4 : rad 2828 ≤ r 4) (h5 : rad 3113 ≤ r 5)
    (h6 : r 6 ≤ rad 3334) : False := by
  let f := offset 7 14 0 (by decide)
  have P0 : Rays (r ∘ f) (θ ∘ f) := vertical_subset (offset_strict 7 14 0 (by decide)) P
  have hfirst (i : Fin 7) : r (f i) ≤ r 6 := P.ru (by change 0+i.val ≤ 6; omega)
  have h6L : rad 3332 ≤ r 6 := by
    by_contra! h
    exact no14 P0 (fun i=> (hfirst i).trans h.le)
  have h12 : rad 1489 < r 1 ∧ r 1 ≤ rad 2135 ∧ rad 2135 ≤ r 2 :=
    projection_334 P0 (fun i=>(hfirst i).trans h6)
  have h2' : r 2 ≤ rad 3231 := by
    by_contra! h
    exact suffix_cut (m:=4) (a:=3231) (w:=8043) (by decide)
      (by unfold MatrixOK; decide +kernel)
      (by simp [Fin.sum_univ_succ,suffixChart,suffixCharge])
      P hout ⟨h6L,h6⟩ h.le
  have h3' : r 3 ≤ rad 3250 := by
    by_contra! h
    exact suffix_cut (m:=3) (a:=3250) (w:=10718) (by decide)
      (by unfold MatrixOK; decide +kernel)
      (by simp [Fin.sum_univ_succ,suffixChart,suffixCharge])
      P hout ⟨h6L,h6⟩ h.le
  have h4' : r 4 ≤ rad 3291 := by
    by_contra! h
    exact suffix_cut (m:=2) (a:=3291) (w:=16000) (by decide)
      (by unfold MatrixOK; decide +kernel)
      (by simp [Fin.sum_univ_succ,suffixChart,suffixCharge])
      P hout ⟨h6L,h6⟩ h.le
  let g := offset 6 14 1 (by decide)
  exact six_smallest_charge
    (vertical_subset (offset_strict 6 14 1 (by decide)) P)
    ⟨h12.1.le,h12.2.1⟩ ⟨h12.2.2,h2'⟩ ⟨h3,h3'⟩ ⟨h4,h4'⟩
    ⟨h5,(P.ru (by decide : (5:Fin 14) ≤ 6)).trans h6⟩ ⟨h6L,h6⟩

end
end A023393LowSeven

#print axioms A023393LowSeven.lt_turn_rotate
#print axioms A023393LowSeven.charge_chart
#print axioms A023393LowSeven.five_projected_lower
#print axioms A023393LowSeven.projection_334
#print axioms A023393LowSeven.suffix_cut
#print axioms A023393LowSeven.no_seven_outer_low


namespace A023393LowSeven
open scoped BigOperators
open A023393ProjectionSmall A023393M5 A023393Orders A023393Trace
open A023393SmallProjectionWords A023393ProjectionThresholds
noncomputable section

theorem no_seven_outer_high {r θ : Fin 14→ℝ} (P : Rays r θ)
    (hout : ∀ i : Fin 14, (7:Fin 14) ≤ i → r i = rad 5013)
    (hu : r 6 ≤ rad 4216) (hl : rad 3796 ≤ r 6) : False := by
  let q (i : Nat) := if i=0 then 52532 else 63925
  let f := offset 8 14 6 (by decide)
  let B := fromTables 8 (3796::List.replicate 7 5013) (4216::List.replicate 7 5013)
    (0::List.replicate 7 1) (charges q)
  refine charge_chart B q rfl ?_ (by decide) ?_
    (vertical_subset (offset_strict 8 14 6 (by decide)) P) ?_
  · unfold MatrixOK
    decide +kernel
  · simp [Fin.sum_univ_succ,B,q,fromTables]
  · intro i
    fin_cases i
    · exact ⟨hl,hu⟩
    · change rad 5013 ≤ r 7 ∧ r 7 ≤ rad 5013
      rw [hout 7 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 5013 ≤ r 8 ∧ r 8 ≤ rad 5013
      rw [hout 8 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 5013 ≤ r 9 ∧ r 9 ≤ rad 5013
      rw [hout 9 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 5013 ≤ r 10 ∧ r 10 ≤ rad 5013
      rw [hout 10 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 5013 ≤ r 11 ∧ r 11 ≤ rad 5013
      rw [hout 11 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 5013 ≤ r 12 ∧ r 12 ≤ rad 5013
      rw [hout 12 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 5013 ≤ r 13 ∧ r 13 ≤ rad 5013
      rw [hout 13 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem prefix_lower_normalized {r θ : Fin 14→ℝ} (P : Rays r θ) :
    rad 2586 ≤ r 3 ∧ rad 2828 ≤ r 4 ∧ rad 3113 ≤ r 5 := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    let f := offset 4 14 0 (by decide)
    apply no8 (vertical_subset (offset_strict 4 14 0 (by decide)) P)
    intro i
    have hi : f i ≤ (3:Fin 14) := by change 0+i.val ≤ 3; omega
    exact (P.ru hi).trans h.le
  · by_contra! h
    let f := offset 5 14 0 (by decide)
    apply no10 (vertical_subset (offset_strict 5 14 0 (by decide)) P)
    intro i
    have hi : f i ≤ (4:Fin 14) := by change 0+i.val ≤ 4; omega
    exact (P.ru hi).trans h.le
  · by_contra! h
    let f := offset 6 14 0 (by decide)
    apply no12 (vertical_subset (offset_strict 6 14 0 (by decide)) P)
    intro i
    have hi : f i ≤ (5:Fin 14) := by change 0+i.val ≤ 5; omega
    exact (P.ru hi).trans h.le

theorem seven_inner_band {r θ : Fin 14→ℝ} (P : Rays r θ)
    (hou : ∀ i : Fin 14, (7:Fin 14) ≤ i → r i=rad 5013) (h6 : r 6 ≤ rad 4216) :
    rad 3334 < r 6 ∧ r 6 < rad 3796 := by
  obtain ⟨h3,h4,h5⟩ := prefix_lower_normalized P
  exact ⟨lt_of_not_ge (no_seven_outer_low P hou h3 h4 h5),lt_of_not_ge (no_seven_outer_high P hou h6)⟩

end
end A023393LowSeven

#print axioms A023393LowSeven.no_seven_outer_high
#print axioms A023393LowSeven.prefix_lower_normalized
#print axioms A023393LowSeven.seven_inner_band
