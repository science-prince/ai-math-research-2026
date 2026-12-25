import Mathlib.Data.List.Sort
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Piecewise
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.BigOperators.Group.Finset


set_option autoImplicit false

namespace A023393ClippedCorner
noncomputable section
open Set

def g (k t : ℝ) : ℝ := Real.exp t + k * Real.exp (-t)

theorem neg_exp_deriv (x : ℝ) :
    HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
  have he : Real.exp ∘ (fun t : ℝ => -t) = (fun t : ℝ => Real.exp (-t)) := rfl
  have hh := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg' (x := x))
  rw [he,mul_neg_one] at hh
  exact hh

theorem g_deriv (k x : ℝ) :
    HasDerivAt (g k) (Real.exp x-k*Real.exp (-x)) x := by
  have he : Real.exp + (fun t : ℝ => k*Real.exp (-t)) = g k := rfl
  have hh := (Real.hasDerivAt_exp x).add ((neg_exp_deriv x).const_mul k)
  rw [he,mul_neg,← sub_eq_add_neg] at hh
  exact hh

theorem g_deriv2 (k x : ℝ) :
    HasDerivAt (fun t => Real.exp t-k*Real.exp (-t)) (g k x) x := by
  have he : Real.exp - (fun t : ℝ => k*Real.exp (-t)) =
      (fun t : ℝ => Real.exp t-k*Real.exp (-t)) := rfl
  have hh := (Real.hasDerivAt_exp x).sub ((neg_exp_deriv x).const_mul k)
  rw [he,mul_neg,sub_neg_eq_add] at hh
  exact hh

theorem g_convex {s : Set ℝ} (k : ℝ) (hs : Convex ℝ s)
    (hg : ∀ x ∈ s, 0 ≤ g k x) : ConvexOn ℝ s (g k) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun t => Real.exp t-k*Real.exp (-t)) (f'' := g k) hs
    (fun x _ => (g_deriv k x).continuousAt.continuousWithinAt)
    (fun x _ => (g_deriv k x).hasDerivWithinAt)
    (fun x _ => (g_deriv2 k x).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))

theorem g_mul_exp (k t : ℝ) : g k t * Real.exp t = (Real.exp t)^2+k := by
  have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [g,Real.exp_neg]
  field_simp [ht]

theorem clip_g_convex (k : ℝ) : ConvexOn ℝ univ (fun x => max 0 (g k x)) := by
  by_cases hk : 0 ≤ k
  · have hpos (x : ℝ) : 0 ≤ g k x :=
      add_nonneg (Real.exp_pos x).le (mul_nonneg hk (Real.exp_pos _).le)
    exact (g_convex k convex_univ (fun x _ => hpos x)).congr
      (fun x _ => (max_eq_right (hpos x)).symm)
  · have hk' : 0 < -k := neg_pos.mpr (lt_of_not_ge hk)
    let r := Real.sqrt (-k)
    let e := Real.log r
    have hr : 0 < r := Real.sqrt_pos.2 hk'
    have hr2 : r^2 = -k := Real.sq_sqrt hk'.le
    have he : Real.exp e = r := Real.exp_log hr
    have hl (x : ℝ) (hxe : x ≤ e) : g k x ≤ 0 := by
      have hh : Real.exp x ≤ r := by rw [← he]; exact Real.exp_le_exp.2 hxe
      have h2 := (sq_le_sq₀ (Real.exp_pos x).le hr.le).2 hh
      apply nonpos_of_mul_nonpos_left _ (Real.exp_pos x)
      rw [g_mul_exp]
      linarith only [hr2,h2]
    have hu (x : ℝ) (hex : e ≤ x) : 0 ≤ g k x := by
      have hh : r ≤ Real.exp x := by rw [← he]; exact Real.exp_le_exp.2 hex
      have h2 := (sq_le_sq₀ hr.le (Real.exp_pos x).le).2 hh
      apply nonneg_of_mul_nonneg_left _ (Real.exp_pos x)
      rw [g_mul_exp]
      linarith only [hr2,h2]
    have hm : Monotone (g k) := by
      intro x y hxy
      exact add_le_add (Real.exp_le_exp.2 hxy)
        (mul_le_mul_of_nonpos_left (Real.exp_le_exp.2 (neg_le_neg hxy)) (le_of_not_ge hk))
    have H := convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici
      (e := e) (f := fun _ : ℝ => (0 : ℝ)) (g := g k)
      (convexOn_const 0 (convex_Iic e))
      (g_convex k (convex_Ici e) hu)
      (fun _ _ _ _ _ => le_rfl)
      (hm.monotoneOn _)
      (le_antisymm (hu e le_rfl) (hl e le_rfl))
    refine H.congr ?_
    intro x _
    by_cases hx : x ≤ e
    · simp [Set.piecewise,hx,max_eq_left (hl x hx)]
    · simp [Set.piecewise,hx,max_eq_right (hu x (le_of_not_ge hx))]

theorem arccos_half_range {x : ℝ} (hx : 0 ≤ x) :
    Real.arccos x ∈ Icc (0:ℝ) (Real.pi/2) :=
  ⟨Real.arccos_nonneg x, by rw [←Real.arccos_zero]; exact Real.arccos_le_arccos hx⟩

theorem concave_arccos01 : ConcaveOn ℝ (Icc (0:ℝ) 1) Real.arccos := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have xI := arccos_half_range hx.1
  have yI := arccos_half_range hy.1
  have zI := (convex_Icc (0:ℝ) 1) hx hy hu hv huv
  have wI := (convex_Icc (0:ℝ) (Real.pi/2)) xI yI hu hv huv
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/2)) : t ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1, ht.2⟩
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/2)) : t ∈ Icc (0:ℝ) Real.pi :=
    ⟨ht.1, ht.2.trans (by linarith only [Real.pi_pos])⟩
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (ha _ xI) (ha _ yI) hu hv huv
  rw [Real.cos_arccos (by linarith only [hx.1]) hx.2,
    Real.cos_arccos (by linarith only [hy.1]) hy.2] at hc
  apply (Real.strictAntiOn_cos.le_iff_ge (hb _ (arccos_half_range zI.1)) (hb _ wI)).1
  rw [Real.cos_arccos (by linarith only [zI.1]) zI.2]
  exact hc

def cosarg (a b : ℝ) : ℝ := (a^2+b^2-4)/(2*a*b)

def angular (a b : ℝ) : ℝ := Real.arccos (max 0 (cosarg a b))

theorem angular_symm (a b : ℝ) : angular a b = angular b a := by
  have H : cosarg a b = cosarg b a := by
    unfold cosarg
    rw [add_comm (a^2) (b^2),mul_assoc 2 a b,mul_assoc 2 b a,mul_comm a b]
  simp only [angular,H]

theorem angular_lower (a b : ℝ) : angular a b ≤ Real.arccos (cosarg a b) :=
  Real.arccos_le_arccos (le_max_right _ _)

theorem angular_log_concave {s : Set ℝ} {b : ℝ} (hb : 0 < b) (hs : Convex ℝ s)
    (hband : ∀ t ∈ s, |Real.exp t-b| ≤ 2) :
    ConcaveOn ℝ s (fun x => angular (Real.exp x) b) := by
  let c : ℝ → ℝ := fun x => max 0 (cosarg (Real.exp x) b)
  have hb' : b ≠ 0 := hb.ne'
  have c0 : 0 ≤ (1:ℝ)/(2*b) := by positivity
  have H : ConvexOn ℝ univ (fun t => (1/(2*b))*max 0 (g (b^2-4) t)) := by
    simpa only [smul_eq_mul] using (clip_g_convex (b^2-4)).smul c0
  have eq (t : ℝ) : (1/(2*b))*max 0 (g (b^2-4) t) = c t := by
    have G : (1/(2*b))*g (b^2-4) t = cosarg (Real.exp t) b := by
      have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      rw [g,cosarg,Real.exp_neg]
      field_simp [hb',ht]
      ring
    unfold c
    by_cases hs' : 0 ≤ g (b^2-4) t
    · rw [max_eq_right hs',←G,max_eq_right (mul_nonneg c0 hs')]
    · have hn := le_of_not_ge hs'
      rw [max_eq_left hn,←G,max_eq_left (mul_nonpos_of_nonneg_of_nonpos c0 hn),mul_zero]
  have hcv : ConvexOn ℝ s c := (H.congr (fun t _ => eq t)).subset (subset_univ _) hs
  have mem (t : ℝ) (ht : t ∈ s) : c t ∈ Icc (0:ℝ) 1 := by
    have hg := hband t ht
    have hp : 0 < 2*Real.exp t*b := by positivity
    have Q : (Real.exp t-b)^2 ≤ (2:ℝ)^2 :=
      sq_le_sq.mpr (by simpa using hg)
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    unfold cosarg
    refine (div_le_iff₀ hp).2 ?_
    nlinarith only [Q]
  refine ⟨hs, ?_⟩
  intro x hx y hy u v hu hv huv
  exact (concave_arccos01.2 (mem x hx) (mem y hy) hu hv huv).trans
    (Real.arccos_le_arccos (hcv.2 hx hy hu hv huv))

/-- Coordinate-wise concavity suffices: no joint concavity assumption is made. -/
theorem lower_corner {ι : Type} [DecidableEq ι] (F : (ι → ℝ) → ℝ) (l h x : ι → ℝ)
    (hx : ∀ i, x i ∈ Icc (l i) (h i))
    (hstep : ∀ (i : ι) (y : ι → ℝ), (∀ j, y j ∈ Icc (l j) (h j)) →
      ConcaveOn ℝ (Icc (l i) (h i)) (fun t => F (Function.update y i t)))
    (s : Finset ι) :
    ∃ y : ι → ℝ, (∀ j, y j ∈ Icc (l j) (h j)) ∧
      (∀ i ∈ s, y i = l i ∨ y i = h i) ∧ F y ≤ F x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp, le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz, hzcorner, hzle⟩ := ih
    have hli : l i ≤ h i := (hx i).1.trans (hx i).2
    have hl0 : l i ∈ Icc (l i) (h i) := ⟨le_rfl,hli⟩
    have hh0 : h i ∈ Icc (l i) (h i) := ⟨hli,le_rfl⟩
    have H := (hstep i z hz).min_le_of_mem_Icc hl0 hh0 (hz i)
    simp only [Function.update_eq_self] at H
    have V : ∃ v, (v = l i ∨ v = h i) ∧ F (Function.update z i v) ≤ F z := by
      rcases le_total (F (Function.update z i (l i))) (F (Function.update z i (h i))) with hc | hc
      · exact ⟨l i, Or.inl rfl, (min_eq_left hc) ▸ H⟩
      · exact ⟨h i, Or.inr rfl, (min_eq_right hc) ▸ H⟩
    obtain ⟨v,hv,hvle⟩ := V
    refine ⟨Function.update z i v, ?_, ?_, hvle.trans hzle⟩
    · intro j
      by_cases e : j = i
      · subst j
        rw [Function.update_self]
        rcases hv with rfl | rfl
        · exact hl0
        · exact hh0
      · rw [Function.update_of_ne e]
        exact hz j
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [Function.update_self] using hv
      · have hn : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne hn]
        exact hzcorner j hj

end
#print axioms A023393ClippedCorner.g_convex
#print axioms A023393ClippedCorner.clip_g_convex
#print axioms A023393ClippedCorner.concave_arccos01
#print axioms A023393ClippedCorner.angular_symm
#print axioms A023393ClippedCorner.angular_lower
#print axioms A023393ClippedCorner.angular_log_concave
#print axioms A023393ClippedCorner.lower_corner
end A023393ClippedCorner

namespace A023393HighestRecipeBridge

/-- Consecutive lower bounds propagate along a finite indexed chain. -/
theorem chain_lower (a : ℕ → ℝ) (n : ℕ) (d : ℝ)
    (hstep : ∀ k< n, d ≤ a (k+1)-a k) :
    ∀ j≤ n, ∀ i≤ j, ((j:ℝ)-(i:ℝ))*d ≤ a j-a i := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    obtain rfl : i=0 := Nat.eq_zero_of_le_zero hi
    simp
  | succ j ih =>
    intro hj i hi
    by_cases he : i=j+1
    · subst i
      simp
    · have hi' : i≤ j := by omega
      have hj' : j≤ n := by omega
      have H := ih hj' i hi'
      have J := hstep j (by omega)
      rw [Nat.cast_succ]
      nlinarith only [H,J]

/-- Real interval chart for one interior phase in ordinary slot k. -/
theorem slot_bounds (s : Fin 7 → ℝ) (k : Fin 6) (x h d u K δ : ℝ)
    (hδ : δ=K-6*d-2*h)
    (hs0 : 0≤ s k.castSucc) (hs1 : s k.succ≤δ)
    (hleft : h+(k.val:ℝ)*d+s k.castSucc+u≤ x)
    (hright : x≤ h+(k.succ.val:ℝ)*d+s k.succ-u) :
    (k.val:ℝ)*d+h+u≤ x ∧ (5-(k.val:ℝ))*d+h+u-K≤-x := by
  have hk : (k.succ.val:ℝ)=(k.val:ℝ)+1 := by norm_num [Fin.val_succ]
  rw [hk] at hright
  constructor
  · linarith only [hs0,hleft]
  · nlinarith only [hs1,hright,hδ]

/-- Between two distinct occupied ordinary slots the slack terms have
the right order, giving one cross edge whose coefficients are positive. -/
theorem slot_cross (s : Fin 7 → ℝ) (hs : Monotone s)
    (k l : Fin 6) (hkl : k.val+1≤ l.val) (x y h d u v : ℝ)
    (hx : x≤ h+(k.succ.val:ℝ)*d+s k.succ-u)
    (hy : h+(l.val:ℝ)*d+s l.castSucc+v≤ y) :
    ((l.val:ℝ)-(k.val:ℝ)-1)*d+u+v≤ y-x := by
  have hm : k.succ≤ l.castSucc := by
    change k.val+1≤ l.val
    exact hkl
  have hk : (k.succ.val:ℝ)=(k.val:ℝ)+1 := by norm_num [Fin.val_succ]
  rw [hk] at hx
  nlinarith only [hx,hy,hs hm]

/-- Eliminating one or both low phase variables is just telescoping
existing signed difference inequalities; validity does not require
testing feasibility of the projected system. -/
theorem through_one {x y z a b : ℝ} (ha : a≤ y-x) (hb : b≤ z-y) : a+b≤ z-x :=
  by linarith only [ha,hb]

theorem through_two {x y z t a b c : ℝ}
    (ha : a≤ y-x) (hb : b≤ z-y) (hc : c≤ t-z) : a+b+c≤ t-x :=
  by linarith only [ha,hb,hc]

/-- A list of lower-bound edges with their endpoints. -/
inductive LowerWalk {ι : Type} (t : ι → ℝ) : ι → ι → List ℝ → Prop
  | nil (i : ι) : LowerWalk t i i []
  | cons {i j k : ι} {u : ℝ} {w : List ℝ} :
      u ≤ t j-t i → LowerWalk t j k w → LowerWalk t i k (u::w)

theorem LowerWalk.sum_le {ι : Type} {t : ι → ℝ} {i j : ι} {w : List ℝ}
    (h : LowerWalk t i j w) : w.sum ≤ t j-t i := by
  induction h with
  | nil => simp
  | cons hlo _ ih =>
    rw [List.sum_cons]
    linarith only [hlo,ih]

theorem no_pos_loop {ι : Type} {t : ι → ℝ} {i : ι} {w : List ℝ}
    (h : LowerWalk t i i w) (hp : 0< w.sum) : False :=
  by linarith only [h.sum_le,hp]

/-- Any circular directed edge validates a forward and a wrap edge. -/
theorem oriented_pair_edges {K x y a : ℝ}
    (h₁ : a≤ y-x) (h₂ : a≤ K-(y-x)) : a≤ y-x ∧ a-K≤ x-y :=
  ⟨h₁,by linarith only [h₂]⟩

#print axioms slot_bounds
#print axioms slot_cross
#print axioms no_pos_loop

end A023393HighestRecipeBridge

namespace A023393HighestCornerBridge
noncomputable section
open Set A023393ClippedCorner

inductive Piece (ι : Type)
  | constant (v : ℝ)
  | chord (a b : ι)

def Piece.value {ι : Type} (p : Piece ι) (x : ι → ℝ) : ℝ :=
  match p with
  | .constant v => v
  | .chord a b => angular (Real.exp (x a)) (Real.exp (x b))

def InBox {ι : Type} (l h x : ι → ℝ) : Prop := ∀ j, x j ∈ Icc (l j) (h j)

def Piece.Valid {ι : Type} (p : Piece ι) (l h : ι → ℝ) : Prop :=
  match p with
  | .constant _ => True
  | .chord a b => a ≠ b ∧ ∀ x, InBox l h x → |Real.exp (x a)-Real.exp (x b)|≤2

private theorem mem_update {ι : Type} [DecidableEq ι] {l h y : ι → ℝ}
    (hy : InBox l h y) {i : ι} {v : ℝ} (hv : v ∈ Icc (l i) (h i)) :
    InBox l h (Function.update y i v) := by
  intro j
  by_cases hji : j=i
  · subst j
    simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hji] using hy j

private theorem piece_step {ι : Type} [DecidableEq ι] (p : Piece ι)
    {l h y : ι → ℝ} (hp : p.Valid l h) (hy : InBox l h y) (i : ι) :
    ConcaveOn ℝ (Icc (l i) (h i))
      (fun t => p.value (Function.update y i t)) := by
  cases p with
  | constant v =>
    exact concaveOn_const v (convex_Icc _ _)
  | chord a b =>
    change a ≠ b ∧ (∀ x, InBox l h x → |Real.exp (x a)-Real.exp (x b)|≤2) at hp
    by_cases hia : i=a
    · subst i
      have hb : b≠ a := Ne.symm hp.1
      have hg : ∀ t∈Icc (l a) (h a), |Real.exp t-Real.exp (y b)|≤2 := by
        intro t ht
        simpa only [Function.update_self,Function.update_of_ne hb] using
          hp.2 (Function.update y a t) (mem_update hy ht)
      simpa only [Piece.value,Function.update_self,Function.update_of_ne hb] using
        angular_log_concave (Real.exp_pos (y b)) (convex_Icc (l a) (h a)) hg
    · by_cases hib : i=b
      · subst i
        have ha : a≠ b := hp.1
        have hg : ∀ t∈Icc (l b) (h b), |Real.exp t-Real.exp (y a)|≤2 := by
          intro t ht
          have H := hp.2 (Function.update y b t) (mem_update hy ht)
          simpa only [Function.update_self,Function.update_of_ne ha,abs_sub_comm] using H
        refine (angular_log_concave (Real.exp_pos (y a)) (convex_Icc (l b) (h b)) hg).congr ?_
        intro t _
        simp only [Piece.value,Function.update_self,Function.update_of_ne ha]
        exact angular_symm _ _
      · simpa only [Piece.value,Function.update_of_ne (Ne.symm hia),
          Function.update_of_ne (Ne.symm hib)] using
          concaveOn_const (angular (Real.exp (y a)) (Real.exp (y b))) (convex_Icc (l i) (h i))

private theorem pieces_step {ι : Type} [DecidableEq ι] (ps : List (Piece ι))
    {l h y : ι → ℝ} (hv : ∀ p∈ps, p.Valid l h) (hy : InBox l h y) (i : ι) :
    ConcaveOn ℝ (Icc (l i) (h i))
      (fun t => (ps.map (fun p => p.value (Function.update y i t))).sum) := by
  induction ps with
  | nil => exact concaveOn_const 0 (convex_Icc _ _)
  | cons p ps ih =>
    have a := piece_step p (hv p (List.mem_cons_self ..)) hy i
    have b := ih (fun z hz => hv z (List.mem_cons_of_mem p hz))
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx z hz u v hu hv huv
    have ha := a.2 hx hz hu hv huv
    have hb := b.2 hx hz hu hv huv
    simp only [List.map_cons,List.sum_cons,smul_eq_mul]
    simp only [smul_eq_mul] at ha hb
    nlinarith only [ha,hb]

def score {ι : Type} (offset : ℝ) (ps : List (Piece ι)) (y : ι → ℝ) : ℝ :=
  offset + (ps.map (fun p => p.value y)).sum

/-- Validity only requires separate log-radius concavity. Integer
certificate ticks can provide the all-corners premise. -/
theorem positive_of_corners {ι : Type} [Fintype ι] [DecidableEq ι]
    (ps : List (Piece ι)) (c : ℝ) (l h x : ι → ℝ)
    (hx : InBox l h x) (hv : ∀ p ∈ ps, p.Valid l h)
    (hc : ∀ y, InBox l h y → (∀ i, y i=l i ∨ y i=h i) → 0< score c ps y) :
    0 < score c ps x := by
  have hstep (i : ι) (y : ι → ℝ) (hy : InBox l h y) :
      ConcaveOn ℝ (Icc (l i) (h i)) (fun t => score c ps (Function.update y i t)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb u v hu hv' huv
    have H := (pieces_step ps hv hy i).2 ha hb hu hv' huv
    have E : u*c+v*c=c := by rw [←add_mul,huv,one_mul]
    simp only [score,smul_eq_mul]
    simp only [smul_eq_mul] at H
    nlinarith only [H,E]
  obtain ⟨y,hy,hY,hyx⟩ :=
    lower_corner (score c ps) l h x hx hstep (Finset.univ : Finset ι)
  exact (hc y hy (fun i => hY i (Finset.mem_univ _))).trans_le hyx

theorem stable_of_bounds {a b l₁ u₁ l₂ u₂ : ℝ}
    (ha : l₁≤ a ∧ a≤ u₁) (hb : l₂≤ b ∧ b≤ u₂)
    (hleft : l₂-u₁≥-2) (hright : l₁-u₂≥-2) : |a-b|≤2 := by
  exact abs_le.mpr ⟨by linarith only [ha.1,hb.2,hright],
    by linarith only [ha.2,hb.1,hleft]⟩

#print axioms positive_of_corners
#print axioms stable_of_bounds

end
end A023393HighestCornerBridge

namespace A023393ThreeGapCapacity

/-- If any two of four phases would overfill a common slot, the
three available slots cannot hold them all. Endpoints are inclusive,
so no generic-position assumption is needed. -/
theorem no_four_of_three
    (slot : Fin 4 → Fin 3) (x g : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℝ)
    (lo hi : Fin 3 → ℝ) (cap : ℝ)
    (hc : ∀ k, hi k-lo k≤ cap)
    (hx : ∀ i, lo (slot i)+g i≤ x i ∧ x i≤ hi (slot i)-g i)
    (hW : ∀ i j, i≠ j → x i≤ x j → W i j≤ x j-x i)
    (hover : ∀ i j, i≠ j → cap< g i+W i j+g j) : False := by
  have hd : ∀ i j, i≠ j → slot i=slot j → x i≤ x j → False := by
    intro i j hij he hxy
    have a := (hx i).1
    have b := (hx j).2
    rw [← he] at b
    linarith only [a,b,hc (slot i),hW i j hij hxy,hover i j hij]
  have hInj : Function.Injective slot := by
    intro i j he
    by_contra hij
    rcases le_total (x i) (x j) with H | H
    · exact hd i j hij he H
    · exact hd j i (Ne.symm hij) he.symm H
  have hn := Fintype.card_le_of_injective slot hInj
  norm_num at hn

/-- The three directed arcs between marked low phases sum to one
turn; any lower bound on two of them caps the third. -/
theorem three_caps {a b c K m01 m02 m12 : ℝ}
    (h₀ : m01≤ b-a) (h₁ : m12≤ c-b) (h₂ : m02≤ K-(c-a)) :
    (b-a≤ K-m12-m02) ∧ (c-b≤ K-m01-m02) ∧
      (K-(c-a)≤ K-m01-m12) :=
  ⟨by linarith only [h₁,h₂],
    by linarith only [h₀,h₂],by linarith only [h₀,h₁]⟩

theorem three_total {a b c K m01 m02 m12 : ℝ}
    (h₀ : m01≤ b-a) (h₁ : m12≤ c-b) (h₂ : m02≤ K-(c-a)) :
    m01+m02+m12≤ K := by linarith only [h₀,h₁,h₂]

#print axioms no_four_of_three
#print axioms three_caps

end A023393ThreeGapCapacity

namespace A023393ProjectiveNormalize
noncomputable section

def rotate (a x : ℝ) : ℝ := if x< a then x-a+Real.pi else x-a

def reflect (x : ℝ) : ℝ := if x=0 then 0 else Real.pi-x

theorem rotate_range {a x : ℝ}
    (ha : 0≤ a ∧ a≤ Real.pi) (hx : 0≤ x ∧ x≤ Real.pi) :
    0≤ rotate a x ∧ rotate a x≤ Real.pi := by
  by_cases h : x< a
  · simp only [rotate, if_pos h]
    exact ⟨by linarith only [hx.1,ha.2], by linarith only [h]⟩
  · simp only [rotate, if_neg h]
    exact ⟨sub_nonneg.mpr (le_of_not_gt h), by linarith only [ha.1,hx.2]⟩

theorem reflect_range {x : ℝ} (hx : 0≤ x ∧ x≤ Real.pi) :
    0≤ reflect x ∧ reflect x≤ Real.pi := by
  by_cases h : x=0
  · simp only [reflect,if_pos h]
    exact ⟨le_rfl,Real.pi_pos.le⟩
  · simp only [reflect,if_neg h]
    exact ⟨sub_nonneg.mpr hx.2,by linarith only [hx.1]⟩

theorem rotate_anchor (a : ℝ) : rotate a a=0 := by simp [rotate]

theorem reflect_anchor : reflect 0=0 := by simp [reflect]

theorem rotate_cos (a x y : ℝ) :
    Real.cos (rotate a y-rotate a x)=Real.cos (y-x) ∨
      Real.cos (rotate a y-rotate a x)=(-Real.cos (y-x)) := by
  by_cases hx : x< a <;> by_cases hy : y< a
  · left
    simp only [rotate,if_pos hx,if_pos hy]
    congr 1
    ring
  · right
    simp only [rotate,if_pos hx,if_neg hy]
    rw [show (y-a)-(x-a+Real.pi) = (y-x)-Real.pi by ring,Real.cos_sub_pi]
  · right
    simp only [rotate,if_neg hx,if_pos hy]
    rw [show (y-a+Real.pi)-(x-a) = (y-x)+Real.pi by ring,Real.cos_add_pi]
  · left
    simp only [rotate,if_neg hx,if_neg hy]
    congr 1
    ring

theorem reflect_cos (x y : ℝ) :
    Real.cos (reflect y-reflect x)=Real.cos (y-x) ∨
      Real.cos (reflect y-reflect x)=(-Real.cos (y-x)) := by
  by_cases hx : x=0 <;> by_cases hy : y=0
  · subst x y
    left
    simp only [reflect_anchor]
  · subst x
    right
    have E : reflect y = Real.pi-y := if_neg hy
    simp only [reflect_anchor,E,sub_zero,Real.cos_pi_sub]
  · subst y
    right
    have E : reflect x = Real.pi-x := if_neg hx
    simp only [reflect_anchor,E,zero_sub,Real.cos_neg,Real.cos_pi_sub]
  · left
    simp only [reflect,if_neg hx,if_neg hy]
    rw [show (Real.pi-y)-(Real.pi-x)=(-(y-x)) by ring,Real.cos_neg]

theorem keep_signed {a b z z' : ℝ}
    (H : 4≤ a^2+b^2-2*a*b*z ∧ 4≤ a^2+b^2-2*a*b*(-z))
    (h : z'=z ∨ z'=(-z)) :
    4≤ a^2+b^2-2*a*b*z' ∧ 4≤ a^2+b^2-2*a*b*(-z') := by
  rcases h with rfl | rfl
  · exact H
  · rw [neg_neg]
    exact H.symm

theorem reflect_strict {x y : ℝ} (hx : 0< x) (hy : 0< y) (hxy : x< y) :
    reflect y < reflect x := by
  simp only [reflect,if_neg hx.ne',if_neg hy.ne']
  linarith only [hxy]

#print axioms rotate_cos
#print axioms reflect_cos
#print axioms keep_signed

end
end A023393ProjectiveNormalize

namespace A023393OrdinarySlot

/-- Six ordinary slots lie between seven ordered outer axes. -/
theorem bracket {a : Fin 7 → ℝ} {x : ℝ}
    (h0 : a 0≤ x) (h6 : x≤ a 6) :
    ∃ k : Fin 6, a k.castSucc≤ x ∧ x≤ a k.succ := by
  by_cases h1 : x≤ a 1
  · exact ⟨0,h0,h1⟩
  by_cases h2 : x≤ a 2
  · exact ⟨1,le_of_not_ge h1,h2⟩
  by_cases h3 : x≤ a 3
  · exact ⟨2,le_of_not_ge h2,h3⟩
  by_cases h4 : x≤ a 4
  · exact ⟨3,le_of_not_ge h3,h4⟩
  by_cases h5 : x≤ a 5
  · exact ⟨4,le_of_not_ge h4,h5⟩
  · exact ⟨5,le_of_not_ge h5,h6⟩

/-- One marked ray fixes two short outer portions. A chord too large
to fit in either marked-side interval forces an ordinary slot. -/
theorem inside_chain {a b x K h d t : ℝ}
    (ha : a≤ K-6*d-h) (hb : K-b≤ K-6*d-h)
    (hl : t≤ x) (hr : t≤ K-x) (ht : K-6*d-h< t) :
    a≤ x ∧ x≤ b := by
  exact ⟨by linarith only [ha,hl,ht],by linarith only [hb,hr,ht]⟩

theorem slot_increasing {a : Fin 7 → ℝ} (H : Monotone a)
    {i j : Fin 6} {x y : ℝ} (hx : a i.castSucc≤ x)
    (hy : y≤ a j.succ) (hxy : x< y) : i≤ j := by
  by_contra! h
  have hef : j.succ ≤ i.castSucc := by
    change j.val + 1 ≤ i.val
    have Hn : j.val < i.val := h
    omega
  exact (not_lt_of_ge ((hy.trans (H hef)).trans hx)) hxy

theorem span_two {a b x y u v w cap : ℝ} (hlo : a+u≤ x)
    (hmid : w≤ y-x) (hhi : y≤ b-v) (hcap : b-a≤ cap) :
    u+w+v≤ cap := by linarith only [hlo,hmid,hhi,hcap]

theorem span_three {a b x y z u v w₀ w₁ cap : ℝ}
    (hlo : a+u≤ x) (h₀ : w₀≤ y-x) (h₁ : w₁≤ z-y)
    (hhi : z≤ b-v) (hcap : b-a≤ cap) :
    u+w₀+w₁+v≤ cap := by linarith only [hlo,h₀,h₁,hhi,hcap]

#print axioms bracket
#print axioms inside_chain
#print axioms slot_increasing

end A023393OrdinarySlot

namespace A023393CertifiedHighAngles
noncomputable section
def tick (k : Int) : ℝ := (k:ℝ)*(Real.pi/1000000)

theorem tick_pos {k : Int} (hk : 0< k) : 0< tick k := by
  have h : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
  exact mul_pos h (div_pos Real.pi_pos (by norm_num))


end
end A023393CertifiedHighAngles

namespace A023393PositiveCycleCombination
open A023393ClippedCorner A023393CertifiedHighAngles
open Set
noncomputable section

theorem add_nonnegative_weighted
    {F G : ℝ→ℝ} {s : Set ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (HF : ConcaveOn ℝ s F) (HG : ConcaveOn ℝ s G) :
    ConcaveOn ℝ s (fun x => A*F x+B*G x) := by
  refine ⟨HF.1,?_⟩
  intro x hx y hy u v hu hv huv
  have H1 := mul_le_mul_of_nonneg_left (HF.2 hx hy hu hv huv) ha
  have H2 := mul_le_mul_of_nonneg_left (HG.2 hx hy hu hv huv) hb
  simp only [smul_eq_mul] at H1 H2 ⊢
  nlinarith only [H1,H2]

theorem common_positive {ι : Type} [Fintype ι] [DecidableEq ι]
    (l h x : ι→ℝ) (F G : (ι→ℝ)→ℝ) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : ∀ i, x i ∈ Icc (l i) (h i))
    (HF : ∀ i y, (∀ j,y j ∈ Icc (l j) (h j)) →
      ConcaveOn ℝ (Icc (l i) (h i)) (fun t => F (Function.update y i t)))
    (HG : ∀ i y, (∀ j,y j ∈ Icc (l j) (h j)) →
      ConcaveOn ℝ (Icc (l i) (h i)) (fun t => G (Function.update y i t)))
    (HC : ∀ y, (∀ j,y j ∈ Icc (l j) (h j)) →
      (∀ j, y j=l j ∨ y j=h j) → 0 < A*F y+B*G y) :
    0 < A*F x+B*G x := by
  let P (y : ι→ℝ) := A*F y+B*G y
  have hP (i : ι) (y : ι→ℝ) (hy : ∀ j,y j ∈ Icc (l j) (h j)) :
    ConcaveOn ℝ (Icc (l i) (h i)) (fun t => P (Function.update y i t)) :=
      add_nonnegative_weighted ha hb (HF i y hy) (HG i y hy)
  obtain ⟨z,hz,hc,hl⟩ := lower_corner P l h x hx hP (Finset.univ : Finset ι)
  exact (HC z hz (fun i => hc i (Finset.mem_univ _))).trans_le hl

theorem impossible {F G A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hF : F ≤ 0) (hG : G ≤ 0)
    (h : 0 < A*F+B*G) : False := by
  have hf := mul_nonpos_of_nonneg_of_nonpos ha hF
  have hg := mul_nonpos_of_nonneg_of_nonpos hb hG
  linarith only [hf,hg,h]

def row (A B : Nat) (f g : Int) : Prop := 0 < (A:Int)*f+(B:Int)*g

theorem lift_tick_row {A B : Nat} {f g : Int} {F G : ℝ}
    (hf : tick f ≤ F) (hg : tick g ≤ G) (hr : row A B f g) :
    0 < (A:ℝ)*F+(B:ℝ)*G := by
  have a := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg A)
  have b := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg B)
  have h := tick_pos hr
  unfold tick at h a b
  push_cast at h
  nlinarith only [h,a,b]

def firstAffine (t : ℝ) : ℝ := 2-3*t
def secondAffine (t : ℝ) : ℝ := -1+3*t

/-- At each endpoint a different cycle supplies the obstruction.
Neither of the two cycle inequalities can be discarded. -/
theorem ratio_positive {t f g : ℚ} (hf : 0 < f) :
    0 < t*f+g ↔ -g/f < t := by
  rw [div_lt_iff₀ hf]
  constructor <;> intro H <;> linarith only [H]

theorem ratio_negative {t f g : ℚ} (hf : f < 0) :
    0 < t*f+g ↔ t < -g/f := by
  rw [lt_div_iff_of_neg hf]
  constructor <;> intro H <;> linarith only [H]

theorem ratio_zero {t f g : ℚ} (hf : f=0) :
    0 < t*f+g ↔ 0 < g := by simp [hf]

theorem int_ratio_row (A B : Nat) (hb : 0 < B) (f g : Int) :
    row A B f g ↔ 0 < (A:ℚ)/(B:ℚ)*(f:ℚ)+(g:ℚ) := by
  have hb' : (0:ℚ) < (B:ℚ) := by exact_mod_cast hb
  have H : (A:ℚ)/(B:ℚ)*(f:ℚ)+(g:ℚ)=
      ((A:ℚ)*(f:ℚ)+(B:ℚ)*(g:ℚ))/(B:ℚ) := by
    field_simp [hb'.ne']
  rw [H,show (0:ℚ)=0/(B:ℚ) from (zero_div _).symm,div_lt_div_iff_of_pos_right hb']
  unfold row
  constructor <;> intro h <;> exact_mod_cast h

theorem two_cycles_example :
    firstAffine 1 < 0 ∧ secondAffine 0 < 0 ∧
      ∀ t : ℝ, 0 < firstAffine t+secondAffine t := by
  constructor
  · norm_num [firstAffine]
  constructor
  · norm_num [secondAffine]
  · intro t
    dsimp only [firstAffine,secondAffine]
    linarith

#print axioms add_nonnegative_weighted
#print axioms common_positive
#print axioms lift_tick_row
#print axioms int_ratio_row
#print axioms two_cycles_example
end
end A023393PositiveCycleCombination

namespace A023393RecordedDonorScores
def f : List Int := [37073,31746,32047,26720,14080,8804,9054,3778,23358,18031,18366,13039,365,(-4911),(-4627),(-9903),44185,39068,39351,34234,21192,16126,16358,11292,30470,25353,25670,20553,7477,2411,2677,(-2389),56934,51607,51908,46581,36641,31365,31615,26339,44474,39147,39482,34155,24181,18905,19189,13913,64046,58929,59212,54095,43753,38687,38919,33853,51586,46469,46786,41669,31293,26227,26493,21427]
def g : List Int := [(-9240),(-9681),(-14266),(-14707),20853,20412,15827,15386,(-10942),(-11383),(-15934),(-16375),19213,18772,14221,13780,(-2128),(-2359),(-6962),(-7193),27965,27734,23131,22900,(-3830),(-4061),(-8630),(-8861),26325,26094,21525,21294,(-9240),(-9681),(-14266),(-14707),20853,20412,15827,15386,(-10942),(-11383),(-15934),(-16375),19213,18772,14221,13780,(-2128),(-2359),(-6962),(-7193),27965,27734,23131,22900,(-3830),(-4061),(-8630),(-8861),26325,26094,21525,21294]
def mixed : List Int := (f.zip g).map (fun p => 4*p.1+3*p.2)
theorem exact_scores : f.length=64 ∧ g.length=64 ∧
    f[15]?=some (-9903) ∧ g[11]?=some (-16375) ∧
    mixed.all (fun z => decide (1728 ≤ z))=true ∧ 1728∈mixed := by decide +kernel
#print axioms exact_scores
end A023393RecordedDonorScores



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
    (hd : ∀ i j, i≠ j → θ i ≤ θ j →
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
    (hθ : ∀ i, 0≤θ i ∧ θ i≤ Real.pi) (i j : Fin 14) (hij : i ≤ j)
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
    (hθ : ∀ i, 0≤θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (i j : Fin 14) (hij : i≠ j) (hijθ : θ i ≤ θ j) :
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

namespace A023393CertifiedHighAngles
noncomputable section
open A023393AngleTick6 A023393M5 A023393ClippedCorner

theorem tick_zero : tick 0 = 0 := by simp [tick]
theorem tick_add (a b : Int) : tick (a+b) = tick a+tick b := by
  simp only [tick,Int.cast_add,add_mul]
theorem tick_pi : tick 1000000 = Real.pi := by
  norm_num [tick]
  ring
theorem tick_half : tick 500000 = Real.pi/2 := by
  norm_num [tick]
  ring
theorem tick_nat (k : Nat) : tick (k:Int) = (k:ℝ)*Real.pi/1000000 := by
  simp only [tick,Int.cast_natCast]
  ring

theorem tick_mono : Monotone tick := by
  intro a b hab
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
    (div_nonneg Real.pi_pos.le (by norm_num))

theorem tick_sum (s : List Int) : tick s.sum = (s.map tick).sum := by
  induction s with
  | nil => exact tick_zero
  | cons a s ih => simp only [List.sum_cons,List.map_cons,tick_add,ih]

theorem chord_upper {a b z : ℝ} (ha : 0< a) (hb : 0< b)
    (h : D a b z ≤ 4) : cosarg a b ≤ z := by
  unfold cosarg
  refine (div_le_iff₀ (by positivity)).2 ?_
  unfold D at h
  nlinarith only [h]

theorem chord_lower {a b z : ℝ} (ha : 0< a) (hb : 0< b)
    (h : 4 ≤ D a b z) : z ≤ cosarg a b := by
  unfold cosarg
  refine (le_div_iff₀ (by positivity)).2 ?_
  unfold D at h
  nlinarith only [h]

theorem clipped_from_tick {a b : ℝ} {k : Nat} (ha : 0< a) (hb : 0< b)
    (hk : k≤500000) (h : D a b (gamma k)≤4) :
    tick (k:Int)≤ angular a b := by
  have h0 : 0≤ tick (k:Int) := by
    simpa only [tick_zero] using tick_mono (show (0:Int)≤(k:Int) by positivity)
  have hhalf : tick (k:Int)≤ Real.pi/2 := by
    rw [←tick_half]
    exact tick_mono (by exact_mod_cast hk)
  have hπ : tick (k:Int)≤ Real.pi := hhalf.trans (by nlinarith only [Real.pi_pos])
  have hcos : 0≤ Real.cos (tick (k:Int)) := by
    apply Real.cos_nonneg_of_mem_Icc
    change -(Real.pi/2)≤ tick (k:Int) ∧ tick (k:Int)≤ Real.pi/2
    exact ⟨by nlinarith only [Real.pi_pos,h0],hhalf⟩
  have hg : gamma k≤ Real.cos (tick (k:Int)) := by
    rw [tick_nat]
    exact tick_cosine k
  rw [←Real.arccos_cos h0 hπ]
  exact Real.arccos_le_arccos (max_le hcos ((chord_upper ha hb h).trans hg))

theorem clipped_flat_half {a b : Nat} (ha : 0< a) (hb : 0< b)
    (h : a*a+b*b≤4000000) :
    tick 500000≤ angular (rad a) (rad b) := by
  have h' : (a:ℝ)*(a:ℝ)+(b:ℝ)*(b:ℝ)≤4000000 := by exact_mod_cast h
  have hp : 0<2*rad a*rad b := by
    unfold rad
    positivity
  have hq : cosarg (rad a) (rad b)≤0 := by
    unfold cosarg
    refine div_nonpos_of_nonpos_of_nonneg ?_ hp.le
    unfold rad
    nlinarith only [h']
  rw [tick_half,angular,max_eq_left hq,Real.arccos_zero]

theorem clipped_gap {a b δ : ℝ} (ha : 0< a) (hb : 0< b)
    (hδ : 0≤δ ∧ δ≤ Real.pi)
    (h : 4≤ D a b (Real.cos δ) ∧ 4≤ D a b (-Real.cos δ)) :
    angular a b≤δ ∧ angular a b≤ Real.pi-δ := by
  have hd' : 0≤ Real.pi-δ ∧ Real.pi-δ≤ Real.pi :=
    ⟨sub_nonneg.mpr hδ.2,sub_le_self _ hδ.1⟩
  constructor
  · exact (angular_lower _ _).trans
      ((Real.arccos_le_arccos (chord_lower ha hb h.1)).trans_eq
        (Real.arccos_cos hδ.1 hδ.2))
  · have hh := chord_lower ha hb h.2
    rw [←Real.cos_pi_sub] at hh
    exact (angular_lower _ _).trans
      ((Real.arccos_le_arccos hh).trans_eq (Real.arccos_cos hd'.1 hd'.2))

theorem sorted_bound {T : TickTable} {a b k : Nat} (hT : tableOK T=true)
    (hk : 0< k) (hb : k≤ look T (min a b) (max a b)) :
    k≤1000000 ∧ D (rad a) (rad b) (gamma k)≤4 := by
  have h := read_bound hT hk hb
  rcases le_total a b with ab | ba
  · simpa only [min_eq_left ab,max_eq_right ab] using h
  · rw [min_eq_right ba,max_eq_left ba] at h
    rw [D_swap]
    exact h

theorem corner_value_ge {T : TickTable} {a b : Nat} (hT : tableOK T=true)
    (ha : 0< a) (hb : 0< b) :
    tick ((if a*a+b*b≤4000000 then 500000 else
      min 500000 (look T (min a b) (max a b))) : Nat) ≤ angular (rad a) (rad b) := by
  by_cases h : a*a+b*b≤4000000
  · rw [if_pos h]
    exact clipped_flat_half ha hb h
  · rw [if_neg h]
    let k := min 500000 (look T (min a b) (max a b))
    change tick (k:Int)≤ angular (rad a) (rad b)
    by_cases hk : k=0
    · simpa only [hk,Nat.cast_zero,tick_zero,angular] using
        Real.arccos_nonneg (max 0 (cosarg (rad a) (rad b)))
    · have H := sorted_bound hT (Nat.pos_of_ne_zero hk) (min_le_right 500000 (look T (min a b) (max a b)))
      apply clipped_from_tick (by unfold rad; positivity) (by unfold rad; positivity)
        (min_le_left _ _) H.2

theorem flat_gap {T : TickTable} {L U H k : Nat} {a b δ : ℝ}
    (hT : tableOK T=true) (ha : 0< a) (hab : a≤ b)
    (hA : rad L≤ a ∧ a≤ rad U) (hB : b≤ rad H)
    (hδ : 0≤δ ∧ δ≤ Real.pi)
    (h : 4≤ D a b (Real.cos δ) ∧ 4≤ D a b (-Real.cos δ))
    (h₀ : k≤ look T (min L H) (max L H))
    (h₁ : k≤ look T (min (min U H) H) (max (min U H) H)) :
    tick (k:Int)≤δ ∧ tick (k:Int)≤ Real.pi-δ := by
  by_cases hk : k=0
  · have hh : 0≤ Real.pi-δ := sub_nonneg.mpr hδ.2
    simpa only [hk,Nat.cast_zero,tick_zero] using And.intro hδ.1 hh
  · have R0 := sorted_bound hT (Nat.pos_of_ne_zero hk) h₀
    have R1 := sorted_bound hT (Nat.pos_of_ne_zero hk) h₁
    have hU : a≤ rad (min U H) := by
      rw [rad_min]
      exact le_min hA.2 (hab.trans hB)
    have G := ordered_box_gaps ha hab hB ⟨hA.1,hU⟩ hδ R0.1 R0.2 R1.2 h
    rw [tick_nat]
    exact ⟨G.1,by linarith only [G.2]⟩

#print axioms clipped_from_tick
#print axioms clipped_gap
#print axioms corner_value_ge
#print axioms flat_gap
end
end A023393CertifiedHighAngles


namespace A023393HighestChartCosts
open A023393CertifiedHighAngles
noncomputable section
open scoped BigOperators

abbrev Recipe := Int × List Nat

def pair (a b : Nat) : Nat := 8*min a b+max a b
def turn (b : Bool) : Int := if b then 1000000 else 0
def step (n : Nat) : Int := (n:Int)*127850
def atom (c : Int) (l : List Nat) : Recipe :=
  (c,l.mergeSort (fun a b => decide (a≤ b)))
def value (w : Nat→ℝ) (p : Recipe) : ℝ := tick p.1 + (p.2.map w).sum

theorem tick_turn (b : Bool) : tick (turn b) = if b then Real.pi else 0 := by
  cases b <;> simp [turn,tick_zero,tick_pi]

theorem tick_neg (k : Int) : tick (-k) = -tick k := by
  simp only [tick,Int.cast_neg,neg_mul]
theorem tick_sub (a b : Int) : tick (a-b) = tick a-tick b := by
  rw [sub_eq_add_neg, tick_add,tick_neg,sub_eq_add_neg]
theorem tick_mono_weight {L : List Nat} {w w' : Nat→ℝ}
    (h : ∀ i∈L,w i≤ w' i) : (L.map w).sum≤(L.map w').sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun i hi => h i (List.mem_cons_of_mem a hi))

theorem atom_value (w : Nat→ℝ) (c : Int) (l : List Nat) :
    value w (atom c l) = tick c+(l.map w).sum := by
  unfold value atom
  exact congrArg (tick c+·) ((List.mergeSort_perm _ _).map w).sum_eq

def direct (b : Nat→Nat) (i j : Nat) : Recipe :=
  if i=j then atom 0 []
  else atom (-(turn (decide (j< i)))) [pair (b i) (b j)]

def fromAnchor (b s : Nat→Nat) (j : Nat) : Recipe :=
  atom (step (s j)) [pair 6 7,pair (b j) 7]
def toAnchor (b s : Nat→Nat) (i : Nat) : Recipe :=
  atom (step (5-s i)-1000000) [pair 6 7,pair (b i) 7]
def cross (b s : Nat→Nat) (i j : Nat) : Recipe :=
  atom (step (s j-s i-1)) [pair (b i) 7,pair (b j) 7]

def detour (b g : Nat→Nat) (i j a c : Nat) : Recipe :=
  atom (-(turn (decide (g a< i)) + turn (decide (j≤ g c)) + turn (decide (g c< g a))))
    ([pair (b i) a,pair c (b j)] ++ if a=c then [] else [pair a c])

def admissible (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) : List Recipe :=
  [direct b i j] ++
  ((if i=0 ∧ 0 < j then [fromAnchor b s j] else []) ++
  ((if j=0 ∧ 0 < i then [toAnchor b s i] else []) ++
  ((if 0 < i ∧ 0 < j ∧ s i < s j then [cross b s i j] else []) ++
  (match G with
   | none => []
   | some g => (List.range 2).flatMap (fun a => (List.range 2).map (detour b g i j a))))))

/-- Only one-way consequences of actual angles are needed. The inner
phase at index zero is the marked ray; the other four phases are in order. -/
structure Core (b s : Nat→Nat) (w t : Nat→ℝ) : Prop where
  chord : ∀ i j, i<5 → j<5 → i≠ j →
    w (pair (b i) (b j)) ≤ t j-t i+tick (turn (decide (j< i)))
  bracketStart : ∀ j, 0< j → j<5 →
    tick (step (s j))+w (pair 6 7)+w (pair (b j) 7)≤ t j-t 0
  bracketStop : ∀ i, 0< i → i<5 →
    tick (step (5-s i))+w (pair 6 7)+w (pair (b i) 7)≤ t 0-t i+Real.pi
  crossing : ∀ i j, 0< i → i<5 → 0< j → j<5 → s i< s j →
    tick (step (s j-s i-1))+w (pair (b i) 7)+w (pair (b j) 7)≤ t j-t i

structure Low (b g : Nat→Nat) (w t u : Nat→ℝ) : Prop where
  fromHigh : ∀ i a, i < 5 → a < 2 →
    w (pair (b i) a) ≤ u a-t i+tick (turn (decide (g a< i)))
  toHigh : ∀ j c, j < 5 → c < 2 →
    w (pair c (b j)) ≤ t j-u c+tick (turn (decide (j≤ g c)))
  inside : ∀ a c, a<2 → c<2 → a≠ c →
    w (pair a c) ≤ u c-u a+tick (turn (decide (g c< g a)))

theorem direct_le {b s : Nat→Nat} {w t : Nat→ℝ} (H : Core b s w t)
    {i j : Nat} (hi : i<5) (hj : j<5) :
    value w (direct b i j)≤ t j-t i := by
  by_cases E : i=j
  · subst j
    simp [direct,atom_value,tick_zero]
  · have h := H.chord i j hi hj E
    simp only [direct,if_neg E,atom_value,tick_neg,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [h]

theorem detour_le {b g : Nat→Nat} {w t u : Nat→ℝ} (H : Low b g w t u)
    {i j a c : Nat} (hi : i<5) (hj : j<5) (ha : a<2) (hc : c<2) :
    value w (detour b g i j a c)≤ t j-t i := by
  by_cases E : a=c
  · subst c
    have h := H.fromHigh i a hi ha
    have h' := H.toHigh j a hj ha
    have hz : tick (turn false)=0 := by rw [show turn false=0 from rfl,tick_zero]
    have nilTail : (if a=a then ([] : List Nat) else [pair a a])=[] := if_pos rfl
    unfold detour
    rw [nilTail,List.append_nil,atom_value]
    simp [tick_neg,tick_add]
    linarith only [h,h',hz]
  · have h := H.fromHigh i a hi ha
    have h' := H.toHigh j c hj hc
    have h'' := H.inside a c ha hc E
    simp only [detour,if_neg E,atom_value,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,tick_neg,tick_add]
    linarith only [h,h',h'']

theorem admissible_le {b s : Nat→Nat} {G : Option (Nat→Nat)} {w t : Nat→ℝ}
    (H : Core b s w t)
    (L : ∀ g,G=some g → ∃ u,Low b g w t u)
    {i j : Nat} (hi : i<5) (hj : j<5) {p : Recipe}
    (hp : p∈admissible b s G i j) : value w p≤ t j-t i := by
  simp only [admissible,List.mem_append,List.mem_singleton] at hp
  rcases hp with h | (h | (h | (h | h)))
  · rw [h]
    exact direct_le H hi hj
  · by_cases hpos : i=0 ∧ 0< j
    · simp only [if_pos hpos,List.mem_singleton] at h
      rcases hpos with ⟨rfl,hj0⟩
      rw [h,fromAnchor,atom_value]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      linarith only [H.bracketStart j hj0 hj]
    · simp only [if_neg hpos,List.not_mem_nil] at h
  · by_cases hpos : j=0 ∧ 0< i
    · simp only [if_pos hpos,List.mem_singleton] at h
      rcases hpos with ⟨rfl,hi0⟩
      rw [h,toAnchor,atom_value,tick_sub,tick_pi]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      linarith only [H.bracketStop i hi0 hi]
    · simp only [if_neg hpos,List.not_mem_nil] at h
  · by_cases hpos : 0< i ∧ 0< j ∧ s i< s j
    · simp only [if_pos hpos,List.mem_singleton] at h
      rw [h,cross,atom_value]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      linarith only [H.crossing i j hpos.1 hi hpos.2.1 hj hpos.2.2]
    · simp only [if_neg hpos,List.not_mem_nil] at h
  · cases G with
    | none => simp only [List.not_mem_nil] at h
    | some g =>
      obtain ⟨u,Hu⟩ := L g rfl
      obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      exact detour_le Hu hi hj (List.mem_range.mp ha) (List.mem_range.mp hc)

/-- The names of the intermediate vertices need not be distinct. -/
inductive Walk (b s : Nat→Nat) (G : Option (Nat→Nat)) : Nat→Nat→List Recipe→Prop
  | nil (i : Nat) : Walk b s G i i []
  | cons {i j k : Nat} {p : Recipe} {w : List Recipe} :
      i<5 → j<5 → p∈admissible b s G i j →
      Walk b s G j k w → Walk b s G i k (p::w)

theorem walk_le {b s : Nat→Nat} {G : Option (Nat→Nat)} {w t : Nat→ℝ}
    (H : Core b s w t) (L : ∀ g,G=some g → ∃ u,Low b g w t u)
    {i j : Nat} {p : List Recipe} (hp : Walk b s G i j p) :
    (p.map (value w)).sum≤ t j-t i := by
  induction hp with
  | nil i => simp
  | cons hi hj hp _ ih =>
    simp only [List.map_cons,List.sum_cons]
    have h := admissible_le H L hi hj hp
    linarith only [h,ih]

theorem cycle_impossible {b s : Nat→Nat} {G : Option (Nat→Nat)} {w t : Nat→ℝ}
    (H : Core b s w t) (L : ∀ g,G=some g → ∃ u,Low b g w t u)
    {i : Nat} {p : List Recipe} (hp : Walk b s G i i p)
    (pos : 0<(p.map (value w)).sum) : False := by
  have h := walk_le H L hp
  linarith only [h,pos]

#print axioms admissible_le
#print axioms cycle_impossible
end
end A023393HighestChartCosts


namespace A023393HighestSimpleGates
open A023393CertifiedHighAngles
open scoped BigOperators

theorem tick_finset {ι : Type} (u : ι→Int) (S : Finset ι) :
    tick (∑ i∈S,u i) = ∑ i∈S,tick (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tick_zero]
  | @insert a S h ih => simp only [Finset.sum_insert h,tick_add,ih]

theorem tick_strict : StrictMono tick := by
  intro a b hab
  have h : (a:ℝ)<(b:ℝ) := by exact_mod_cast hab
  exact mul_lt_mul_of_pos_right h (div_pos Real.pi_pos (by norm_num))

theorem assignment_ticks {n : Nat} (θ : Fin (n+2)→ℝ) (u : Fin (n+2)→Int)
    (G : ∀ i j,i ≠ j → θ i ≤ θ j →
      tick (u i+u j) ≤ θ j-θ i ∧ tick (u i+u j) ≤ Real.pi-(θ j-θ i)) :
    2*(∑ i,u i) ≤ 1000000 := by
  have h := A023393Assignment.circular_assignment θ Real.pi
    (fun i => tick (u i)) (fun i => tick (u i)) (by
      intro i j he hl
      have E := G i j he hl
      rw [tick_add] at E
      exact ⟨E.1,by linarith only [E.2]⟩)
  simp only [←tick_finset,←tick_add,←tick_pi] at h
  have h' := tick_strict.le_iff_le.mp h
  linarith only [h']

def sixDual (i : Fin 6) : Int := if i=5 then -8903 else 101791
def sixRequired (i j : Fin 6) : Int := if i=5 ∨ j=5 then 92888 else 203583

theorem six_radius1_gate (θ : Fin 6→ℝ)
    (G : ∀ i j,i ≠ j → θ i ≤ θ j →
      tick (sixRequired i j) ≤ θ j-θ i ∧
      tick (sixRequired i j) ≤ Real.pi-(θ j-θ i)) : False := by
  have H : ∀ i j : Fin 6, sixDual i+sixDual j ≤ sixRequired i j := by decide +kernel
  have H' := assignment_ticks (n:=4) θ sixDual (fun i j he hl =>
    ⟨(tick_mono (H i j)).trans (G i j he hl).1,(tick_mono (H i j)).trans (G i j he hl).2⟩)
  have Q : (1000000:Int)<2*(∑ i : Fin 6,sixDual i) := by decide +kernel
  exact (not_lt_of_ge H') Q

def fourDual (i : Fin 4) : Int := if i=0 then 110898 else if i=1 then 149160 else 120000

/-- Entries are for distinct indices among two lows and two observed large axes. -/
def fourRequired (i j : Fin 4) : Int :=
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 340844
  else if i=0 ∨ j=0 then 230898
  else if i=1 ∨ j=1 then 269160
  else 247811

theorem four_radius3_gate (θ : Fin 4→ℝ)
    (G : ∀ i j,i ≠ j → θ i ≤ θ j →
      tick (fourRequired i j) ≤ θ j-θ i ∧
      tick (fourRequired i j) ≤ Real.pi-(θ j-θ i)) : False := by
  have H : ∀ (i j : Fin 4), i ≠ j →
      fourDual i+fourDual j ≤ fourRequired i j := by decide +kernel
  have H' := assignment_ticks (n:=2) θ fourDual (fun i j he hl =>
    ⟨(tick_mono (H i j he)).trans (G i j he hl).1,(tick_mono (H i j he)).trans (G i j he hl).2⟩)
  have Q : (1000000:Int)<2*(∑ i : Fin 4,fourDual i) := by decide +kernel
  exact (not_lt_of_ge H') Q

/-- One low gap can have different lower bounds on its left and right end. -/
theorem no_four_of_three_asym
    (slot : Fin 4→Fin 3) (x u v : Fin 4→ℝ) (W : Fin 4→Fin 4→ℝ)
    (lo hi cap : Fin 3→ℝ)
    (hc : ∀ k,hi k-lo k ≤ cap k)
    (hx : ∀ i,lo (slot i)+u i ≤ x i ∧ x i ≤ hi (slot i)-v i)
    (hW : ∀ i j,i ≠ j → x i ≤ x j → W i j ≤ x j-x i)
    (hover : ∀ i j,i ≠ j → slot i=slot j → cap (slot i)< u i+W i j+v j) : False := by
  have collide : ∀ i j,i ≠ j → slot i=slot j → x i ≤ x j → False := by
    intro i j he hs hxy
    have hlo := (hx i).1
    have hhi := (hx j).2
    rw [←hs] at hhi
    linarith only [hlo,hhi,hc (slot i),hW i j he hxy,hover i j he hs]
  have inj : Function.Injective slot := by
    intro i j hs
    by_contra H
    rcases le_total (x i) (x j) with Q | Q
    · exact collide i j H hs Q
    · exact collide j i (Ne.symm H) hs.symm Q
  have h := Fintype.card_le_of_injective slot inj
  norm_num at h

#print axioms six_radius1_gate
#print axioms four_radius3_gate
#print axioms no_four_of_three_asym
end A023393HighestSimpleGates


namespace A023393HighestCertificateCorners

def samples (lo hi : Nat→Nat) : List Nat→List (Nat→Nat)
  | [] => [lo]
  | i::is => (samples lo hi is).flatMap (fun x =>
      [Function.update x i (lo i),Function.update x i (hi i)])

theorem all_choices (lo hi z : Nat→Nat) (I : List Nat)
    (hz : ∀ i∈I,z i=lo i ∨ z i=hi i) :
    ∃ x∈samples lo hi I, ∀ i∈I,x i=z i := by
  induction I with
  | nil => exact ⟨lo,List.mem_cons_self ..,by simp⟩
  | cons i I ih =>
    obtain ⟨x,hx,h⟩ := ih (fun j hj => hz j (List.mem_cons_of_mem i hj))
    obtain hr | hr := hz i (List.mem_cons_self ..)
    · refine ⟨Function.update x i (lo i),List.mem_flatMap.mpr ⟨x,hx,by simp⟩,?_⟩
      intro j hj
      by_cases e : j=i
      · subst j
        simpa only [Function.update_self] using hr.symm
      · rw [Function.update_of_ne e]
        exact h _ ((List.mem_cons.mp hj).resolve_left e)
    · refine ⟨Function.update x i (hi i),List.mem_flatMap.mpr ⟨x,hx,by simp⟩,?_⟩
      intro j hj
      by_cases e : j=i
      · subst j
        simpa only [Function.update_self] using hr.symm
      · rw [Function.update_of_ne e]
        exact h _ ((List.mem_cons.mp hj).resolve_left e)

theorem endpoints_of_sample (lo hi : Nat→Nat) (I : List Nat) {x : Nat→Nat}
    (hx : x∈samples lo hi I) (i : Nat) : x i=lo i ∨ x i=hi i := by
  induction I generalizing x with
  | nil =>
    have e : x=lo := List.mem_singleton.mp hx
    rw [e]
    exact Or.inl rfl
  | cons j I ih =>
    obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
    by_cases e : i=j
    · subst i
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [Function.update_self,true_or]
      · rw [List.mem_singleton] at hx'
        subst x
        simp only [Function.update_self,or_true]
    · rcases List.mem_cons.mp hx with rfl | hx'
      · simpa only [Function.update_of_ne e] using ih hy
      · rw [List.mem_singleton] at hx'
        subst x
        simpa only [Function.update_of_ne e] using ih hy

#print axioms all_choices
#print axioms endpoints_of_sample
end A023393HighestCertificateCorners



namespace A023393HighestCertificateData
def edgeBook : Array (Int × Array Nat) := #[(0,#[19]),((-1000000),#[1,2,11]),(0,#[28]),((-1000000),#[1,2,12]),((-1000000),#[10,13]),(0,#[2,3]),(383550,#[31,47]),((-1000000),#[46]),(0,#[22]),(0,#[1,2,13]),((-1000000),#[1,4,10]),((-1000000),#[21]),(0,#[10,11]),((-1000000),#[1,5,11]),(0,#[37]),((-1000000),#[2,5]),(255700,#[31,55]),(0,#[11,12]),(0,#[29]),((-1000000),#[1,2,13]),((-1000000),#[10,12]),((-1000000),#[38]),(0,#[1,2,12]),((-1000000),#[1,5,10]),((-1000000),#[20]),((-1000000),#[2,4]),(0,#[20]),(0,#[2,6]),(0,#[2,4]),(383550,#[39,47]),(0,#[11,13]),((-1000000),#[1,3,10]),(0,#[10,12]),(255700,#[39,55]),(0,#[12,13]),((-744300),#[47,55]),((-1000000),#[10,11]),(0,#[1,2,11]),((-1000000),#[19]),((-1000000),#[2,3]),(255700,#[47,55]),((-1000000),#[30]),(511400,#[39,55]),((-488600),#[23,55]),(0,#[30]),((-1000000),#[29]),(0,#[21]),((-488600),#[39,55]),(0,#[1,2,14]),(0,#[10,13]),(0,#[11,14]),(0,#[2,5]),(0,#[38]),((-1000000),#[37]),((-1000000),#[1,2,14]),((-488600),#[31,55])]
def cycleBook : Array (Array Nat × Array Nat) := #[(#[1,2],#[0,1]),(#[1,2,3],#[0,2,3]),(#[4,1,2],#[4,5,6]),(#[4,0,1],#[7,8,9]),(#[4,1,2],#[4,0,6]),(#[3,1,2],#[10,0,2]),(#[4,1,2],#[11,12,6]),(#[2,4],#[6,13]),(#[1,2,3,4],#[5,2,14,4]),(#[1,2,3,4],#[0,2,14,4]),(#[1,2,3],#[0,2,10]),(#[1,2,3,4],#[12,2,14,11]),(#[1,2,3,4],#[12,2,14,15]),(#[0,2,3,4],#[16,17,14,7]),(#[2,1],#[1,0]),(#[1,2,3],#[0,18,19]),(#[1,2,3,4],#[5,18,14,20]),(#[4,0,1],#[21,8,22]),(#[1,2,3,4],#[0,18,14,20]),(#[3,1,2],#[23,0,18]),(#[1,2,3,4],#[12,18,14,24]),(#[1,2,3,4],#[12,18,14,25]),(#[1,2,3,4,0],#[26,17,18,7,27]),(#[1,2,3],#[26,2,1]),(#[4,1,2],#[4,28,29]),(#[1,2,3,4,0],#[28,2,30,7,8]),(#[4,1,2],#[4,26,29]),(#[3,1,2],#[31,26,2]),(#[4,1,2],#[11,32,29]),(#[4,1,2],#[15,32,29]),(#[1,2,3,4,0],#[26,17,18,7,8]),(#[1,2,3,4],#[28,2,18,4]),(#[1,2,3,4],#[26,2,18,4]),(#[1,2,3],#[26,2,31]),(#[1,2,3,4],#[32,2,18,11]),(#[1,2,3,4],#[32,2,18,15]),(#[0,2,3,4],#[33,17,18,7]),(#[0,1,2,3],#[27,26,34,35]),(#[1,2,3],#[26,14,19]),(#[1,2,3,4],#[28,14,18,36]),(#[1,4],#[37,38]),(#[1,2,3,4],#[26,14,18,36]),(#[1,2,3,4],#[32,14,18,38]),(#[1,2,3,4],#[32,14,18,39]),(#[0,1,2,3],#[8,26,34,35]),(#[0,2,3,4],#[40,18,2,21]),(#[4,0,3],#[41,42,2]),(#[2,0,1],#[43,44,0]),(#[1,2,3,4],#[0,32,14,45]),(#[1,2,3,4,0],#[0,26,34,7,44]),(#[4,2,3],#[19,26,14]),(#[1,2,3,4,0],#[5,26,34,7,44]),(#[1,2,3,4],#[12,26,14,45]),(#[4,2,3],#[23,26,14]),(#[0,1,2,3],#[44,0,46,35]),(#[2,0,1],#[47,44,2]),(#[1,2,3,4],#[2,32,46,45]),(#[1,2,3],#[2,26,31]),(#[4,0,3],#[7,48,46]),(#[1,2,3,4],#[2,26,49,45]),(#[3,4],#[46,19]),(#[1,2,3,4,0],#[2,28,46,7,50]),(#[1,2,3,4,0],#[2,28,46,7,44]),(#[1,2,3],#[2,26,1]),(#[1,2,3,4,0],#[17,26,51,7,44]),(#[3,1,2],#[1,2,26]),(#[1,2,3,4,0],#[17,26,46,7,44]),(#[0,1,2],#[52,26,43]),(#[1,2,3,4],#[26,12,18,53]),(#[3,2],#[1,0]),(#[4,2,3],#[19,0,18]),(#[1,2,3,4,0],#[26,5,18,7,52]),(#[0,1,2],#[52,26,54]),(#[2,1],#[3,26]),(#[1,2,3,4],#[32,0,18,53]),(#[4,2,3],#[23,0,18]),(#[0,1,2,3],#[52,26,46,35]),(#[0,1,2],#[52,2,55]),(#[1,2,3,4],#[2,12,46,53]),(#[1,2,3],#[2,0,10]),(#[1,2,3,4],#[2,0,49,53]),(#[1,2,3,4,0],#[2,5,46,7,52]),(#[2,3],#[0,1])]
def lowBook : Array (Array Int) := #[#[1,2,3,4,3,5,5,6,7,6,8,1],#[1,2,9,4,9,10,10,11,12,6,13,14],#[15,16,17,18,17,19,19,20,21,20,22,15],#[23,24,25,26,25,27,27,28,29,28,30,31],#[23,24,32,26,32,33,33,34,35,28,36,37],#[38,39,40,41,40,42,42,42,43,42,44,45],#[49,50,51,52,51,1,15,1,53,15,54,49],#[57,58,59,60,(-61),62,63,64,65,66,67,57],#[69,70,71,70,71,72,73,(-74),75,73,76,69],#[79,80,59,81,(-61),59,82,70,70,83,70,79]]
def leafBook : Array (Array Int) := #[#[(-1),(-2),(-3),(-4),(-5),(-6),46,47,48,(-7),55,56,(-8),68,(-9),77,78,(-10)]]
end A023393HighestCertificateData


namespace A023393HighestIntegerEvaluator
open A023393M5 A023393HighestCertificateData
open A023393HighestCertificateCorners

structure RadialBox where
  lo : Nat → Nat
  hi : Nat → Nat

def first (k : Nat) : Nat := k/8
def second (k : Nat) : Nat := k%8

def sortedTick (T : TickTable) (a b : Nat) : Nat :=
  look T (min a b) (max a b)

def flatTick (T : TickTable) (B : RadialBox) (p : Nat) : Nat :=
  let a := first p
  let b := second p
  let hi := B.hi b
  min (sortedTick T (B.lo a) hi) (sortedTick T (min (B.hi a) hi) hi)

def near (a b : Nat) : Bool := decide (a ≤ b+2000 ∧ b ≤ a+2000)

def stable (B : RadialBox) (p : Nat) : Bool :=
  near (B.lo (first p)) (B.hi (second p)) &&
    near (B.hi (first p)) (B.lo (second p))

def atCorner (T : TickTable) (B : RadialBox) (x : Nat → Nat) (p : Nat) : Nat :=
  if stable B p then
    let a := x (first p)
    let b := x (second p)
    if a*a+b*b ≤ 4000000 then 500000 else min 500000 (sortedTick T a b)
  else flatTick T B p

def recipe (weight : Nat → Nat) (i : Nat) : Int :=
  let e := edgeBook[i]?.getD (0,#[])
  e.1 + (e.2.toList.map fun k => (weight k : Int)).sum

def edgesOf (i : Nat) : Array Nat :=
  (cycleBook[i]?.getD (#[],#[])).2

def cycleCost (weight : Nat → Nat) (i : Nat) : Int :=
  ((edgesOf i).toList.map (recipe weight)).sum

def support (B : RadialBox) (i : Nat) : List Nat :=
  let terms := (edgesOf i).toList.flatMap (fun j => (edgeBook[j]?.getD (0,#[])).2.toList)
  let variableTerms := terms.filter (stable B)
  let coords := variableTerms.flatMap (fun p => [first p,second p])
  (coords.filter (fun k => decide (B.lo k ≠ B.hi k))).eraseDups

def checkedFlat (T : TickTable) (B : RadialBox) (i : Nat) : Bool :=
  decide (0 < cycleCost (flatTick T B) i)

def checkedCorner (T : TickTable) (B : RadialBox) (i : Nat) : Bool :=
  (samples B.lo B.hi (support B i)).all (fun x =>
    decide (0 < cycleCost (atCorner T B x) i))

/-- A low-case row uses positive references for flat, negative
references for corner. Zero is invalid. -/
def checkedLow (T : TickTable) (B : RadialBox) (code : Int) : Bool :=
  if code > 0 then checkedFlat T B (code.natAbs-1)
  else if code < 0 then checkedCorner T B (code.natAbs-1)
  else false

/-- The zero cases are geometric adjacency gates and must be
checked by the separate shape guard, not by this arithmetic layer. -/
def costChecks (T : TickTable) (B : RadialBox) (i : Nat) : Bool :=
  (leafBook[i]?.getD #[]).toList.all (fun c =>
    if c>0 then checkedFlat T B (c.natAbs-1)
    else if c<0 then
      (lowBook[c.natAbs-1]?.getD #[]).toList.all (checkedLow T B)
    else true)

end A023393HighestIntegerEvaluator



namespace A023393FastPackedGraph
open A023393HighestChartCosts

def atomFast (c : Int) (l : List Nat) : Recipe :=
  (c,l.insertionSort (fun a b => a≤ b))

theorem atomFast_eq (c : Int) (l : List Nat) : atomFast c l=atom c l := by
  unfold atomFast atom
  rw [List.mergeSort_eq_insertionSort (fun a b : Nat => a≤ b)]

def directFast (b : Nat→Nat) (i j : Nat) : Recipe :=
  if i=j then atomFast 0 []
  else atomFast (-(turn (decide (j< i)))) [pair (b i) (b j)]

def fromAnchorFast (b s : Nat→Nat) (j : Nat) : Recipe :=
  atomFast (step (s j)) [pair 6 7,pair (b j) 7]
def toAnchorFast (b s : Nat→Nat) (i : Nat) : Recipe :=
  atomFast (step (5-s i)-1000000) [pair 6 7,pair (b i) 7]
def crossFast (b s : Nat→Nat) (i j : Nat) : Recipe :=
  atomFast (step (s j-s i-1)) [pair (b i) 7,pair (b j) 7]

def detourFast (b g : Nat→Nat) (i j a c : Nat) : Recipe :=
  atomFast (-(turn (decide (g a< i)) + turn (decide (j≤ g c)) + turn (decide (g c< g a))))
    ([pair (b i) a,pair c (b j)] ++ if a=c then [] else [pair a c])

def admissibleFast (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) : List Recipe :=
  [directFast b i j] ++
  ((if i=0 ∧ 0 < j then [fromAnchorFast b s j] else []) ++
  ((if j=0 ∧ 0 < i then [toAnchorFast b s i] else []) ++
  ((if 0 < i ∧ 0 < j ∧ s i < s j then [crossFast b s i j] else []) ++
  (match G with
   | none => []
   | some g => (List.range 2).flatMap (fun a => (List.range 2).map (detourFast b g i j a))))))


theorem directFast_eq (b : Nat→Nat) (i j : Nat) : directFast b i j=direct b i j := by
  simp only [directFast,direct,atomFast_eq]
theorem fromAnchorFast_eq (b s : Nat→Nat) (j : Nat) : fromAnchorFast b s j=fromAnchor b s j := by
  simp only [fromAnchorFast,fromAnchor,atomFast_eq]
theorem toAnchorFast_eq (b s : Nat→Nat) (i : Nat) : toAnchorFast b s i=toAnchor b s i := by
  simp only [toAnchorFast,toAnchor,atomFast_eq]
theorem crossFast_eq (b s : Nat→Nat) (i j : Nat) : crossFast b s i j=cross b s i j := by
  simp only [crossFast,cross,atomFast_eq]
theorem detourFast_eq (b g : Nat→Nat) (i j a c : Nat) : detourFast b g i j a c=detour b g i j a c := by
  simp only [detourFast,detour,atomFast_eq]

theorem admissibleFast_eq (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) :
    admissibleFast b s G i j=admissible b s G i j := by
  cases G with
  | none => simp only [admissibleFast,admissible,directFast_eq,fromAnchorFast_eq,toAnchorFast_eq,crossFast_eq]
  | some g =>
    have H : (List.range 2).flatMap
          (fun a => (List.range 2).map (detourFast b g i j a)) =
        (List.range 2).flatMap
          (fun a => (List.range 2).map (detour b g i j a)) :=
      List.flatMap_congr (fun a _ => List.map_congr_left (fun c _ => detourFast_eq b g i j a c))
    simp only [admissibleFast,admissible,directFast_eq,fromAnchorFast_eq,toAnchorFast_eq,crossFast_eq,H]

#print axioms atomFast_eq
#print axioms admissibleFast_eq
end A023393FastPackedGraph

namespace A023393HighestPackedSoundness
open A023393HighestCertificateData A023393HighestIntegerEvaluator
open A023393HighestChartCosts A023393CertifiedHighAngles

def readRecipe (i : Nat) : Recipe :=
  let e := edgeBook[i]?.getD (0,#[])
  (e.1,e.2.toList)

def readCycle (i : Nat) : List Recipe :=
  ((cycleBook[i]?.getD (#[],#[])).2.toList).map readRecipe

def goodPair (p : Nat) : Bool := decide (p/8 < p%8 ∧ p/8<8)

def checkOne (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j e : Nat) : Bool :=
  decide (i<5 ∧ j<5 ∧ e< edgeBook.size) &&
    (readRecipe e).2.all goodPair &&
    (A023393FastPackedGraph.admissibleFast b s G i j).any (fun q => decide (readRecipe e=q))

def checkPath (b s : Nat→Nat) (G : Option (Nat→Nat)) (v : Nat) :
    Nat→List Nat→List Nat→Bool
  | u, [], [] => decide (u=v)
  | u, j::js, e::es => checkOne b s G u j e && checkPath b s G v j js es
  | _, _, _ => false

def checkCycle (b s : Nat→Nat) (G : Option (Nat→Nat)) (i : Nat) : Bool :=
  match cycleBook[i]? with
  | none => false
  | some (vs,es) =>
    match vs.toList with
    | [] => false
    | v::js => checkPath b s G v v (js++[v]) es.toList

theorem checkOne_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {i j e : Nat}
    (h : checkOne b s G i j e=true) :
    i<5 ∧ j<5 ∧ e< edgeBook.size ∧
    (∀ p∈(readRecipe e).2, p/8< p%8 ∧ p/8<8) ∧
    readRecipe e∈admissible b s G i j := by
  simp only [checkOne,A023393FastPackedGraph.admissibleFast_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : ∃ q∈admissible b s G i j, (decide (readRecipe e=q))=true :=
    List.any_eq_true.mp h.2
  obtain ⟨q,hq,eq⟩ := hh
  have E : readRecipe e=q := of_decide_eq_true eq
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,
    fun p hp => of_decide_eq_true ((List.all_eq_true.mp h.1.2) p hp),E.symm ▸ hq⟩

theorem checkPath_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {v : Nat}
    (js es : List Nat) {u : Nat} (h : checkPath b s G v u js es=true) :
    Walk b s G u v (es.map readRecipe) ∧
      ∀ q∈es.map readRecipe, ∀ p∈q.2, p/8< p%8 ∧ p/8<8 := by
  induction js generalizing es u with
  | nil =>
    cases es with
    | nil =>
      have hu : u=v := of_decide_eq_true h
      subst u
      exact ⟨Walk.nil _,by simp⟩
    | cons e es => simp [checkPath] at h
  | cons j js ih =>
    cases es with
    | nil => simp [checkPath] at h
    | cons e es =>
      have hh : checkOne b s G u j e=true ∧ checkPath b s G v j js es=true := by
        simpa only [checkPath,Bool.and_eq_true] using h
      have h0 := checkOne_valid hh.1
      have h1 := ih es hh.2
      refine ⟨Walk.cons h0.1 h0.2.1 h0.2.2.2.2 h1.1,?_⟩
      intro q hq p hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h0.2.2.2.1 p hp
      · exact h1.2 q hq p hp

theorem checkCycle_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {i : Nat}
    (h : checkCycle b s G i=true) :
    (∃ v, Walk b s G v v (readCycle i)) ∧
      ∀ q∈readCycle i,∀ p∈q.2,p/8< p%8 ∧ p/8<8 := by
  cases he : cycleBook[i]? with
  | none => simp only [checkCycle,he,Bool.false_eq_true] at h
  | some C =>
    cases C with
    | mk a e =>
      cases ha : a.toList with
      | nil => simp only [checkCycle,he,ha,Bool.false_eq_true] at h
      | cons v js =>
        have hp := checkPath_valid (js++[v]) e.toList (show checkPath b s G v v (js++[v]) e.toList=true by
          simpa only [checkCycle,he,ha] using h)
        simpa [readCycle,he] using And.intro (show ∃ p, Walk b s G p p (e.toList.map readRecipe) from ⟨v,hp.1⟩) hp.2

theorem one_raw_value (z : Nat→Nat) (r : Recipe) :
    value (fun i => tick (z i:Int)) r =
      tick (r.1+(r.2.map (fun i => (z i:Int))).sum) := by
  simp only [value,tick_add,tick_sum,List.map_map,Function.comp_def]

theorem raw_total (z : Nat→Nat) (r : List Recipe) :
    (r.map (value (fun i => tick (z i:Int)))).sum =
      tick ((r.map (fun e => e.1+(e.2.map (fun j => (z j:Int))).sum)).sum) := by
  induction r with
  | nil => simp only [List.map_nil,List.sum_nil,tick_zero]
  | cons e r ih => simp only [List.map_cons,List.sum_cons,tick_add,one_raw_value,ih]

theorem cost_is_raw (z : Nat→Nat) (i : Nat) :
    (readCycle i |>.map (value (fun p => tick (z p:Int)))).sum =
      tick (cycleCost z i) := by
  rw [raw_total]
  unfold readCycle cycleCost edgesOf
  rw [List.map_map]
  apply congrArg tick
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rfl

theorem valid_positive_flat {b s : Nat→Nat} {G : Option (Nat→Nat)} (z : Nat→Nat) (i : Nat)
    (hc : checkCycle b s G i=true) (hp : 0< cycleCost z i)
    {t : Nat→ℝ}
    (H : Core b s (fun p => tick (z p:Int)) t)
    (L : ∀ g,G=some g → ∃ u, Low b g (fun p => tick (z p:Int)) t u) : False := by
  obtain ⟨⟨v,hv⟩,_⟩ := checkCycle_valid hc
  apply cycle_impossible H L hv
  rw [cost_is_raw]
  exact tick_pos hp

#print axioms checkPath_valid
#print axioms checkCycle_valid
#print axioms valid_positive_flat
end A023393HighestPackedSoundness


namespace A023393HighestPersistentCuts
open A023393HighestCertificateData A023393HighestIntegerEvaluator
open A023393HighestPackedSoundness A023393HighestChartCosts A023393CertifiedHighAngles
open A023393HighestCornerBridge A023393HighestCertificateCorners
open A023393ClippedCorner A023393M5
noncomputable section
open Set

def fstIdx (p : Nat) : Fin 8 := ⟨p/8%8,Nat.mod_lt _ (by decide)⟩
def sndIdx (p : Nat) : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩

theorem fst_value {p : Nat} (hp : p/8 < 8) : (fstIdx p).val=p/8 :=
  Nat.mod_eq_of_lt hp
theorem snd_value (p : Nat) : (sndIdx p).val=p%8 := rfl

def loLog (B : RadialBox) (j : Fin 8) : ℝ := Real.log (rad (B.lo j.val))
def hiLog (B : RadialBox) (j : Fin 8) : ℝ := Real.log (rad (B.hi j.val))

def piece (T : TickTable) (B : RadialBox) (p : Nat) : Piece (Fin 8) :=
  if stable B p then .chord (fstIdx p) (sndIdx p) else .constant (tick (flatTick T B p:Int))

def pieces (T : TickTable) (B : RadialBox) (ds : List Recipe) : List (Piece (Fin 8)) :=
  ds.flatMap (fun q => q.2.map (piece T B))

def constant (ds : List Recipe) : ℝ := tick ((ds.map Prod.fst).sum)

theorem score_exact (T : TickTable) (B : RadialBox) (ds : List Recipe) (y : Fin 8→ℝ) :
    score (constant ds) (pieces T B ds) y =
      (ds.map (value (fun p => (piece T B p).value y))).sum := by
  induction ds with
  | nil => simp only [score,constant,pieces,List.map_nil,List.flatMap_nil,List.sum_nil,tick_zero,zero_add]
  | cons a ds ih =>
    simp only [score,constant,pieces,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append,List.map_map,Function.comp_def,tick_add,value] at ih ⊢
    linarith only [ih]

theorem radius_pos_of_box {B : RadialBox}
    (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i) (i : Fin 8) :
    0 < rad (B.lo i.val) ∧ 0 < rad (B.hi i.val) := by
  have h := P i.val i.isLt
  have h' := h.1.trans_le h.2
  have hl : (0:ℝ)<(B.lo i.val:ℝ) := by exact_mod_cast h.1
  have hh : (0:ℝ)<(B.hi i.val:ℝ) := by exact_mod_cast h'
  unfold rad
  exact ⟨div_pos hl (by norm_num),div_pos hh (by norm_num)⟩

theorem log_box_values {B : RadialBox} (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i)
    {y : Fin 8→ℝ} (hy : InBox (loLog B) (hiLog B) y) (i : Fin 8) :
    rad (B.lo i.val) ≤ Real.exp (y i) ∧ Real.exp (y i) ≤ rad (B.hi i.val) := by
  have h := hy i
  have p := radius_pos_of_box P i
  change Real.log (rad (B.lo i.val)) ≤ y i ∧ y i ≤ Real.log (rad (B.hi i.val)) at h
  exact ⟨by simpa only [Real.exp_log p.1] using Real.exp_le_exp.mpr h.1,
    by simpa only [Real.exp_log p.2] using Real.exp_le_exp.mpr h.2⟩

theorem from_log_valid {B : RadialBox} {T : TickTable}
    (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i) (p : Nat)
    (pg : p/8 < p%8 ∧ p/8 < 8) :
    (piece T B p).Valid (loLog B) (hiLog B) := by
  by_cases hp : stable B p=true
  · simp only [piece,if_pos hp,Piece.Valid]
    constructor
    · intro h
      have H := congrArg Fin.val h
      rw [fst_value pg.2,snd_value] at H
      exact (ne_of_lt pg.1) H
    · intro y hy
      have C := hp
      simp only [stable,near,Bool.and_eq_true,first,second] at C
      have C₀ := of_decide_eq_true C.1
      have C₁ := of_decide_eq_true C.2
      apply stable_of_bounds (log_box_values P hy _) (log_box_values P hy _)
      · simp only [fst_value pg.2,snd_value,rad]
        have H : (B.hi (p/8):ℝ) ≤ (B.lo (p%8):ℝ)+2000 := by exact_mod_cast C₁.1
        linarith only [H]
      · simp only [fst_value pg.2,snd_value,rad]
        have H : (B.hi (p%8):ℝ) ≤ (B.lo (p/8):ℝ)+2000 := by exact_mod_cast C₀.2
        linarith only [H]
  · simp only [piece,if_neg hp,Piece.Valid]

theorem support_tracks {B : RadialBox} {i : Nat} {e : Recipe} {p k : Nat}
    (he : e∈readCycle i) (hp : p∈e.2) (hs : stable B p=true)
    (hk : k=p/8 ∨ k=p%8) (H : B.lo k ≠ B.hi k) : k∈support B i := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have hJ : j ∈ (edgesOf i).toList := hj
  have hP : p∈((edgesOf i).toList.flatMap (fun j => (edgeBook[j]?.getD (0,#[])).2.toList)) :=
    List.mem_flatMap.mpr ⟨j,hJ,hp⟩
  unfold support
  apply List.mem_eraseDups.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨hP,hs⟩,?_⟩,decide_eq_true H⟩
  simpa [first,second] using hk

theorem endpoint_matches {B : RadialBox} {i : Nat} {e : Recipe} {p k : Nat}
    (he : e∈readCycle i) (hp : p∈e.2) (hs : stable B p=true)
    (hk : k=p/8 ∨ k=p%8) {x z : Nat→Nat}
    (hxy : ∀ j∈support B i,x j=z j)
    (hx : x k=B.lo k ∨ x k=B.hi k) (hz : z k=B.lo k ∨ z k=B.hi k) :
    x k=z k := by
  by_cases H : B.lo k=B.hi k
  · rcases hx with X | X <;> rcases hz with Z | Z <;> rw [X,Z] <;> first | rfl | exact H | exact H.symm
  · exact hxy k (support_tracks he hp hs hk H)

theorem lift_recipe_pointwise {w w' : Nat→ℝ} {q : Recipe}
    (h : ∀ p∈q.2,w p ≤ w' p) : value w q ≤ value w' q :=
  add_le_add (le_refl _) (tick_mono_weight h)

theorem lift_full_score {w w' : Nat→ℝ} {ds : List Recipe}
    (h : ∀ q∈ds,∀ p∈q.2,w p ≤ w' p) :
    (ds.map (value w)).sum ≤ (ds.map (value w')).sum := by
  induction ds with
  | nil => simp
  | cons q ds ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (lift_recipe_pointwise (h q (List.mem_cons_self ..)))
      (ih fun e he => h e (List.mem_cons_of_mem q he))

theorem certify_corner_positive {T : TickTable} {B : RadialBox} {i : Nat}
    (ht : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i)
    (hg : ∀ e∈readCycle i,∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8)
    (hc : checkedCorner T B i=true)
    {y : Fin 8→ℝ} (hy : InBox (loLog B) (hiLog B) y) :
    0 < (readCycle i |>.map (value (fun p => (piece T B p).value y))).sum := by
  rw [←score_exact]
  apply positive_of_corners _ _ _ _ _ hy ?_ ?_
  · intro e he
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact from_log_valid P p (hg q hq p hp)
  · intro Y _ corner
    let z (j : Nat) : Nat :=
      if hj : j < 8 then
        if Y ⟨j,hj⟩=loLog B ⟨j,hj⟩ then B.lo j else B.hi j
      else B.lo j
    have hz (j : Nat) : z j=B.lo j ∨ z j=B.hi j := by
      unfold z
      split
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inl rfl
    have eqZ (j : Fin 8) : Real.exp (Y j)=rad (z j.val) := by
      have hj := radius_pos_of_box P j
      dsimp only [z]
      rw [dif_pos j.isLt]
      by_cases e : Y j=loLog B j
      · rw [if_pos e,e,loLog,Real.exp_log hj.1]
      · have e' := (corner j).resolve_left e
        rw [if_neg e,e',hiLog,Real.exp_log hj.2]
    obtain ⟨x,hx,hxZ⟩ := all_choices B.lo B.hi z (support B i) (fun j _ => hz j)
    have hc' : decide (0 < cycleCost (atCorner T B x) i)=true := by
      exact (List.all_eq_true.mp hc) _ hx
    have h0 := tick_pos (of_decide_eq_true hc')
    rw [←cost_is_raw] at h0
    rw [score_exact]
    refine h0.trans_le (lift_full_score ?_)
    intro e he p hp
    by_cases hStable : stable B p=true
    · have pp := hg e he p hp
      have H0 : x (p/8)=z (p/8) := endpoint_matches he hp hStable (Or.inl rfl)
        hxZ (endpoints_of_sample _ _ _ hx _) (hz _)
      have H1 : x (p%8)=z (p%8) := endpoint_matches he hp hStable (Or.inr rfl)
        hxZ (endpoints_of_sample _ _ _ hx _) (hz _)
      simp only [atCorner,piece,if_pos hStable,Piece.value,eqZ,fst_value pp.2,snd_value,
        first,second,H0,H1]
      have zp (k : Nat) (hk : k < 8) : 0 < z k := by
        rcases hz k with Q | Q
        · rw [Q]
          exact (P k hk).1
        · rw [Q]
          exact (P k hk).1.trans_le (P k hk).2
      exact corner_value_ge ht (zp _ pp.2) (zp _ (Nat.mod_lt _ (by decide)))
    · simp only [atCorner,piece,if_neg hStable,Piece.value,le_refl]

#print axioms from_log_valid
#print axioms certify_corner_positive
end
end A023393HighestPersistentCuts




namespace A023393SortedAtlas

/-- Four strictly ordered ordinary slots, no three consecutive, and
one occupied slot isolated. An isolated slot forces at least one of
the two outer separations to be at least two. -/
theorem only_three {a b c d : Nat} (hab : a< b) (hbc : b< c) (hcd : c< d)
    (hd : d< 6) (n₁ : b≠ a+1 ∨ c≠ b+1) (n₂ : c≠ b+1 ∨ d≠ c+1)
    (iso : a+1< b ∨ c+1< d) :
    [a,b,c,d]=[0,1,3,5] ∨ [a,b,c,d]=[0,2,3,5] ∨ [a,b,c,d]=[0,2,4,5] := by
  have H : (a=0 ∧ b=1 ∧ c=3 ∧ d=5) ∨ (a=0 ∧ b=2 ∧ c=3 ∧ d=5) ∨
      (a=0 ∧ b=2 ∧ c=4 ∧ d=5) := by omega
  rcases H with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem outer_separation_from_isolation {a b c d : Nat}
    (I : a+1< b ∨ (a+1< b ∧ b+1< c) ∨ (b+1< c ∧ c+1< d) ∨ c+1< d) :
    a+1< b ∨ c+1< d := by omega

def shapeAtlas : List (List Nat × List Nat) :=
  [
    ([6,2,3,4,5],[0,0,1,3,5]),([6,2,3,4,5],[0,0,2,3,5]),
    ([6,2,3,5,4],[0,0,1,3,5]),([6,2,4,3,5],[0,0,1,3,5]),
    ([6,2,4,3,5],[0,0,2,3,5]),([6,2,4,5,3],[0,0,1,3,5]),
    ([6,2,5,3,4],[0,0,2,4,5]),([6,2,5,4,3],[0,0,2,4,5]),
    ([6,3,2,4,5],[0,0,1,3,5]),([6,3,2,4,5],[0,0,2,3,5]),
    ([6,3,2,5,4],[0,0,1,3,5]),([6,3,4,2,5],[0,0,1,3,5]),
    ([6,3,4,2,5],[0,0,2,3,5]),([6,4,2,3,5],[0,0,1,3,5]),
    ([6,4,2,3,5],[0,0,2,3,5]),([6,4,2,5,3],[0,0,1,3,5]),
    ([6,4,3,2,5],[0,0,1,3,5]),([6,4,3,2,5],[0,0,2,3,5])]

def labels (a b c d : Fin 4) : List Nat := [a.val+2,b.val+2,c.val+2,d.val+2]
def neighbor (a b : Nat) : Bool := decide (a+1=b ∨ b+1=a)

def eligible (slots p : List Nat) : Bool :=
  let j := p.idxOf 5
  decide (p.Nodup ∧ p.idxOf 2< j) &&
    (List.range 4).all (fun k => if k=j then true else
      !(neighbor (slots[k]?.getD 0) (slots[j]?.getD 0)))

theorem atlas_A : ∀ a b c d : Fin 4,
    eligible [0,1,3,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,1,3,5])∈shapeAtlas := by decide +kernel
theorem atlas_B : ∀ a b c d : Fin 4,
    eligible [0,2,3,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,2,3,5])∈shapeAtlas := by decide +kernel
theorem atlas_C : ∀ a b c d : Fin 4,
    eligible [0,2,4,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,2,4,5])∈shapeAtlas := by decide +kernel

theorem covered {slots : List Nat} (a b c d : Fin 4)
    (shape : slots=[0,1,3,5] ∨ slots=[0,2,3,5] ∨ slots=[0,2,4,5])
    (h : eligible slots (labels a b c d)=true) :
    (6::labels a b c d,0::slots)∈shapeAtlas := by
  rcases shape with H | H | H
  · subst slots
    exact atlas_A a b c d h
  · subst slots
    exact atlas_B a b c d h
  · subst slots
    exact atlas_C a b c d h

def lowAtlas : List (Nat × Nat) :=
  [(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,4),(3,0),(3,1),(3,4),(4,1),(4,2)]

theorem atlas_counts : shapeAtlas.length=18 ∧ shapeAtlas.Nodup ∧ lowAtlas.length=12 ∧ lowAtlas.Nodup :=
  by decide +kernel

#print axioms only_three
#print axioms covered
#print axioms atlas_counts
end A023393SortedAtlas


namespace A023393SelectedEdgeWalk
open A023393HighestChartCosts A023393FastPackedGraph A023393HighestPackedSoundness

/-- Little-endian base-64 tokens followed by a leading sentinel 1.
Each token 8*v+k chooses the kth canonical edge leaving v. A small
fuel bound is checked, so no malformed token can produce a proof. -/
def tokens (p : Nat) : Nat → Option (List Nat)
  | 0 => if p = 1 then some [] else none
  | f+1 => if p = 1 then some [] else (tokens (p/64) f).map (fun xs => p%64::xs)

def select (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j k : Nat) : Option Recipe :=
  if i < 5 ∧ j < 5 then
    match (admissibleFast b s G i j)[k]? with
    | none => none
    | some e => if e.2.all goodPair then some e else none
  else none

def readTail (b s : Nat→Nat) (G : Option (Nat→Nat)) (v : Nat) :
    Nat → List Nat → Option (List Recipe)
  | u, [] => (select b s G (u/8) v (u%8)).map (fun e => [e])
  | u, j::js => (select b s G (u/8) (j/8) (u%8)).bind (fun e =>
      (readTail b s G v j js).map (fun es => e::es))

def read (b s : Nat→Nat) (G : Option (Nat→Nat)) (z : Nat) : Option (List Recipe) :=
  match tokens z 8 with
  | some (u::us) => readTail b s G (u/8) u us
  | _ => none

theorem select_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {i j k : Nat} {e : Recipe}
    (H : select b s G i j k=some e) :
    i < 5 ∧ j < 5 ∧ e∈admissible b s G i j ∧
      ∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8 := by
  by_cases h : i < 5 ∧ j < 5
  · cases he : (admissibleFast b s G i j)[k]? with
    | none => simp only [select,if_pos h,he,reduceCtorEq] at H
    | some r =>
      by_cases hr : r.2.all goodPair=true
      · have E : r=e := Option.some.inj (by simpa only [select,he,if_pos h,if_pos hr] using H)
        subst r
        obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp he
        have member : e∈admissibleFast b s G i j := eq ▸ List.getElem_mem hk
        rw [admissibleFast_eq] at member
        exact ⟨h.1,h.2,member,fun p hp => of_decide_eq_true (List.all_eq_true.mp hr p hp)⟩
      · simp only [select,if_pos h,he,if_neg hr,reduceCtorEq] at H
  · simp only [select,if_neg h,reduceCtorEq] at H

theorem readTail_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {v : Nat} (js : List Nat)
    {u : Nat} {es : List Recipe} (H : readTail b s G v u js=some es) :
    Walk b s G (u/8) v es ∧ ∀ e∈es,∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8 := by
  induction js generalizing u es with
  | nil =>
    change (select b s G (u/8) v (u%8)).map (fun e => [e])=some es at H
    obtain ⟨e,U,rfl⟩ := Option.map_eq_some_iff.mp H
    have A := select_valid U
    refine ⟨Walk.cons A.1 A.2.1 A.2.2.1 (Walk.nil _),?_⟩
    intro x hx
    have X := List.mem_singleton.mp hx
    subst x
    exact A.2.2.2
  | cons j js ih =>
    change (select b s G (u/8) (j/8) (u%8)).bind
      (fun e => (readTail b s G v j js).map (fun es => e::es))=some es at H
    obtain ⟨e,U,V⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨as,T,rfl⟩ := Option.map_eq_some_iff.mp V
    have A := select_valid U
    have B := ih T
    refine ⟨Walk.cons A.1 A.2.1 A.2.2.1 B.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact A.2.2.2
    · exact B.2 _ hx

theorem read_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {z : Nat} {es : List Recipe}
    (H : read b s G z=some es) :
    (∃ v,Walk b s G v v es) ∧ ∀ e∈es,∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8 := by
  cases E : tokens z 8 with
  | none => simp only [read,E,reduceCtorEq] at H
  | some xs =>
    cases xs with
    | nil => simp only [read,E,reduceCtorEq] at H
    | cons u us =>
      have Q := readTail_valid us (show readTail b s G (u/8) u us=some es by
        simpa only [read,E] using H)
      exact ⟨⟨u/8,Q.1⟩,Q.2⟩

def rawCost (w : Nat→Nat) (ds : List Recipe) : Int :=
  (ds.map (fun d => d.1+(d.2.map (fun p => (w p:Int))).sum)).sum

theorem checked_flat {b s : Nat→Nat} {G : Option (Nat→Nat)} {z : Nat} {es : List Recipe}
    (H : read b s G z=some es) (ticks : Nat→Nat) (pos : 0 < rawCost ticks es)
    {t : Nat→ℝ} (C : Core b s (fun i => A023393CertifiedHighAngles.tick (ticks i:Int)) t)
    (L : ∀ g,G=some g → ∃ u,Low b g (fun i => A023393CertifiedHighAngles.tick (ticks i:Int)) t u) : False := by
  obtain ⟨⟨v,W⟩,_⟩ := read_valid H
  apply cycle_impossible C L W
  rw [raw_total]
  exact A023393CertifiedHighAngles.tick_pos pos

#print axioms select_valid
#print axioms read_valid
#print axioms checked_flat
end A023393SelectedEdgeWalk

namespace A023393SelectedCornerWalk
open A023393HighestChartCosts A023393CertifiedHighAngles A023393HighestIntegerEvaluator
open A023393HighestCertificateCorners A023393HighestPackedSoundness
open A023393HighestPersistentCuts A023393SelectedEdgeWalk A023393ClippedCorner
open A023393M5 A023393HighestCornerBridge
noncomputable section

def supportFor (B : RadialBox) (es : List Recipe) : List Nat :=
  let terms := es.flatMap Prod.snd
  let variableTerms := terms.filter (stable B)
  let coords := variableTerms.flatMap (fun p => [first p,second p])
  (coords.filter (fun k => decide (B.lo k ≠ B.hi k))).eraseDups

def checksCorners (T : TickTable) (B : RadialBox) (es : List Recipe) : Bool :=
  (samples B.lo B.hi (supportFor B es)).all (fun x =>
    decide (0 < rawCost (atCorner T B x) es))

theorem support_tracks_recipe {B : RadialBox} {es : List Recipe} {e : Recipe} {p k : Nat}
    (he : e∈es) (hp : p∈e.2) (hs : stable B p=true)
    (hk : k=p/8 ∨ k=p%8) (H : B.lo k ≠ B.hi k) : k∈supportFor B es := by
  have hP : p∈es.flatMap Prod.snd := List.mem_flatMap.mpr ⟨e,he,hp⟩
  unfold supportFor
  apply List.mem_eraseDups.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨hP,hs⟩,?_⟩,decide_eq_true H⟩
  simpa [first,second] using hk

theorem endpoint_matches {B : RadialBox} {es : List Recipe} {e : Recipe} {p k : Nat}
    (he : e∈es) (hp : p∈e.2) (hs : stable B p=true)
    (hk : k=p/8 ∨ k=p%8) {x z : Nat→Nat}
    (hxy : ∀ j∈supportFor B es,x j=z j)
    (hx : x k=B.lo k ∨ x k=B.hi k) (hz : z k=B.lo k ∨ z k=B.hi k) :
    x k=z k := by
  by_cases H : B.lo k=B.hi k
  · rcases hx with X | X <;> rcases hz with Z | Z <;> rw [X,Z] <;> first | rfl | exact H | exact H.symm
  · exact hxy k (support_tracks_recipe he hp hs hk H)

theorem certify_corner_positive {T : TickTable} {B : RadialBox} {es : List Recipe}
    (ht : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i)
    (hg : ∀ e∈es,∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8)
    (hc : checksCorners T B es=true)
    {y : Fin 8→ℝ} (hy : InBox (loLog B) (hiLog B) y) :
    0 < (es |>.map (value (fun p => (piece T B p).value y))).sum := by
  rw [←score_exact]
  apply positive_of_corners _ _ _ _ _ hy ?_ ?_
  · intro e he
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact from_log_valid P p (hg q hq p hp)
  · intro Y _ corner
    let z (j : Nat) : Nat :=
      if hj : j < 8 then
        if Y ⟨j,hj⟩=loLog B ⟨j,hj⟩ then B.lo j else B.hi j
      else B.lo j
    have hz (j : Nat) : z j=B.lo j ∨ z j=B.hi j := by
      unfold z
      split
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inl rfl
    have eqZ (j : Fin 8) : Real.exp (Y j)=rad (z j.val) := by
      have hj := radius_pos_of_box P j
      dsimp only [z]
      rw [dif_pos j.isLt]
      by_cases e : Y j=loLog B j
      · rw [if_pos e,e,loLog,Real.exp_log hj.1]
      · have e' := (corner j).resolve_left e
        rw [if_neg e,e',hiLog,Real.exp_log hj.2]
    obtain ⟨x,hx,hxZ⟩ := all_choices B.lo B.hi z (supportFor B es) (fun j _ => hz j)
    have hc' : decide (0 < rawCost (atCorner T B x) es)=true := by
      exact (List.all_eq_true.mp hc) _ hx
    have h0 := tick_pos (of_decide_eq_true hc')
    unfold A023393SelectedEdgeWalk.rawCost at h0
    rw [←raw_total] at h0
    rw [score_exact]
    refine h0.trans_le (lift_full_score ?_)
    intro e he p hp
    by_cases hStable : stable B p=true
    · have pp := hg e he p hp
      have H0 : x (p/8)=z (p/8) := endpoint_matches he hp hStable (Or.inl rfl)
        hxZ (endpoints_of_sample _ _ _ hx _) (hz _)
      have H1 : x (p%8)=z (p%8) := endpoint_matches he hp hStable (Or.inr rfl)
        hxZ (endpoints_of_sample _ _ _ hx _) (hz _)
      simp only [atCorner,piece,if_pos hStable,Piece.value,eqZ,fst_value pp.2,snd_value,
        first,second,H0,H1]
      have zp (k : Nat) (hk : k < 8) : 0 < z k := by
        rcases hz k with Q | Q
        · rw [Q]
          exact (P k hk).1
        · rw [Q]
          exact (P k hk).1.trans_le (P k hk).2
      exact corner_value_ge ht (zp _ pp.2) (zp _ (Nat.mod_lt _ (by decide)))
    · simp only [atCorner,piece,if_neg hStable,Piece.value,le_refl]


#print axioms support_tracks_recipe
#print axioms certify_corner_positive
end
end A023393SelectedCornerWalk

namespace A023393SelectedFirstLeaf
open A023393M5 A023393SortedAtlas A023393HighestCertificateData A023393HighestIntegerEvaluator
open A023393HighestPackedSoundness A023393HighestChartCosts
open A023393HighestPersistentCuts A023393HighestCornerBridge
noncomputable section
def box : RadialBox :=
  ⟨fun p => ((#[1000,1414,2193,2635,2828,3113,3793,5013] : Array Nat)[p]?).getD 0,
   fun p => ((#[1480,1960,2603,3013,3181,3181,3796,5013] : Array Nat)[p]?).getD 0⟩
def trig : TickTable := .node ⟨2193,3013,230919⟩ (.node ⟨1480,2193,347076⟩ (.node ⟨1414,2828,230125⟩ (.node ⟨1000,2603,241726⟩ (.node ⟨1000,2193,364628⟩ (.node ⟨1000,1960,431035⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,2603,275324⟩ (.node ⟨1414,1480,485335⟩ (.empty) (.empty)) (.empty))) (.node ⟨1414,3181,141780⟩ (.node ⟨1414,3113,161825⟩ (.node ⟨1414,3013,187982⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,1960,386058⟩ (.empty) (.empty)))) (.node ⟨1960,3013,227533⟩ (.node ⟨1480,3181,155876⟩ (.node ⟨1480,3013,196736⟩ (.node ⟨1480,2603,277050⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,2828,249983⟩ (.node ⟨1960,2603,275390⟩ (.empty) (.empty)) (.empty))) (.node ⟨1960,3796,92888⟩ (.node ⟨1960,3181,205480⟩ (.node ⟨1960,3113,214631⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,2828,248683⟩ (.empty) (.empty))))) (.node ⟨2828,3181,212867⟩ (.node ⟨2603,3113,220638⟩ (.node ⟨2193,3796,132909⟩ (.node ⟨2193,3181,213552⟩ (.node ⟨2193,3113,220739⟩ (.empty) (.empty)) (.empty)) (.node ⟨2603,3013,227292⟩ (.node ⟨2603,2828,238704⟩ (.empty) (.empty)) (.empty))) (.node ⟨2635,3181,215637⟩ (.node ⟨2603,3796,164369⟩ (.node ⟨2603,3181,215913⟩ (.empty) (.empty)) (.empty)) (.node ⟨2635,3796,165771⟩ (.empty) (.empty)))) (.node ⟨3181,3181,203583⟩ (.node ⟨3013,3796,175428⟩ (.node ⟨3013,3181,208622⟩ (.node ⟨2828,3796,172116⟩ (.empty) (.empty)) (.empty)) (.node ⟨3113,5013,50372⟩ (.node ⟨3113,3796,176305⟩ (.empty) (.empty)) (.empty))) (.node ⟨3793,5013,116333⟩ (.node ⟨3181,5013,64064⟩ (.node ⟨3181,3796,176582⟩ (.empty) (.empty)) (.empty)) (.node ⟨3796,5013,116458⟩ (.empty) (.empty)))))

def b (s i : Nat) : Nat := ((shapeAtlas[s]?.getD ([],[])).1[i]?).getD 0
def slots (s i : Nat) : Nat := ((shapeAtlas[s]?.getD ([],[])).2[i]?).getD 0
def g (a i : Nat) : Nat :=
  let v := lowAtlas[a]?.getD (0,0)
  if i=0 then v.1 else v.2

def selectedRows : Array Int := #[-1,-2,-3,-4,-5,-6,25265153,360544,294929,-7,23396864,294929,-8,332288,-9,23396864,332288,-10]
def selectedLows : Array (Array Int) := #[
#[5320,373768,332452,307232,332452,332324,332324,328218,332640,328218,6289,5320],
#[5320,373768,26313738,307232,26313738,26313736,26313736,369672,25265165,328218,25527309,25265473],
#[4627,373768,26313738,307232,26313738,26313736,26313736,328218,25265165,328218,25527309,4627],
#[1115784520,373768,332452,1082250250,332452,332324,332324,328218,332640,328218,332641,1082230088],
#[1115784520,373768,26313738,1082250250,26313738,26313736,26313736,369672,25265165,328218,25527309,25265473],
#[23417346,373768,26313738,6155,26313738,26313736,26313736,26313736,25265165,26313736,25527309,23417344],
#[25265480,1082250248,361507,1082250250,361507,5256,4626,5256,25265165,4626,361506,25265480],
#[25265480,373768,360736,25285640,-6360,1166115976,1082229896,369672,1082237965,328218,1082229773,25265480],
#[25265480,5147,361507,5147,361507,1082229896,340480,-4626,25265165,340480,361506,25265480],
#[25265480,373768,360736,25285640,-6360,360736,1082229896,5146,5146,5776,5146,25265480]]

def flag (s : Nat) : Int := selectedRows[s]?.getD 0
def codeAt (v : Int) (a : Nat) : Int := (selectedLows[v.natAbs-1]?.getD #[])[a]?.getD 0

def test (s : Nat) (G : Option (Nat→Nat)) (q : Int) : Bool :=
  if q = 0 then false else
    match A023393SelectedEdgeWalk.read (b s) (slots s) G q.natAbs with
    | none => false
    | some es =>
      if q > 0 then decide (0 < A023393SelectedEdgeWalk.rawCost (flatTick trig box) es)
      else A023393SelectedCornerWalk.checksCorners trig box es

def validRow (s : Nat) : Bool :=
  let z := flag s
  if z > 0 then test s none z
  else if z < 0 then (List.range 12).all (fun a => test s (some (g a)) (codeAt z a))
  else false

theorem trig_ok : tableOK trig=true := by decide +kernel
theorem box_ok : ∀ i < 8,0 < box.lo i ∧ box.lo i ≤ box.hi i := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem row_0 : validRow 0=true := by decide +kernel
theorem row_1 : validRow 1=true := by decide +kernel
theorem row_2 : validRow 2=true := by decide +kernel
theorem row_3 : validRow 3=true := by decide +kernel
theorem row_4 : validRow 4=true := by decide +kernel
theorem row_5 : validRow 5=true := by decide +kernel
theorem row_6 : validRow 6=true := by decide +kernel
theorem row_7 : validRow 7=true := by decide +kernel
theorem row_8 : validRow 8=true := by decide +kernel
theorem row_9 : validRow 9=true := by decide +kernel
theorem row_10 : validRow 10=true := by decide +kernel
theorem row_11 : validRow 11=true := by decide +kernel
theorem row_12 : validRow 12=true := by decide +kernel
theorem row_13 : validRow 13=true := by decide +kernel
theorem row_14 : validRow 14=true := by decide +kernel
theorem row_15 : validRow 15=true := by decide +kernel
theorem row_16 : validRow 16=true := by decide +kernel
theorem row_17 : validRow 17=true := by decide +kernel

theorem all_rows_good : (List.range 18).all validRow=true := by
  have E : List.range 18=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] := by decide +kernel
  rw [E]
  simp only [List.all_cons,List.all_nil,row_0,row_1,row_2,row_3,row_4,row_5,row_6,row_7,row_8,row_9,row_10,row_11,row_12,row_13,row_14,row_15,row_16,row_17,Bool.and_self]


theorem positive_selected_impossible {s : Nat} {G : Option (Nat→Nat)} {q : Int}
    (V : test s G q = true) {y : Fin 8→ℝ} (hy : InBox (loLog box) (hiLog box) y)
    (t : Nat→ℝ)
    (F : Core (b s) (slots s) (fun p => A023393CertifiedHighAngles.tick (flatTick trig box p:Int)) t)
    (FL : ∀ g,G=some g → ∃ u,Low (b s) g (fun p => A023393CertifiedHighAngles.tick (flatTick trig box p:Int)) t u)
    (C : Core (b s) (slots s) (fun p => (piece trig box p).value y) t)
    (CL : ∀ g,G=some g → ∃ u,Low (b s) g (fun p => (piece trig box p).value y) t u) : False := by
  by_cases z : q = 0
  · simp only [test,if_pos z,Bool.false_eq_true] at V
  · cases E : A023393SelectedEdgeWalk.read (b s) (slots s) G q.natAbs with
    | none => simp only [test,if_neg z,E,Bool.false_eq_true] at V
    | some es =>
      by_cases hp : 0 < q
      · have R : decide (0 < A023393SelectedEdgeWalk.rawCost (flatTick trig box) es)=true := by
          simpa only [test,if_neg z,if_pos hp,E] using V
        exact A023393SelectedEdgeWalk.checked_flat E _ (of_decide_eq_true R) F FL
      · have R : A023393SelectedCornerWalk.checksCorners trig box es = true := by
          simpa only [test,if_neg z,if_neg hp,E] using V
        obtain ⟨⟨v,W⟩,Gd⟩ := A023393SelectedEdgeWalk.read_valid E
        exact cycle_impossible C CL W (A023393SelectedCornerWalk.certify_corner_positive trig_ok box_ok Gd R hy)

theorem selected_leaf_obstruction {s a : Nat} (hs : s < 18) (ha : a < 12)
    {y : Fin 8→ℝ} (hy : InBox (loLog box) (hiLog box) y) (t u : Nat→ℝ)
    (F : Core (b s) (slots s) (fun p => A023393CertifiedHighAngles.tick (flatTick trig box p:Int)) t)
    (FL : Low (b s) (g a) (fun p => A023393CertifiedHighAngles.tick (flatTick trig box p:Int)) t u)
    (C : Core (b s) (slots s) (fun p => (piece trig box p).value y) t)
    (CL : Low (b s) (g a) (fun p => (piece trig box p).value y) t u) : False := by
  have h := (List.all_eq_true.mp all_rows_good) s (List.mem_range.mpr hs)
  by_cases hp : 0 < flag s
  · have R : test s none (flag s)=true := by simpa only [validRow,if_pos hp] using h
    exact positive_selected_impossible R hy t F (fun _ D => by cases D) C (fun _ D => by cases D)
  · by_cases hn : flag s < 0
    · have R : (List.range 12).all (fun a => test s (some (g a)) (codeAt (flag s) a))=true := by
        simpa only [validRow,if_neg hp,if_pos hn] using h
      exact positive_selected_impossible ((List.all_eq_true.mp R) a (List.mem_range.mpr ha))
        hy t F (fun g D => ⟨u,Option.some.inj D ▸ FL⟩) C (fun g D => ⟨u,Option.some.inj D ▸ CL⟩)
    · simp only [validRow,if_neg hp,if_neg hn,Bool.false_eq_true] at h

#print axioms all_rows_good
#print axioms positive_selected_impossible
#print axioms selected_leaf_obstruction
end
end A023393SelectedFirstLeaf
