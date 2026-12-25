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
def edgeBook : Array (Int × Array Nat) := #[(0,#[20]),(0,#[2,3]),(0,#[29]),((-1000000),#[12,13]),(0,#[19]),(127850,#[31,47])]
def cycleBook : Array (Array Nat × Array Nat) := #[(#[1,2,3,4,1,2,3,4,1,2,3,4,1,2,3,4,1,2,3,4,1,2,3,4,1,2,3,4],#[0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,4,5,3,0,4,5,3,0,4,5,3])]
def lowBook : Array (Array Int) := #[]
def leafBook : Array (Array Int) := #[]
def nodes : Array (Array Nat) := #[]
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
    (admissible b s G i j).any (fun q => decide (readRecipe e=q))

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
  simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq] at h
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


namespace A023393HighPhysicalWeights
open A023393M5 A023393AngleTick6 A023393CertifiedHighAngles
open A023393HighestIntegerEvaluator A023393HighestPersistentCuts
open A023393HighestCornerBridge A023393HighestChartCosts
noncomputable section
open Set

/-- A table and real log-radii box certify the actual physical chord
bound for every valid pair address, flat or separately concave. -/
theorem piece_le_signed_arcs {T : TickTable} {B : RadialBox} {y : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) {p : Nat}
    (pg : p/8 < p%8 ∧ p/8 < 8)
    (hm : Real.exp (y (fstIdx p))≤ Real.exp (y (sndIdx p))) {δ : ℝ}
    (hδ : 0≤ δ ∧ δ≤ Real.pi)
    (hD : 4≤ D (Real.exp (y (fstIdx p))) (Real.exp (y (sndIdx p))) (Real.cos δ) ∧
      4≤ D (Real.exp (y (fstIdx p))) (Real.exp (y (sndIdx p))) (-Real.cos δ)) :
    (piece T B p).value y≤ δ ∧ (piece T B p).value y≤ Real.pi-δ := by
  by_cases hS : stable B p=true
  · simp only [piece,if_pos hS,Piece.value]
    exact clipped_gap (Real.exp_pos _) (Real.exp_pos _) hδ hD
  · have A : rad (B.lo (first p))≤ Real.exp (y (fstIdx p)) ∧
        Real.exp (y (fstIdx p))≤ rad (B.hi (first p)) := by
      simpa only [fst_value pg.2,first] using log_box_values P hy (fstIdx p)
    have C : Real.exp (y (sndIdx p))≤ rad (B.hi (second p)) := by
      simpa only [snd_value,second] using (log_box_values P hy (sndIdx p)).2
    simp only [piece,if_neg hS,Piece.value]
    exact flat_gap (L:=B.lo (first p)) (U:=B.hi (first p)) (H:=B.hi (second p))
      (k:=flatTick T B p) hT (Real.exp_pos _) hm A C hδ hD
      (min_le_left _ _) (min_le_right _ _)

theorem pair_decode (i j : Fin 8) :
    (pair i.val j.val)/8=min i.val j.val ∧ (pair i.val j.val)%8=max i.val j.val := by
  have H : max i.val j.val < 8 := max_lt_iff.mpr ⟨i.isLt,j.isLt⟩
  unfold pair
  constructor <;> omega

theorem ordered_pair_indices {i j : Fin 8} (h : i < j) :
    (pair i.val j.val)/8 < (pair i.val j.val)%8 ∧ (pair i.val j.val)/8 < 8 ∧
      fstIdx (pair i.val j.val)=i ∧ sndIdx (pair i.val j.val)=j := by
  have hh : i.val < j.val := h
  have A := (pair_decode i j).1
  have B := (pair_decode i j).2
  rw [min_eq_left hh.le] at A
  rw [max_eq_right hh.le] at B
  have U : (pair i.val j.val)/8 < 8 := by simpa only [A] using i.isLt
  refine ⟨by simpa only [A,B] using hh,U,?_,?_⟩
  · exact Fin.ext ((fst_value U).trans A)
  · exact Fin.ext ((snd_value _).trans B)

def shift (wrap : Bool) (u v : ℝ) : ℝ :=
  v-u+tick (turn wrap)

structure SignedRays (y θ : Fin 8→ℝ) : Prop where
  ordered : Monotone (fun i => Real.exp (y i))
  range : ∀ i,θ i∈Icc 0 Real.pi
  signed : ∀ i j,i≠j →
    4≤ D (Real.exp (y i)) (Real.exp (y j)) (Real.cos (θ j-θ i)) ∧
      4≤ D (Real.exp (y i)) (Real.exp (y j)) (-Real.cos (θ j-θ i))

theorem cos_symmetric_pair {a b z : ℝ} : D a b z=D b a z := by
  unfold D
  ring

theorem signed_shift {y θ : Fin 8→ℝ} (S : SignedRays y θ)
    {i j k l : Fin 8} (hne : i≠j)
    (order : (k=i ∧ l=j) ∨ (k=j ∧ l=i))
    (wrap : Bool) :
    4≤ D (Real.exp (y k)) (Real.exp (y l)) (Real.cos (shift wrap (θ i) (θ j))) ∧
      4≤ D (Real.exp (y k)) (Real.exp (y l)) (-Real.cos (shift wrap (θ i) (θ j))) := by
  have H := S.signed i j hne
  rcases order with ⟨hk,hl⟩ | ⟨hk,hl⟩
  · rw [hk,hl]
    cases wrap
    · simpa [shift,tick_turn] using H
    · simpa [shift,tick_turn,Real.cos_add_pi] using H.symm
  · rw [hk,hl]
    have H' :
      4≤ D (Real.exp (y j)) (Real.exp (y i)) (Real.cos (θ j-θ i)) ∧
        4≤ D (Real.exp (y j)) (Real.exp (y i)) (-Real.cos (θ j-θ i)) := by
      constructor
      · rw [cos_symmetric_pair]
        exact H.1
      · rw [cos_symmetric_pair]
        exact H.2
    cases wrap
    · simpa [shift,tick_turn] using H'
    · simpa [shift,tick_turn,Real.cos_add_pi] using H'.symm

theorem shift_in_range {u v : ℝ} (hu : u∈Icc 0 Real.pi) (hv : v∈Icc 0 Real.pi)
    (wrap : Bool) (h : if wrap then v≤ u else u≤ v) :
    0≤ shift wrap u v ∧ shift wrap u v≤ Real.pi := by
  cases wrap
  · have ho : u≤ v := h
    have q : 0≤ v-u ∧ v-u≤ Real.pi :=
      ⟨sub_nonneg.mpr ho,by linarith only [hu.1,hv.2]⟩
    simpa [shift,tick_turn] using q
  · have ho : v≤ u := h
    have q : 0≤ v-u+Real.pi ∧ v-u+Real.pi≤ Real.pi :=
      ⟨by linarith only [hu.2,hv.1],by linarith only [ho]⟩
    simpa [shift,tick_turn] using q

theorem chord_bound {T : TickTable} {B : RadialBox} {y θ : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) (S : SignedRays y θ)
    {i j : Fin 8} (hne : i≠ j) (wrap : Bool)
    (hOrder : if wrap then θ j≤ θ i else θ i≤ θ j) :
    (piece T B (pair i.val j.val)).value y≤ shift wrap (θ i) (θ j) := by
  have hR := shift_in_range (S.range i) (S.range j) wrap hOrder
  rcases lt_or_gt_of_ne hne with h | h
  · have C := ordered_pair_indices h
    have HM : Real.exp (y (fstIdx (pair i.val j.val)))≤
          Real.exp (y (sndIdx (pair i.val j.val))) := by
      simpa only [C.2.2.1,C.2.2.2] using S.ordered h.le
    have HS : 4≤ D (Real.exp (y (fstIdx (pair i.val j.val))))
          (Real.exp (y (sndIdx (pair i.val j.val)))) (Real.cos (shift wrap (θ i) (θ j))) ∧
        4≤ D (Real.exp (y (fstIdx (pair i.val j.val))))
          (Real.exp (y (sndIdx (pair i.val j.val)))) (-Real.cos (shift wrap (θ i) (θ j))) := by
      simpa only [C.2.2.1,C.2.2.2] using signed_shift S hne (k:=i) (l:=j)
        (Or.inl ⟨rfl,rfl⟩) wrap
    exact (piece_le_signed_arcs hT P hy ⟨C.1,C.2.1⟩ HM hR HS).1
  · have EQ : pair i.val j.val=pair j.val i.val := by unfold pair; rw [min_comm,max_comm]
    rw [EQ]
    have C := ordered_pair_indices h
    have HM : Real.exp (y (fstIdx (pair j.val i.val)))≤
          Real.exp (y (sndIdx (pair j.val i.val))) := by
      simpa only [C.2.2.1,C.2.2.2] using S.ordered h.le
    have HS : 4≤ D (Real.exp (y (fstIdx (pair j.val i.val))))
          (Real.exp (y (sndIdx (pair j.val i.val)))) (Real.cos (shift wrap (θ i) (θ j))) ∧
        4≤ D (Real.exp (y (fstIdx (pair j.val i.val))))
          (Real.exp (y (sndIdx (pair j.val i.val)))) (-Real.cos (shift wrap (θ i) (θ j))) := by
      simpa only [C.2.2.1,C.2.2.2] using signed_shift S hne (k:=j) (l:=i)
        (Or.inr ⟨rfl,rfl⟩) wrap
    exact (piece_le_signed_arcs hT P hy ⟨C.1,C.2.1⟩ HM hR HS).1

#print axioms piece_le_signed_arcs
#print axioms pair_decode
#print axioms signed_shift
#print axioms chord_bound
end
end A023393HighPhysicalWeights



namespace A023393ShortWordPerimeter
open A023393HighestChartCosts A023393CertifiedHighAngles
noncomputable section

/-- A chronological subsequence of real phases. Intermediate deleted
rays are not used in any lower bound. -/
inductive ArcPath (θ : Fin 8→ℝ) : Fin 8→Fin 8→List Nat→Prop
  | nil (start : Fin 8) : ArcPath θ start start []
  | step {i j k : Fin 8} {R : List Nat} : i≠j → θ i≤ θ j →
      ArcPath θ j k R → ArcPath θ i k (pair i.val j.val::R)

def tailEnd (a : Fin 8) : List (Fin 8)→Fin 8
  | [] => a
  | b::R => tailEnd b R

def tailPairs (a : Fin 8) : List (Fin 8)→List Nat
  | [] => []
  | b::R => pair a.val b.val :: tailPairs b R

theorem arcPath_of_word (θ : Fin 8→ℝ) (a : Fin 8) (tail : List (Fin 8))
    (distinct : (a::tail).Nodup)
    (ordered : (a::tail).Pairwise (fun i j => θ i≤ θ j)) :
    ArcPath θ a (tailEnd a tail) (tailPairs a tail) := by
  induction tail generalizing a with
  | nil => exact ArcPath.nil _
  | cons b R ih =>
    have ab : a≠ b := by
      intro E
      have h := (List.nodup_cons.mp distinct).1
      apply h
      rw [E]
      exact List.mem_cons_self ..
    have ht : θ a≤ θ b := (List.pairwise_cons.mp ordered).1 _ (List.mem_cons_self ..)
    exact ArcPath.step ab ht
      (ih b (List.nodup_cons.mp distinct).2 (List.pairwise_cons.mp ordered).2)

theorem arcPath_of_subword (θ : Fin 8→ℝ) (a : Fin 8) (tail host : List (Fin 8))
    (selected : (a::tail).Sublist host) (hostDist : host.Nodup)
    (hostOrd : host.Pairwise (fun i j => θ i≤ θ j)) :
    ArcPath θ a (tailEnd a tail) (tailPairs a tail) :=
  arcPath_of_word θ a tail (List.Nodup.sublist selected hostDist) (List.Pairwise.sublist selected hostOrd)

theorem path_telescopes {θ : Fin 8→ℝ} {w : Nat→ℝ} {i j : Fin 8} {R : List Nat}
    (P : ArcPath θ i j R)
    (chord : ∀ a b,a≠b → θ a≤ θ b → w (pair a.val b.val)≤ θ b-θ a) :
    (R.map w).sum≤ θ j-θ i := by
  induction P with
  | nil i => simp
  | step ne ord _ ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith only [chord _ _ ne ord,ih]

theorem perimeter_le_pi {θ : Fin 8→ℝ} {w : Nat→ℝ} {i j : Fin 8} {R : List Nat}
    (P : ArcPath θ i j R)
    (chord : ∀ a b,a≠b → θ a≤ θ b → w (pair a.val b.val)≤ θ b-θ a)
    (wrapBound : w (pair j.val i.val)≤ θ i-θ j+Real.pi) :
    (R.map w).sum+w (pair j.val i.val)≤ Real.pi := by
  have H := path_telescopes P chord
  linarith only [H,wrapBound]

theorem positive_tick_word_impossible {θ : Fin 8→ℝ} {i j : Fin 8} {R : List Nat}
    (z : Nat→Nat) (P : ArcPath θ i j R)
    (chord : ∀ a b,a≠b → θ a≤ θ b → tick (z (pair a.val b.val):Int)≤ θ b-θ a)
    (wrapBound : tick (z (pair j.val i.val):Int)≤ θ i-θ j+Real.pi)
    (Z : 1000000 < (R.map z).sum+z (pair j.val i.val)) : False := by
  have H := perimeter_le_pi (w:=fun p => tick (z p:Int)) P chord wrapBound
  have E : ∀ (L : List Nat), (L.map (fun x => tick (z x:Int))).sum =
      tick ((L.map (fun x => (z x:Int))).sum) := by
    intro L
    induction L with
    | nil => simp only [List.map_nil,List.sum_nil,tick_zero]
    | cons a L ih => simp only [List.map_cons,List.sum_cons,ih,tick_add]
  have S (L : List Nat) : (L.map (fun x => (z x:Int))).sum=((L.map z).sum:Int) := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
  rw [E,S,←tick_add,←tick_pi] at H
  have M : (1000000:Int)< ((R.map z).sum:Int)+z (pair j.val i.val) := by exact_mod_cast Z
  have Q := tick_pos (sub_pos.mpr M)
  rw [tick_sub] at Q
  linarith only [H,Q]

#print axioms path_telescopes
#print axioms perimeter_le_pi
#print axioms positive_tick_word_impossible
end
end A023393ShortWordPerimeter


namespace A023393PhysicalFlatArc
open A023393M5 A023393AngleTick6 A023393CertifiedHighAngles
open A023393HighestIntegerEvaluator A023393HighestPersistentCuts A023393HighestCornerBridge
open A023393HighestChartCosts A023393HighPhysicalWeights
noncomputable section

theorem piece_flat_bound {T : TickTable} {B : RadialBox} {y : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) {p : Nat} (hp : p/8<8)
    (hm : Real.exp (y (fstIdx p))≤ Real.exp (y (sndIdx p))) {δ : ℝ}
    (hδ : 0≤ δ ∧ δ≤ Real.pi)
    (hD : 4≤ D (Real.exp (y (fstIdx p))) (Real.exp (y (sndIdx p))) (Real.cos δ) ∧
      4≤ D (Real.exp (y (fstIdx p))) (Real.exp (y (sndIdx p))) (-Real.cos δ)) :
    tick (flatTick T B p:Int)≤ δ ∧ tick (flatTick T B p:Int)≤ Real.pi-δ := by
  have A : rad (B.lo (first p))≤ Real.exp (y (fstIdx p)) ∧
      Real.exp (y (fstIdx p))≤ rad (B.hi (first p)) := by
    simpa only [fst_value hp,first] using log_box_values P hy (fstIdx p)
  have C : Real.exp (y (sndIdx p))≤ rad (B.hi (second p)) := by
    simpa only [snd_value,second] using (log_box_values P hy (sndIdx p)).2
  exact flat_gap (L:=B.lo (first p)) (U:=B.hi (first p)) (H:=B.hi (second p))
    (k:=flatTick T B p) hT (Real.exp_pos _) hm A C hδ hD
    (min_le_left _ _) (min_le_right _ _)

theorem flat_arc {T : TickTable} {B : RadialBox} {y θ : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) (S : SignedRays y θ)
    {i j : Fin 8} (hne : i≠ j) (wrap : Bool)
    (hOrder : if wrap then θ j≤ θ i else θ i≤ θ j) :
    tick (flatTick T B (pair i.val j.val):Int)≤ shift wrap (θ i) (θ j) := by
  have hR := shift_in_range (S.range i) (S.range j) wrap hOrder
  rcases lt_or_gt_of_ne hne with h | h
  · have C := ordered_pair_indices h
    have HM : Real.exp (y (fstIdx (pair i.val j.val)))≤
          Real.exp (y (sndIdx (pair i.val j.val))) := by
      simpa only [C.2.2.1,C.2.2.2] using S.ordered h.le
    have HS : 4≤ D (Real.exp (y (fstIdx (pair i.val j.val))))
          (Real.exp (y (sndIdx (pair i.val j.val)))) (Real.cos (shift wrap (θ i) (θ j))) ∧
        4≤ D (Real.exp (y (fstIdx (pair i.val j.val))))
          (Real.exp (y (sndIdx (pair i.val j.val)))) (-Real.cos (shift wrap (θ i) (θ j))) := by
      simpa only [C.2.2.1,C.2.2.2] using signed_shift S hne (k:=i) (l:=j)
        (Or.inl ⟨rfl,rfl⟩) wrap
    exact (piece_flat_bound hT P hy C.2.1 HM hR HS).1
  · have EQ : pair i.val j.val=pair j.val i.val := by unfold pair; rw [min_comm,max_comm]
    rw [EQ]
    have C := ordered_pair_indices h
    have HM : Real.exp (y (fstIdx (pair j.val i.val)))≤
          Real.exp (y (sndIdx (pair j.val i.val))) := by
      simpa only [C.2.2.1,C.2.2.2] using S.ordered h.le
    have HS : 4≤ D (Real.exp (y (fstIdx (pair j.val i.val))))
          (Real.exp (y (sndIdx (pair j.val i.val)))) (Real.cos (shift wrap (θ i) (θ j))) ∧
        4≤ D (Real.exp (y (fstIdx (pair j.val i.val))))
          (Real.exp (y (sndIdx (pair j.val i.val)))) (-Real.cos (shift wrap (θ i) (θ j))) := by
      simpa only [C.2.2.1,C.2.2.2] using signed_shift S hne (k:=j) (l:=i)
        (Or.inr ⟨rfl,rfl⟩) wrap
    exact (piece_flat_bound hT P hy C.2.1 HM hR HS).1

#print axioms piece_flat_bound
#print axioms flat_arc
end
end A023393PhysicalFlatArc


namespace A023393CertifiedShortWordCut
open A023393M5 A023393AngleTick6 A023393CertifiedHighAngles
open A023393HighestChartCosts A023393HighestIntegerEvaluator
open A023393HighestCornerBridge A023393HighestPersistentCuts A023393HighPhysicalWeights
open A023393PhysicalFlatArc A023393ShortWordPerimeter
noncomputable section

theorem tailEnd_mem (a : Fin 8) (R : List (Fin 8)) : tailEnd a R∈a::R := by
  induction R generalizing a with
  | nil => exact List.mem_cons_self ..
  | cons b L ih => exact List.mem_cons_of_mem _ (ih b)

theorem positive_real_subword_impossible {T : TickTable} {B : RadialBox} {y θ : Fin 8→ℝ}
    (tOK : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) (S : SignedRays y θ)
    {host : List (Fin 8)} (hostDist : host.Nodup)
    (hostOrd : host.Pairwise (fun i j => θ i≤ θ j)) (a b : Fin 8) (R : List (Fin 8))
    (selected : (a::b::R).Sublist host)
    (positive : 1000000 < ((tailPairs a (b::R)).map (flatTick T B)).sum +
      flatTick T B (pair (tailEnd a (b::R)).val a.val)) : False := by
  let j := tailEnd a (b::R)
  have J : j∈ b::R := tailEnd_mem b R
  have dist := List.Nodup.sublist selected hostDist
  have ord := List.Pairwise.sublist selected hostOrd
  have hne : j≠ a := by
    intro E
    exact (List.nodup_cons.mp dist).1 (E ▸ J)
  have hOrder : θ a≤ θ j := (List.pairwise_cons.mp ord).1 j J
  have H := arcPath_of_subword θ a (b::R) host selected hostDist hostOrd
  have direct (u v : Fin 8) (hn : u≠v) (h : θ u≤θ v) :
      tick (flatTick T B (pair u.val v.val):Int)≤ θ v-θ u := by
    simpa [shift,tick_turn] using flat_arc tOK P hy S hn false h
  have wrap : tick (flatTick T B (pair j.val a.val):Int)≤ θ a-θ j+Real.pi := by
    simpa [shift,tick_turn] using flat_arc tOK P hy S hne true hOrder
  exact positive_tick_word_impossible (flatTick T B) H direct wrap positive

def maskWord (host : List (Fin 8)) (mask : Nat) : List (Fin 8) :=
  host.filter (fun i => mask.testBit i.val)

def maskPerimeter (T : TickTable) (B : RadialBox) (host : List (Fin 8)) (mask : Nat) : Nat :=
  match maskWord host mask with
  | [] => 0
  | a::R => ((tailPairs a R).map (flatTick T B)).sum +
      flatTick T B (pair (tailEnd a R).val a.val)


private theorem length_at_least_two {α : Type} (Q : List α) (H : 2≤ Q.length) :
    ∃ a b R, Q=a::b::R := by
  cases Q with
  | nil => simp at H
  | cons a L =>
    cases L with
    | nil => simp at H
    | cons b R => exact ⟨a,b,R,rfl⟩

/-- Sound lifting of an integer word mask to its exact signed real
rays. The original order is kept by filtering the host word itself. -/
theorem positive_real_mask_impossible {T : TickTable} {B : RadialBox} {y θ : Fin 8→ℝ}
    (tOK : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) (S : SignedRays y θ)
    (host : List (Fin 8)) (hostDist : host.Nodup)
    (hostOrd : host.Pairwise (fun i j => θ i≤ θ j)) (mask : Nat)
    (lengthOK : 2≤ (maskWord host mask).length)
    (positive : 1000000 < maskPerimeter T B host mask) : False := by
  have hsub : (maskWord host mask).Sublist host := List.filter_sublist
  obtain ⟨a,b,R,E⟩ := length_at_least_two (maskWord host mask) lengthOK
  have Hsub : (a::b::R).Sublist host := by simpa only [E] using hsub
  have Z : 1000000 < ((tailPairs a (b::R)).map (flatTick T B)).sum +
      flatTick T B (pair (tailEnd a (b::R)).val a.val) := by
    simpa only [maskPerimeter,E] using positive
  exact positive_real_subword_impossible tOK P hy S hostDist hostOrd a b R Hsub Z

#print axioms tailEnd_mem
#print axioms positive_real_subword_impossible
#print axioms positive_real_mask_impossible
end
end A023393CertifiedShortWordCut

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

namespace A023393PackedLowAtlas
open A023393M5

def wordBook : Array (List (Fin 8)) := #[[6,0,1,2,3,4,5],[6,0,1,2,3,5,4],[6,0,1,2,4,3,5],[6,0,1,2,4,5,3],[6,0,1,2,5,3,4],[6,0,1,2,5,4,3],[6,0,1,3,2,4,5],[6,0,1,3,2,5,4],[6,0,1,3,4,2,5],[6,0,1,4,2,3,5],[6,0,1,4,2,5,3],[6,0,1,4,3,2,5],[6,0,2,1,3,4,5],[6,0,2,1,3,5,4],[6,0,2,1,4,3,5],[6,0,2,1,4,5,3],[6,0,2,1,5,3,4],[6,0,2,1,5,4,3],[6,0,2,3,4,5,1],[6,0,2,3,5,4,1],[6,0,2,4,3,5,1],[6,0,2,4,5,3,1],[6,0,2,5,3,4,1],[6,0,2,5,4,3,1],[6,0,3,1,2,4,5],[6,0,3,1,2,5,4],[6,0,3,1,4,2,5],[6,0,3,2,4,5,1],[6,0,3,2,5,4,1],[6,0,3,4,2,5,1],[6,0,4,1,2,3,5],[6,0,4,1,2,5,3],[6,0,4,1,3,2,5],[6,0,4,2,3,5,1],[6,0,4,2,5,3,1],[6,0,4,3,2,5,1],[6,1,0,2,3,4,5],[6,1,0,2,3,5,4],[6,1,0,2,4,3,5],[6,1,0,2,4,5,3],[6,1,0,2,5,3,4],[6,1,0,2,5,4,3],[6,1,0,3,2,4,5],[6,1,0,3,2,5,4],[6,1,0,3,4,2,5],[6,1,0,4,2,3,5],[6,1,0,4,2,5,3],[6,1,0,4,3,2,5],[6,1,2,3,4,5,0],[6,1,2,3,5,4,0],[6,1,2,4,3,5,0],[6,1,2,4,5,3,0],[6,1,2,5,3,4,0],[6,1,2,5,4,3,0],[6,1,3,2,4,5,0],[6,1,3,2,5,4,0],[6,1,3,4,2,5,0],[6,1,4,2,3,5,0],[6,1,4,2,5,3,0],[6,1,4,3,2,5,0],[6,2,0,1,3,4,5],[6,2,0,1,3,5,4],[6,2,0,1,4,3,5],[6,2,0,1,4,5,3],[6,2,0,1,5,3,4],[6,2,0,1,5,4,3],[6,2,0,3,1,4,5],[6,2,0,3,1,5,4],[6,2,0,4,1,3,5],[6,2,0,4,1,5,3],[6,2,0,5,1,3,4],[6,2,0,5,1,4,3],[6,2,1,0,3,4,5],[6,2,1,0,3,5,4],[6,2,1,0,4,3,5],[6,2,1,0,4,5,3],[6,2,1,0,5,3,4],[6,2,1,0,5,4,3],[6,2,1,3,0,4,5],[6,2,1,3,0,5,4],[6,2,1,4,0,3,5],[6,2,1,4,0,5,3],[6,2,1,5,0,3,4],[6,2,1,5,0,4,3],[6,2,3,0,1,4,5],[6,2,3,0,1,5,4],[6,2,3,0,4,1,5],[6,2,3,0,5,1,4],[6,2,3,1,0,4,5],[6,2,3,1,0,5,4],[6,2,3,1,4,0,5],[6,2,3,1,5,0,4],[6,2,3,4,0,1,5],[6,2,3,4,1,0,5],[6,2,3,4,1,5,0],[6,2,3,4,5,0,1],[6,2,3,4,5,1,0],[6,2,3,5,0,1,4],[6,2,3,5,1,0,4],[6,2,3,5,1,4,0],[6,2,3,5,4,0,1],[6,2,3,5,4,1,0],[6,2,4,0,1,3,5],[6,2,4,0,1,5,3],[6,2,4,0,3,1,5],[6,2,4,0,5,1,3],[6,2,4,1,0,3,5],[6,2,4,1,0,5,3],[6,2,4,1,3,0,5],[6,2,4,1,5,0,3],[6,2,4,3,0,1,5],[6,2,4,3,1,0,5],[6,2,4,3,1,5,0],[6,2,4,3,5,0,1],[6,2,4,3,5,1,0],[6,2,4,5,0,1,3],[6,2,4,5,1,0,3],[6,2,4,5,1,3,0],[6,2,4,5,3,0,1],[6,2,4,5,3,1,0],[6,2,5,0,1,3,4],[6,2,5,0,1,4,3],[6,2,5,0,3,1,4],[6,2,5,0,4,1,3],[6,2,5,1,0,3,4],[6,2,5,1,0,4,3],[6,2,5,1,3,0,4],[6,2,5,1,4,0,3],[6,2,5,3,0,1,4],[6,2,5,3,1,0,4],[6,2,5,3,1,4,0],[6,2,5,3,4,0,1],[6,2,5,3,4,1,0],[6,2,5,4,0,1,3],[6,2,5,4,1,0,3],[6,2,5,4,1,3,0],[6,2,5,4,3,0,1],[6,2,5,4,3,1,0],[6,3,0,1,2,4,5],[6,3,0,1,2,5,4],[6,3,0,1,4,2,5],[6,3,0,2,1,4,5],[6,3,0,2,1,5,4],[6,3,0,4,1,2,5],[6,3,1,0,2,4,5],[6,3,1,0,2,5,4],[6,3,1,0,4,2,5],[6,3,1,2,0,4,5],[6,3,1,2,0,5,4],[6,3,1,4,0,2,5],[6,3,2,0,1,4,5],[6,3,2,0,1,5,4],[6,3,2,0,4,1,5],[6,3,2,0,5,1,4],[6,3,2,1,0,4,5],[6,3,2,1,0,5,4],[6,3,2,1,4,0,5],[6,3,2,1,5,0,4],[6,3,2,4,0,1,5],[6,3,2,4,1,0,5],[6,3,2,4,1,5,0],[6,3,2,4,5,0,1],[6,3,2,4,5,1,0],[6,3,2,5,0,1,4],[6,3,2,5,1,0,4],[6,3,2,5,1,4,0],[6,3,2,5,4,0,1],[6,3,2,5,4,1,0],[6,3,4,0,1,2,5],[6,3,4,0,2,1,5],[6,3,4,1,0,2,5],[6,3,4,1,2,0,5],[6,3,4,2,0,1,5],[6,3,4,2,1,0,5],[6,3,4,2,1,5,0],[6,3,4,2,5,0,1],[6,3,4,2,5,1,0],[6,4,0,1,2,3,5],[6,4,0,1,2,5,3],[6,4,0,1,3,2,5],[6,4,0,2,1,3,5],[6,4,0,2,1,5,3],[6,4,0,3,1,2,5],[6,4,1,0,2,3,5],[6,4,1,0,2,5,3],[6,4,1,0,3,2,5],[6,4,1,2,0,3,5],[6,4,1,2,0,5,3],[6,4,1,3,0,2,5],[6,4,2,0,1,3,5],[6,4,2,0,1,5,3],[6,4,2,0,3,1,5],[6,4,2,0,5,1,3],[6,4,2,1,0,3,5],[6,4,2,1,0,5,3],[6,4,2,1,3,0,5],[6,4,2,1,5,0,3],[6,4,2,3,0,1,5],[6,4,2,3,1,0,5],[6,4,2,3,1,5,0],[6,4,2,3,5,0,1],[6,4,2,3,5,1,0],[6,4,2,5,0,1,3],[6,4,2,5,1,0,3],[6,4,2,5,1,3,0],[6,4,2,5,3,0,1],[6,4,2,5,3,1,0],[6,4,3,0,1,2,5],[6,4,3,0,2,1,5],[6,4,3,1,0,2,5],[6,4,3,1,2,0,5],[6,4,3,2,0,1,5],[6,4,3,2,1,0,5],[6,4,3,2,1,5,0],[6,4,3,2,5,0,1],[6,4,3,2,5,1,0]]
def lowBoxes : Array (Array (Array Nat)) := #[#[#[1000,1414,2193,2635,2828,3113,3740,5013],#[1000,1414,2193,2635,2828,3113,3740,5013],#[1480,1480,2193,2635,2828,3113,3740,5013]],#[#[1000,1414,2193,2635,2828,3113,3785,5013],#[1000,1414,2193,2635,2828,3113,3785,5013],#[1480,1480,2193,2635,2828,3113,3785,5013]],#[#[1000,1414,2193,2635,2828,3113,3793,5013],#[1000,1414,2193,2635,2828,3113,3793,5013],#[1480,1480,2193,2635,2828,3113,3793,5013]]]
def highBoxes : Array (Array (Array Nat)) := #[#[#[1960,1960,3034,3107,3195,3195,3785,5013],#[1480,1960,3034,3107,3195,3195,3785,5013],#[1960,1960,3034,3107,3195,3195,3785,5013]],#[#[1960,1960,3031,3090,3183,3183,3793,5013],#[1480,1960,3031,3090,3183,3183,3793,5013],#[1960,1960,3031,3090,3183,3183,3793,5013]],#[#[1960,1960,3030,3087,3181,3181,3796,5013],#[1480,1960,3030,3087,3181,3181,3796,5013],#[1960,1960,3030,3087,3181,3181,3796,5013]]]
def masks : Array (Array (Array Nat)) := #[#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,127,127,127,127,127,127,127,127,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,111,126,95,127,127,126,0,127,127,111,95,127,127,95,63,127,127,127,111,63,127,127,127,126,95,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,111,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,111,95,127,127,95,127,127,127,127,111,127,127,127,126,127,126,127,127,95,127,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,63,127,63,127,127,127,127,63,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,127,126,126,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,126,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,126,127,126,127,127,95,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,63,127,63,127,127,127,127,63,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,127,126,126,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,126,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,126,127,126,127,127,95,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def trig : TickTable := .node ⟨2193,3785,134754⟩ (.node ⟨1480,3195,152062⟩ (.node ⟨1414,3195,137337⟩ (.node ⟨1414,3087,168947⟩ (.node ⟨1414,3031,183500⟩ (.node ⟨1414,3030,183751⟩ (.node ⟨1000,1960,431035⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,3034,182744⟩ (.empty) (.empty))) (.node ⟨1414,3181,141780⟩ (.node ⟨1414,3107,163492⟩ (.node ⟨1414,3090,168138⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,3183,141153⟩ (.empty) (.empty)))) (.node ⟨1480,3087,179680⟩ (.node ⟨1480,3031,192697⟩ (.node ⟨1480,3030,192923⟩ (.node ⟨1480,1960,386058⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,3034,192018⟩ (.empty) (.empty))) (.node ⟨1480,3181,155876⟩ (.node ⟨1480,3107,174843⟩ (.node ⟨1480,3090,178961⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,3183,155336⟩ (.empty) (.empty))))) (.node ⟨1960,3195,203553⟩ (.node ⟨1960,3087,218046⟩ (.node ⟨1960,3031,225255⟩ (.node ⟨1960,3030,225382⟩ (.node ⟨1960,1960,340844⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,3034,224874⟩ (.empty) (.empty))) (.node ⟨1960,3181,205480⟩ (.node ⟨1960,3107,215423⟩ (.node ⟨1960,3090,217654⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,3183,205206⟩ (.empty) (.empty)))) (.node ⟨2193,3090,223120⟩ (.node ⟨1960,3796,92888⟩ (.node ⟨1960,3793,93740⟩ (.node ⟨1960,3785,95977⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,3087,223429⟩ (.empty) (.empty))) (.node ⟨2193,3183,213337⟩ (.node ⟨2193,3181,213552⟩ (.node ⟨2193,3107,221363⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,3195,212043⟩ (.empty) (.empty)))))) (.node ⟨3031,3793,175821⟩ (.node ⟨2828,3183,212757⟩ (.node ⟨2635,3195,214677⟩ (.node ⟨2635,3181,215637⟩ (.node ⟨2193,3796,132909⟩ (.node ⟨2193,3793,133414⟩ (.empty) (.empty)) (.empty)) (.node ⟨2635,3183,215501⟩ (.empty) (.empty))) (.node ⟨2635,3796,165771⟩ (.node ⟨2635,3793,166060⟩ (.node ⟨2635,3785,166829⟩ (.empty) (.empty)) (.empty)) (.node ⟨2828,3181,212867⟩ (.empty) (.empty)))) (.node ⟨3030,3087,211966⟩ (.node ⟨2828,3793,172353⟩ (.node ⟨2828,3785,172982⟩ (.node ⟨2828,3195,212094⟩ (.empty) (.empty)) (.empty)) (.node ⟨2828,3796,172116⟩ (.empty) (.empty))) (.node ⟨3031,3090,211816⟩ (.node ⟨3030,3796,175618⟩ (.node ⟨3030,3181,208161⟩ (.empty) (.empty)) (.empty)) (.node ⟨3031,3183,208050⟩ (.empty) (.empty))))) (.node ⟨3113,3785,176950⟩ (.node ⟨3087,3796,176133⟩ (.node ⟨3034,3785,176361⟩ (.node ⟨3034,3195,207462⟩ (.node ⟨3034,3107,211055⟩ (.empty) (.empty)) (.empty)) (.node ⟨3087,3181,206535⟩ (.empty) (.empty))) (.node ⟨3107,3195,205406⟩ (.node ⟨3090,3793,176335⟩ (.node ⟨3090,3183,206369⟩ (.empty) (.empty)) (.empty)) (.node ⟨3107,3785,176917⟩ (.empty) (.empty)))) (.node ⟨3183,3183,203451⟩ (.node ⟨3181,3181,203583⟩ (.node ⟨3113,3796,176305⟩ (.node ⟨3113,3793,176481⟩ (.empty) (.empty)) (.empty)) (.node ⟨3181,3796,176582⟩ (.empty) (.empty))) (.node ⟨3195,3195,202660⟩ (.node ⟨3183,3793,176750⟩ (.empty) (.empty)) (.node ⟨3195,3785,177199⟩ (.empty) (.empty))))))
end A023393PackedLowAtlas

namespace A023393PackedLowAtlas

def forbiddenAddr : Array (Array (Array (Array Nat))) := #[#[#[#[0,36],#[12,12],#[216,216],#[216,216],#[18,18]],#[#[216,216],#[60,72],#[66,66],#[216,216],#[216,216]],#[#[216,216],#[78,78],#[84,88],#[86,86],#[216,216]],#[#[216,216],#[216,216],#[90,90],#[92,93],#[216,216]],#[#[48,48],#[216,216],#[216,216],#[94,94],#[95,96]]],#[#[#[0,36],#[12,12],#[216,216],#[216,216],#[18,18]],#[#[216,216],#[60,72],#[66,66],#[216,216],#[216,216]],#[#[216,216],#[78,78],#[84,88],#[86,86],#[216,216]],#[#[216,216],#[216,216],#[90,90],#[92,93],#[216,216]],#[#[48,48],#[216,216],#[216,216],#[94,94],#[95,96]]],#[#[#[1,37],#[13,13],#[216,216],#[216,216],#[19,19]],#[#[216,216],#[61,73],#[67,67],#[216,216],#[216,216]],#[#[216,216],#[79,79],#[85,89],#[87,87],#[216,216]],#[#[216,216],#[216,216],#[91,91],#[97,98],#[216,216]],#[#[49,49],#[216,216],#[216,216],#[99,99],#[100,101]]],#[#[#[2,38],#[14,14],#[216,216],#[216,216],#[20,20]],#[#[216,216],#[62,74],#[68,68],#[216,216],#[216,216]],#[#[216,216],#[80,80],#[102,106],#[104,104],#[216,216]],#[#[216,216],#[216,216],#[108,108],#[110,111],#[216,216]],#[#[50,50],#[216,216],#[216,216],#[112,112],#[113,114]]],#[#[#[2,38],#[14,14],#[216,216],#[216,216],#[20,20]],#[#[216,216],#[62,74],#[68,68],#[216,216],#[216,216]],#[#[216,216],#[80,80],#[102,106],#[104,104],#[216,216]],#[#[216,216],#[216,216],#[108,108],#[110,111],#[216,216]],#[#[50,50],#[216,216],#[216,216],#[112,112],#[113,114]]],#[#[#[3,39],#[15,15],#[216,216],#[216,216],#[21,21]],#[#[216,216],#[63,75],#[69,69],#[216,216],#[216,216]],#[#[216,216],#[81,81],#[103,107],#[105,105],#[216,216]],#[#[216,216],#[216,216],#[109,109],#[115,116],#[216,216]],#[#[51,51],#[216,216],#[216,216],#[117,117],#[118,119]]],#[#[#[4,40],#[16,16],#[216,216],#[216,216],#[22,22]],#[#[216,216],#[64,76],#[70,70],#[216,216],#[216,216]],#[#[216,216],#[82,82],#[120,124],#[122,122],#[216,216]],#[#[216,216],#[216,216],#[126,126],#[128,129],#[216,216]],#[#[52,52],#[216,216],#[216,216],#[130,130],#[131,132]]],#[#[#[5,41],#[17,17],#[216,216],#[216,216],#[23,23]],#[#[216,216],#[65,77],#[71,71],#[216,216],#[216,216]],#[#[216,216],#[83,83],#[121,125],#[123,123],#[216,216]],#[#[216,216],#[216,216],#[127,127],#[133,134],#[216,216]],#[#[53,53],#[216,216],#[216,216],#[135,135],#[136,137]]],#[#[#[6,42],#[24,24],#[216,216],#[216,216],#[27,27]],#[#[216,216],#[138,144],#[141,141],#[216,216],#[216,216]],#[#[216,216],#[147,147],#[150,154],#[152,152],#[216,216]],#[#[216,216],#[216,216],#[156,156],#[158,159],#[216,216]],#[#[54,54],#[216,216],#[216,216],#[160,160],#[161,162]]],#[#[#[6,42],#[24,24],#[216,216],#[216,216],#[27,27]],#[#[216,216],#[138,144],#[141,141],#[216,216],#[216,216]],#[#[216,216],#[147,147],#[150,154],#[152,152],#[216,216]],#[#[216,216],#[216,216],#[156,156],#[158,159],#[216,216]],#[#[54,54],#[216,216],#[216,216],#[160,160],#[161,162]]],#[#[#[7,43],#[25,25],#[216,216],#[216,216],#[28,28]],#[#[216,216],#[139,145],#[142,142],#[216,216],#[216,216]],#[#[216,216],#[148,148],#[151,155],#[153,153],#[216,216]],#[#[216,216],#[216,216],#[157,157],#[163,164],#[216,216]],#[#[55,55],#[216,216],#[216,216],#[165,165],#[166,167]]],#[#[#[8,44],#[26,26],#[216,216],#[216,216],#[29,29]],#[#[216,216],#[140,146],#[143,143],#[216,216],#[216,216]],#[#[216,216],#[149,149],#[168,170],#[169,169],#[216,216]],#[#[216,216],#[216,216],#[171,171],#[172,173],#[216,216]],#[#[56,56],#[216,216],#[216,216],#[174,174],#[175,176]]],#[#[#[8,44],#[26,26],#[216,216],#[216,216],#[29,29]],#[#[216,216],#[140,146],#[143,143],#[216,216],#[216,216]],#[#[216,216],#[149,149],#[168,170],#[169,169],#[216,216]],#[#[216,216],#[216,216],#[171,171],#[172,173],#[216,216]],#[#[56,56],#[216,216],#[216,216],#[174,174],#[175,176]]],#[#[#[9,45],#[30,30],#[216,216],#[216,216],#[33,33]],#[#[216,216],#[177,183],#[180,180],#[216,216],#[216,216]],#[#[216,216],#[186,186],#[189,193],#[191,191],#[216,216]],#[#[216,216],#[216,216],#[195,195],#[197,198],#[216,216]],#[#[57,57],#[216,216],#[216,216],#[199,199],#[200,201]]],#[#[#[9,45],#[30,30],#[216,216],#[216,216],#[33,33]],#[#[216,216],#[177,183],#[180,180],#[216,216],#[216,216]],#[#[216,216],#[186,186],#[189,193],#[191,191],#[216,216]],#[#[216,216],#[216,216],#[195,195],#[197,198],#[216,216]],#[#[57,57],#[216,216],#[216,216],#[199,199],#[200,201]]],#[#[#[10,46],#[31,31],#[216,216],#[216,216],#[34,34]],#[#[216,216],#[178,184],#[181,181],#[216,216],#[216,216]],#[#[216,216],#[187,187],#[190,194],#[192,192],#[216,216]],#[#[216,216],#[216,216],#[196,196],#[202,203],#[216,216]],#[#[58,58],#[216,216],#[216,216],#[204,204],#[205,206]]],#[#[#[11,47],#[32,32],#[216,216],#[216,216],#[35,35]],#[#[216,216],#[179,185],#[182,182],#[216,216],#[216,216]],#[#[216,216],#[188,188],#[207,209],#[208,208],#[216,216]],#[#[216,216],#[216,216],#[210,210],#[211,212],#[216,216]],#[#[59,59],#[216,216],#[216,216],#[213,213],#[214,215]]],#[#[#[11,47],#[32,32],#[216,216],#[216,216],#[35,35]],#[#[216,216],#[179,185],#[182,182],#[216,216],#[216,216]],#[#[216,216],#[188,188],#[207,209],#[208,208],#[216,216]],#[#[216,216],#[216,216],#[210,210],#[211,212],#[216,216]],#[#[59,59],#[216,216],#[216,216],#[213,213],#[214,215]]]]
end A023393PackedLowAtlas


namespace A023393PackedLowAtlas
open A023393SortedAtlas

def ray (a : Nat) : Fin 8 := ⟨a%8,Nat.mod_lt _ (by decide)⟩

def physicalWord (shape a b : Nat) (flip : Bool) : List (Fin 8) :=
  let labels := (shapeAtlas[shape]?.getD ([],[])).1
  let low : List (Fin 8) := if flip then [1,0] else [0,1]
  labels.zipIdx.flatMap (fun (v,j) => ray v ::
    low.filter (fun l => decide (j=(if l=0 then a else b))))

def addrOf (s a b : Nat) (flip : Bool) : Nat :=
  let P := forbiddenAddr[s]?.getD #[]
  let Q := P[a]?.getD #[]
  let R := Q[b]?.getD #[]
  R[(if flip then 1 else 0)]?.getD 216

def checkChoice (s a b : Nat) (flip : Bool) : Bool :=
  if (a,b)∈lowAtlas then true else
    let i := addrOf s a b flip
    decide (i<wordBook.size ∧ wordBook[i]?.getD []=physicalWord s a b flip)

def checkShape (s : Nat) : Bool :=
  (List.range 5).all (fun a => (List.range 5).all (fun b =>
    checkChoice s a b false && checkChoice s a b true))

theorem address_shape_0 : checkShape 0=true := by decide +kernel
theorem address_shape_1 : checkShape 1=true := by decide +kernel
theorem address_shape_2 : checkShape 2=true := by decide +kernel
theorem address_shape_3 : checkShape 3=true := by decide +kernel
theorem address_shape_4 : checkShape 4=true := by decide +kernel
theorem address_shape_5 : checkShape 5=true := by decide +kernel
theorem address_shape_6 : checkShape 6=true := by decide +kernel
theorem address_shape_7 : checkShape 7=true := by decide +kernel
theorem address_shape_8 : checkShape 8=true := by decide +kernel
theorem address_shape_9 : checkShape 9=true := by decide +kernel
theorem address_shape_10 : checkShape 10=true := by decide +kernel
theorem address_shape_11 : checkShape 11=true := by decide +kernel
theorem address_shape_12 : checkShape 12=true := by decide +kernel
theorem address_shape_13 : checkShape 13=true := by decide +kernel
theorem address_shape_14 : checkShape 14=true := by decide +kernel
theorem address_shape_15 : checkShape 15=true := by decide +kernel
theorem address_shape_16 : checkShape 16=true := by decide +kernel
theorem address_shape_17 : checkShape 17=true := by decide +kernel

theorem checkAllShapes : (List.range 18).all checkShape=true := by
  have E : List.range 18=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] := by decide +kernel
  rw [E]
  simp only [List.all_cons,List.all_nil,address_shape_0,address_shape_1,address_shape_2,address_shape_3,address_shape_4,address_shape_5,address_shape_6,address_shape_7,address_shape_8,address_shape_9,address_shape_10,address_shape_11,address_shape_12,address_shape_13,address_shape_14,address_shape_15,address_shape_16,address_shape_17,Bool.and_self]

theorem address_sound {s a b : Nat} (hs : s<18) (ha : a<5) (hb : b<5)
    (flip : Bool) (h : (a,b)∉lowAtlas) :
    addrOf s a b flip<wordBook.size ∧
      wordBook[addrOf s a b flip]?.getD []=physicalWord s a b flip := by
  have A := (List.all_eq_true.mp checkAllShapes) s (List.mem_range.mpr hs)
  have B := (List.all_eq_true.mp A) a (List.mem_range.mpr ha)
  have C := (List.all_eq_true.mp B) b (List.mem_range.mpr hb)
  have F : checkChoice s a b flip=true := by
    cases flip
    · exact (Bool.and_eq_true_iff.mp C).1
    · exact (Bool.and_eq_true_iff.mp C).2
  exact of_decide_eq_true (by simpa only [checkChoice,if_neg h] using F)

#print axioms address_sound
end A023393PackedLowAtlas

namespace A023393PackedLowAtlas
open A023393M5 A023393HighestIntegerEvaluator

def B (band mode : Nat) : RadialBox :=
  ⟨fun i => ((lowBoxes[band]?.getD #[])[mode]?.getD #[])[i]?.getD 0,
   fun i => ((highBoxes[band]?.getD #[])[mode]?.getD #[])[i]?.getD 0⟩

def maskAt (band mode word : Nat) : Nat :=
  ((masks[band]?.getD #[])[mode]?.getD #[])[word]?.getD 0
def selected (w : List (Fin 8)) (mask : Nat) : List (Fin 8) :=
  w.filter (fun i => mask.testBit i.val)

def pairCode (i j : Fin 8) : Nat := 8*min i.val j.val+max i.val j.val

def endOf (a : Fin 8) : List (Fin 8)→Fin 8
  | [] => a
  | b::R => endOf b R
def legs (a : Fin 8) : List (Fin 8)→List Nat
  | [] => []
  | b::R => pairCode a b::legs b R
def cost (b : RadialBox) (w : List (Fin 8)) : Nat :=
  match w with
  | [] => 0
  | a::R =>
    ((legs a R).map (flatTick trig b)).sum+flatTick trig b (pairCode (endOf a R) a)

def accepted (band mode word : Nat) : Bool :=
  let m := maskAt band mode word
  if m=0 then true else
    let Q := selected (wordBook[word]?.getD []) m
    decide (2≤ Q.length ∧ 1000000 < cost (B band mode) Q)

def covered (band word : Nat) : Bool :=
  decide (0< maskAt band 0 word ∨ (0< maskAt band 1 word ∧ 0< maskAt band 2 word))

theorem table_good : tableOK trig=true := by decide +kernel
theorem word_book_good : wordBook.toList.all (fun w => decide (w.Nodup ∧ w.length=7))=true :=
  by decide +kernel
theorem actual_boxes_good : ∀ (b m : Fin 3) (i : Fin 8),
    0< (B b.val m.val).lo i.val ∧ (B b.val m.val).lo i.val≤ (B b.val m.val).hi i.val :=
  by decide +kernel

theorem covering_0 : (List.range 216).all (covered 0)=true := by decide +kernel
theorem sparse_left_0 : (List.range 216).all (accepted 0 1)=true := by decide +kernel
theorem sparse_right_0 : (List.range 216).all (accepted 0 2)=true := by decide +kernel

theorem root0_0 : (List.range' 0 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_12 : (List.range' 12 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_24 : (List.range' 24 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_36 : (List.range' 36 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_48 : (List.range' 48 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_60 : (List.range' 60 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_72 : (List.range' 72 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_84 : (List.range' 84 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_96 : (List.range' 96 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_108 : (List.range' 108 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_120 : (List.range' 120 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_132 : (List.range' 132 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_144 : (List.range' 144 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_156 : (List.range' 156 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_168 : (List.range' 168 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_180 : (List.range' 180 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_192 : (List.range' 192 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_204 : (List.range' 204 12).all (accepted 0 0)=true := by decide +kernel

theorem root_0 : (List.range 216).all (accepted 0 0)=true := by
  have E : List.range 216=List.range' 0 12++List.range' 12 12++List.range' 24 12++List.range' 36 12++List.range' 48 12++List.range' 60 12++List.range' 72 12++List.range' 84 12++List.range' 96 12++List.range' 108 12++List.range' 120 12++List.range' 132 12++List.range' 144 12++List.range' 156 12++List.range' 168 12++List.range' 180 12++List.range' 192 12++List.range' 204 12 := by decide +kernel
  rw [E]
  simp only [List.all_append,root0_0,root0_12,root0_24,root0_36,root0_48,root0_60,root0_72,root0_84,root0_96,root0_108,root0_120,root0_132,root0_144,root0_156,root0_168,root0_180,root0_192,root0_204,Bool.and_self]

theorem first_mask_checked {mode word : Nat}
    (hm : mode<3) (hw : word<216) (pos : 0< maskAt 0 mode word) :
    let Q := selected (wordBook[word]?.getD []) (maskAt 0 mode word)
    2≤ Q.length ∧ 1000000 < cost (B 0 mode) Q := by
  have H : (List.range 216).all (accepted 0 mode)=true := by
    have H0 : mode=0 ∨ mode=1 ∨ mode=2 := by omega
    rcases H0 with rfl|rfl|rfl
    · exact root_0
    · exact sparse_left_0
    · exact sparse_right_0
  have R := (List.all_eq_true.mp H) word (List.mem_range.mpr hw)
  exact of_decide_eq_true (by simpa only [accepted,if_neg (Nat.ne_of_gt pos)] using R)

theorem covering_1 : (List.range 216).all (covered 1)=true := by decide +kernel
theorem sparse_left_1 : (List.range 216).all (accepted 1 1)=true := by decide +kernel
theorem sparse_right_1 : (List.range 216).all (accepted 1 2)=true := by decide +kernel

theorem root1_0 : (List.range' 0 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_12 : (List.range' 12 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_24 : (List.range' 24 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_36 : (List.range' 36 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_48 : (List.range' 48 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_60 : (List.range' 60 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_72 : (List.range' 72 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_84 : (List.range' 84 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_96 : (List.range' 96 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_108 : (List.range' 108 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_120 : (List.range' 120 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_132 : (List.range' 132 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_144 : (List.range' 144 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_156 : (List.range' 156 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_168 : (List.range' 168 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_180 : (List.range' 180 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_192 : (List.range' 192 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_204 : (List.range' 204 12).all (accepted 1 0)=true := by decide +kernel

theorem root_1 : (List.range 216).all (accepted 1 0)=true := by
  have E : List.range 216=List.range' 0 12++List.range' 12 12++List.range' 24 12++List.range' 36 12++List.range' 48 12++List.range' 60 12++List.range' 72 12++List.range' 84 12++List.range' 96 12++List.range' 108 12++List.range' 120 12++List.range' 132 12++List.range' 144 12++List.range' 156 12++List.range' 168 12++List.range' 180 12++List.range' 192 12++List.range' 204 12 := by decide +kernel
  rw [E]
  simp only [List.all_append,root1_0,root1_12,root1_24,root1_36,root1_48,root1_60,root1_72,root1_84,root1_96,root1_108,root1_120,root1_132,root1_144,root1_156,root1_168,root1_180,root1_192,root1_204,Bool.and_self]

theorem middle_mask_checked {mode word : Nat}
    (hm : mode<3) (hw : word<216) (pos : 0< maskAt 1 mode word) :
    let Q := selected (wordBook[word]?.getD []) (maskAt 1 mode word)
    2≤ Q.length ∧ 1000000 < cost (B 1 mode) Q := by
  have H : (List.range 216).all (accepted 1 mode)=true := by
    have H0 : mode=0 ∨ mode=1 ∨ mode=2 := by omega
    rcases H0 with rfl|rfl|rfl
    · exact root_1
    · exact sparse_left_1
    · exact sparse_right_1
  have R := (List.all_eq_true.mp H) word (List.mem_range.mpr hw)
  exact of_decide_eq_true (by simpa only [accepted,if_neg (Nat.ne_of_gt pos)] using R)


#print axioms table_good
#print axioms actual_boxes_good
#print axioms covering_0
#print axioms first_mask_checked
#print axioms covering_1
#print axioms middle_mask_checked
end A023393PackedLowAtlas


namespace A023393PackedLowAtlas
open A023393M5 A023393HighestChartCosts A023393HighestIntegerEvaluator
open A023393HighestCornerBridge A023393HighestPersistentCuts A023393HighPhysicalWeights
open A023393SortedAtlas A023393ShortWordPerimeter A023393CertifiedShortWordCut
noncomputable section

theorem atlas_end_same (a : Fin 8) (R : List (Fin 8)) : endOf a R=tailEnd a R := by
  induction R generalizing a with
  | nil => rfl
  | cons b R ih => exact ih b

theorem atlas_legs_same (a : Fin 8) (R : List (Fin 8)) : legs a R=tailPairs a R := by
  induction R generalizing a with
  | nil => rfl
  | cons b R ih =>
    simp only [legs,tailPairs,ih b,pairCode,pair]

theorem atlas_cost_same (box : RadialBox) (host : List (Fin 8)) (m : Nat) :
    cost box (selected host m)=maskPerimeter trig box host m := by
  have S : selected host m=maskWord host m := rfl
  rw [S]
  cases E : maskWord host m with
  | nil => simp only [cost,maskPerimeter,E]
  | cons a R =>
    simp only [cost,maskPerimeter,E,atlas_end_same,atlas_legs_same,pairCode,pair]


private theorem finite_two : ∀ i : Fin 2,i=0 ∨ i=1 := by decide +kernel

theorem smaller_covering (band : Fin 2) : (List.range 216).all (covered band.val)=true := by
  rcases finite_two band with rfl|rfl
  · exact covering_0
  · exact covering_1

theorem smaller_mask_checked (band : Fin 2) {mode word : Nat}
    (hm : mode<3) (hw : word<216) (pos : 0< maskAt band.val mode word) :
    let Q := selected (wordBook[word]?.getD []) (maskAt band.val mode word)
    2≤ Q.length ∧ 1000000 < cost (B band.val mode) Q := by
  rcases finite_two band with rfl|rfl
  · exact first_mask_checked hm hw pos
  · exact middle_mask_checked hm hw pos

theorem smaller_child_rails :
    ∀ (band : Fin 2) (i : Fin 8),
      (B band.val 1).lo i.val=(B band.val 0).lo i.val ∧
      (B band.val 1).hi i.val=(if i=0 then 1480 else (B band.val 0).hi i.val) ∧
      (B band.val 2).lo i.val=(if i=0 ∨ i=1 then 1480 else (B band.val 0).lo i.val) ∧
      (B band.val 2).hi i.val=(B band.val 0).hi i.val := by decide +kernel

theorem smaller_covers_real_split (band : Fin 2) {y θ : Fin 8→ℝ}
    (hy : InBox (loLog (B band.val 0)) (hiLog (B band.val 0)) y) (S : SignedRays y θ) :
    (∃ m,0<m ∧ m<3 ∧ InBox (loLog (B band.val m)) (hiLog (B band.val m)) y) := by
  by_cases p : y 0≤ Real.log (rad 1480)
  · refine ⟨1,by decide,by decide,?_⟩
    intro i
    have R := smaller_child_rails band i
    constructor
    · simpa only [loLog,R.1] using (hy i).1
    · change y i≤ Real.log (rad ((B band.val 1).hi i.val))
      rw [R.2.1]
      by_cases h : i=0
      · subst i
        rw [if_pos rfl]
        exact p
      · rw [if_neg h]
        exact (hy i).2
  · refine ⟨2,by decide,by decide,?_⟩
    intro i
    have R := smaller_child_rails band i
    constructor
    · change Real.log (rad ((B band.val 2).lo i.val))≤ y i
      rw [R.2.2.1]
      by_cases h : i=0 ∨ i=1
      · rw [if_pos h]
        have q := (le_of_not_ge p)
        rcases h with rfl|rfl
        · exact q
        · exact q.trans (Real.exp_le_exp.mp (S.ordered (by decide : (0:Fin 8)≤ 1)))
      · rw [if_neg h]
        exact (hy i).1
    · simpa only [hiLog,R.2.2.2] using (hy i).2

theorem smaller_mode_positive {band : Fin 2} {mode i : Nat} (hm : mode<3) (hi : i<216)
    (hp : 0< maskAt band.val mode i) {y θ : Fin 8→ℝ}
    (hy : InBox (loLog (B band.val mode)) (hiLog (B band.val mode)) y) (S : SignedRays y θ)
    (hostDist : (wordBook[i]?.getD []).Nodup)
    (hostOrd : (wordBook[i]?.getD []).Pairwise (fun u v => θ u≤ θ v)) : False := by
  have R := smaller_mask_checked band hm hi hp
  have P (j : Nat) (hj : j<8) : 0< (B band.val mode).lo j ∧ (B band.val mode).lo j≤ (B band.val mode).hi j :=
    actual_boxes_good ⟨band.val,band.isLt.trans (by decide)⟩ ⟨mode,hm⟩ ⟨j,hj⟩
  exact positive_real_mask_impossible table_good P hy S (wordBook[i]?.getD []) hostDist hostOrd
    (maskAt band.val mode i) R.1 (by simpa only [atlas_cost_same] using R.2)

theorem smaller_no_certified_word (band : Fin 2) {i : Nat} (hi : i<216) {y θ : Fin 8→ℝ}
    (hy : InBox (loLog (B band.val 0)) (hiLog (B band.val 0)) y) (S : SignedRays y θ)
    (hostDist : (wordBook[i]?.getD []).Nodup)
    (hostOrd : (wordBook[i]?.getD []).Pairwise (fun u v => θ u≤ θ v)) : False := by
  have K : 0< maskAt band.val 0 i ∨ (0< maskAt band.val 1 i ∧ 0< maskAt band.val 2 i) :=
    of_decide_eq_true ((List.all_eq_true.mp (smaller_covering band)) i (List.mem_range.mpr hi))
  rcases K with H | H
  · exact smaller_mode_positive (band:=band) (by decide) hi H hy S hostDist hostOrd
  · obtain ⟨m,hm,hm',hy'⟩ := smaller_covers_real_split band hy S
    have J : m=1 ∨ m=2 := by omega
    rcases J with rfl|rfl
    · exact smaller_mode_positive (band:=band) (by decide) hi H.1 hy' S hostDist hostOrd
    · exact smaller_mode_positive (band:=band) (by decide) hi H.2 hy' S hostDist hostOrd

theorem smaller_forbidden_gap (band : Fin 2) {s a b : Nat} (hs : s<18) (ha : a<5) (hb : b<5) (flip : Bool)
    (bad : (a,b)∉lowAtlas) {y θ : Fin 8→ℝ}
    (hy : InBox (loLog (B band.val 0)) (hiLog (B band.val 0)) y) (S : SignedRays y θ)
    (dist : (physicalWord s a b flip).Nodup)
    (ord : (physicalWord s a b flip).Pairwise (fun u v => θ u≤ θ v)) : False := by
  have H := address_sound hs ha hb flip bad
  have hsize : wordBook.size=216 := by decide +kernel
  have idx : addrOf s a b flip<216 := by simpa only [hsize] using H.1
  exact smaller_no_certified_word band idx hy S
    (by simpa only [H.2] using dist) (by simpa only [H.2] using ord)

#print axioms smaller_child_rails
#print axioms smaller_covers_real_split
#print axioms smaller_no_certified_word
#print axioms smaller_forbidden_gap
end
end A023393PackedLowAtlas
