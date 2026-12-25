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
    (hstep : ∀ k<n, d ≤ a (k+1)-a k) :
    ∀ j≤n, ∀ i≤j, ((j:ℝ)-(i:ℝ))*d ≤ a j-a i := by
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
    · have hi' : i≤j := by omega
      have hj' : j≤n := by omega
      have H := ih hj' i hi'
      have J := hstep j (by omega)
      rw [Nat.cast_succ]
      nlinarith only [H,J]

/-- Real interval chart for one interior phase in ordinary slot k. -/
theorem slot_bounds (s : Fin 7 → ℝ) (k : Fin 6) (x h d u K δ : ℝ)
    (hδ : δ=K-6*d-2*h)
    (hs0 : 0≤s k.castSucc) (hs1 : s k.succ≤δ)
    (hleft : h+(k.val:ℝ)*d+s k.castSucc+u≤x)
    (hright : x≤h+(k.succ.val:ℝ)*d+s k.succ-u) :
    (k.val:ℝ)*d+h+u≤x ∧ (5-(k.val:ℝ))*d+h+u-K≤-x := by
  have hk : (k.succ.val:ℝ)=(k.val:ℝ)+1 := by norm_num [Fin.val_succ]
  rw [hk] at hright
  constructor
  · linarith only [hs0,hleft]
  · nlinarith only [hs1,hright,hδ]

/-- Between two distinct occupied ordinary slots the slack terms have
the right order, giving one cross edge whose coefficients are positive. -/
theorem slot_cross (s : Fin 7 → ℝ) (hs : Monotone s)
    (k l : Fin 6) (hkl : k.val+1≤l.val) (x y h d u v : ℝ)
    (hx : x≤h+(k.succ.val:ℝ)*d+s k.succ-u)
    (hy : h+(l.val:ℝ)*d+s l.castSucc+v≤y) :
    ((l.val:ℝ)-(k.val:ℝ)-1)*d+u+v≤y-x := by
  have hm : k.succ≤l.castSucc := by
    change k.val+1≤l.val
    exact hkl
  have hk : (k.succ.val:ℝ)=(k.val:ℝ)+1 := by norm_num [Fin.val_succ]
  rw [hk] at hx
  nlinarith only [hx,hy,hs hm]

/-- Eliminating one or both low phase variables is just telescoping
existing signed difference inequalities; validity does not require
testing feasibility of the projected system. -/
theorem through_one {x y z a b : ℝ} (ha : a≤y-x) (hb : b≤z-y) : a+b≤z-x :=
  by linarith only [ha,hb]

theorem through_two {x y z t a b c : ℝ}
    (ha : a≤y-x) (hb : b≤z-y) (hc : c≤t-z) : a+b+c≤t-x :=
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
    (h : LowerWalk t i i w) (hp : 0<w.sum) : False :=
  by linarith only [h.sum_le,hp]

/-- Any circular directed edge validates a forward and a wrap edge. -/
theorem oriented_pair_edges {K x y a : ℝ}
    (h₁ : a≤y-x) (h₂ : a≤K-(y-x)) : a≤y-x ∧ a-K≤x-y :=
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
      have hb : b≠a := Ne.symm hp.1
      have hg : ∀ t∈Icc (l a) (h a), |Real.exp t-Real.exp (y b)|≤2 := by
        intro t ht
        simpa only [Function.update_self,Function.update_of_ne hb] using
          hp.2 (Function.update y a t) (mem_update hy ht)
      simpa only [Piece.value,Function.update_self,Function.update_of_ne hb] using
        angular_log_concave (Real.exp_pos (y b)) (convex_Icc (l a) (h a)) hg
    · by_cases hib : i=b
      · subst i
        have ha : a≠b := hp.1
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
    (hc : ∀ y, InBox l h y → (∀ i, y i=l i ∨ y i=h i) → 0<score c ps y) :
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
    (ha : l₁≤a ∧ a≤u₁) (hb : l₂≤b ∧ b≤u₂)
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
    (hc : ∀ k, hi k-lo k≤cap)
    (hx : ∀ i, lo (slot i)+g i≤x i ∧ x i≤hi (slot i)-g i)
    (hW : ∀ i j, i≠j → x i≤x j → W i j≤x j-x i)
    (hover : ∀ i j, i≠j → cap<g i+W i j+g j) : False := by
  have hd : ∀ i j, i≠j → slot i=slot j → x i≤x j → False := by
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
    (h₀ : m01≤b-a) (h₁ : m12≤c-b) (h₂ : m02≤K-(c-a)) :
    (b-a≤K-m12-m02) ∧ (c-b≤K-m01-m02) ∧
      (K-(c-a)≤K-m01-m12) :=
  ⟨by linarith only [h₁,h₂],
    by linarith only [h₀,h₂],by linarith only [h₀,h₁]⟩

theorem three_total {a b c K m01 m02 m12 : ℝ}
    (h₀ : m01≤b-a) (h₁ : m12≤c-b) (h₂ : m02≤K-(c-a)) :
    m01+m02+m12≤K := by linarith only [h₀,h₁,h₂]

#print axioms no_four_of_three
#print axioms three_caps

end A023393ThreeGapCapacity

namespace A023393ProjectiveNormalize
noncomputable section

def rotate (a x : ℝ) : ℝ := if x<a then x-a+Real.pi else x-a

def reflect (x : ℝ) : ℝ := if x=0 then 0 else Real.pi-x

theorem rotate_range {a x : ℝ}
    (ha : 0≤a ∧ a≤Real.pi) (hx : 0≤x ∧ x≤Real.pi) :
    0≤rotate a x ∧ rotate a x≤Real.pi := by
  by_cases h : x<a
  · simp only [rotate, if_pos h]
    exact ⟨by linarith only [hx.1,ha.2], by linarith only [h]⟩
  · simp only [rotate, if_neg h]
    exact ⟨sub_nonneg.mpr (le_of_not_gt h), by linarith only [ha.1,hx.2]⟩

theorem reflect_range {x : ℝ} (hx : 0≤x ∧ x≤Real.pi) :
    0≤reflect x ∧ reflect x≤Real.pi := by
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
  by_cases hx : x<a <;> by_cases hy : y<a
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
    (H : 4≤a^2+b^2-2*a*b*z ∧ 4≤a^2+b^2-2*a*b*(-z))
    (h : z'=z ∨ z'=(-z)) :
    4≤a^2+b^2-2*a*b*z' ∧ 4≤a^2+b^2-2*a*b*(-z') := by
  rcases h with rfl | rfl
  · exact H
  · rw [neg_neg]
    exact H.symm

theorem reflect_strict {x y : ℝ} (hx : 0<x) (hy : 0<y) (hxy : x<y) :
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
    (h0 : a 0≤x) (h6 : x≤a 6) :
    ∃ k : Fin 6, a k.castSucc≤x ∧ x≤a k.succ := by
  by_cases h1 : x≤a 1
  · exact ⟨0,h0,h1⟩
  by_cases h2 : x≤a 2
  · exact ⟨1,le_of_not_ge h1,h2⟩
  by_cases h3 : x≤a 3
  · exact ⟨2,le_of_not_ge h2,h3⟩
  by_cases h4 : x≤a 4
  · exact ⟨3,le_of_not_ge h3,h4⟩
  by_cases h5 : x≤a 5
  · exact ⟨4,le_of_not_ge h4,h5⟩
  · exact ⟨5,le_of_not_ge h5,h6⟩

/-- One marked ray fixes two short outer portions. A chord too large
to fit in either marked-side interval forces an ordinary slot. -/
theorem inside_chain {a b x K h d t : ℝ}
    (ha : a≤K-6*d-h) (hb : K-b≤K-6*d-h)
    (hl : t≤x) (hr : t≤K-x) (ht : K-6*d-h<t) :
    a≤x ∧ x≤b := by
  exact ⟨by linarith only [ha,hl,ht],by linarith only [hb,hr,ht]⟩

theorem slot_increasing {a : Fin 7 → ℝ} (H : Monotone a)
    {i j : Fin 6} {x y : ℝ} (hx : a i.castSucc≤x)
    (hy : y≤a j.succ) (hxy : x<y) : i≤j := by
  by_contra! h
  have hef : j.succ ≤ i.castSucc := by
    change j.val + 1 ≤ i.val
    have Hn : j.val < i.val := h
    omega
  exact (not_lt_of_ge ((hy.trans (H hef)).trans hx)) hxy

theorem span_two {a b x y u v w cap : ℝ} (hlo : a+u≤x)
    (hmid : w≤y-x) (hhi : y≤b-v) (hcap : b-a≤cap) :
    u+w+v≤cap := by linarith only [hlo,hmid,hhi,hcap]

theorem span_three {a b x y z u v w₀ w₁ cap : ℝ}
    (hlo : a+u≤x) (h₀ : w₀≤y-x) (h₁ : w₁≤z-y)
    (hhi : z≤b-v) (hcap : b-a≤cap) :
    u+w₀+w₁+v≤cap := by linarith only [hlo,h₀,h₁,hhi,hcap]

#print axioms bracket
#print axioms inside_chain
#print axioms slot_increasing

end A023393OrdinarySlot

namespace A023393CertifiedHighAngles
noncomputable section
def tick (k : Int) : ℝ := (k:ℝ)*(Real.pi/1000000)

theorem tick_pos {k : Int} (hk : 0<k) : 0<tick k := by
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
