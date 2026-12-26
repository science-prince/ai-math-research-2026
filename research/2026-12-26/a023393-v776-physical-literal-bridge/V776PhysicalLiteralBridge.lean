import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


open Set

namespace A023393RealCirculation

noncomputable section

structure Arc (ι : Type) where
  src : ι
  dst : ι
  wrap : Bool

def gapCost {ι : Type} (e : Arc ι) (a : ℝ) : ℝ :=
  a - if e.wrap then Real.pi else 0

def cap (r s : ℝ) : ℝ := (r^2+s^2-4)/(2*r*s)
def chord (r s c : ℝ) : ℝ := r^2+s^2-2*r*s*c
def sep (r s t : ℝ) : Prop := 4≤chord r s (Real.cos t) ∧ 4≤chord r s (-Real.cos t)
def angle (r s : ℝ) : ℝ := Real.arccos (max 0 (cap r s))

theorem sep_cap {r s c : ℝ} (hr : 0<r) (hs : 0<s) (H : 4≤chord r s c) : c≤cap r s := by
  apply (le_div_iff₀ (mul_pos (mul_pos zero_lt_two hr) hs)).2
  unfold chord at H
  nlinarith only [H]

theorem angle_of_directed_gap {r s d : ℝ} (hr : 0<r) (hs : 0<s)
    (hd : d∈Icc 0 Real.pi) (H : sep r s d) : angle r s≤d ∧ angle r s≤Real.pi-d := by
  have hd' : Real.pi-d∈Icc (0:ℝ) Real.pi := ⟨sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩
  have p := sep_cap hr hs H.1
  have q := sep_cap hr hs H.2
  have z : Real.cos (Real.pi-d)≤cap r s := by simpa only [Real.cos_pi_sub] using q
  have p' := Real.arccos_le_arccos (p.trans (le_max_right 0 _))
  have q' := Real.arccos_le_arccos (z.trans (le_max_right 0 _))
  have L : Real.arccos (Real.cos d)=d := Real.arccos_cos hd.1 hd.2
  have R : Real.arccos (Real.cos (Real.pi-d))=Real.pi-d :=
    Real.arccos_cos hd'.1 hd'.2
  rw [L] at p'
  rw [R] at q'
  exact ⟨p',q'⟩

theorem gap_cost_le {ι : Type} {r θ : ι → ℝ} {e : Arc ι} {a : ℝ}
    (hs : 0<r e.src) (ht : 0<r e.dst)
    (S : θ e.src∈Icc 0 Real.pi) (T : θ e.dst∈Icc 0 Real.pi)
    (order : if e.wrap then θ e.dst≤θ e.src else θ e.src≤θ e.dst)
    (H : sep (r e.src) (r e.dst) (θ e.dst-θ e.src))
    (bound : a≤angle (r e.src) (r e.dst)) :
    gapCost e a≤θ e.dst-θ e.src := by
  rcases e with ⟨i,j,w⟩
  cases w
  · simp only [Bool.false_eq_true, if_false] at order
    change a-0≤θ j-θ i
    have D : θ j-θ i∈Icc (0:ℝ) Real.pi :=
      ⟨sub_nonneg.mpr order,(sub_le_self _ S.1).trans T.2⟩
    simpa only [sub_zero] using bound.trans (angle_of_directed_gap hs ht D H).1
  · simp only [if_true] at order
    change a-Real.pi≤θ j-θ i
    have D : θ i-θ j∈Icc (0:ℝ) Real.pi :=
      ⟨sub_nonneg.mpr order,(sub_le_self _ T.1).trans S.2⟩
    have C : Real.cos (θ j-θ i)=Real.cos (θ i-θ j) := by
      rw [←neg_sub (θ i) (θ j),Real.cos_neg]
    have H' : sep (r i) (r j) (θ i-θ j) := by simpa only [sep,C] using H
    have hk := bound.trans (angle_of_directed_gap hs ht D H').2
    linarith only [hk]

inductive Trace {ι : Type} : ι → ι → List (Arc ι) → Prop
  | nil (i : ι) : Trace i i []
  | cons {i j k : ι} {rest : List (Arc ι)} (wrap : Bool) :
    Trace j k rest → Trace i k (⟨i,j,wrap⟩::rest)

def walkFrom {ι : Type} [DecidableEq ι] (i : ι) : List (Arc ι) → Option ι
  | [] => some i
  | e::es => if e.src=i then walkFrom e.dst es else none

theorem trace_of_walk {ι : Type} [DecidableEq ι] {i j : ι} {es : List (Arc ι)}
    (h : walkFrom i es=some j) : Trace i j es := by
  induction es generalizing i with
  | nil =>
      have eq : i=j := Option.some.inj h
      subst j
      exact .nil i
  | cons e rest ih =>
      rcases e with ⟨u,v,w⟩
      have h' : (if u=i then walkFrom v rest else none)=some j := h
      split at h'
      next g =>
        subst i
        exact .cons w (ih h')
      next =>
        contradiction

def traceCost {ι : Type} (bound : Arc ι→ℝ) (t : List (Arc ι)) : ℝ :=
  (t.map (fun e => gapCost e (bound e))).sum

theorem trace_le {ι : Type} {r θ : ι → ℝ} {bound : Arc ι→ℝ} {i j : ι}
    {es : List (Arc ι)} (trace : Trace i j es)
    (hr : ∀ i,0<r i) (ht : ∀ i,θ i∈Icc 0 Real.pi)
    (H : ∀ e∈es, (if e.wrap then θ e.dst≤θ e.src else θ e.src≤θ e.dst)
      ∧ sep (r e.src) (r e.dst) (θ e.dst-θ e.src)
      ∧ bound e≤angle (r e.src) (r e.dst)) :
    traceCost bound es≤θ j-θ i := by
  induction trace with
  | nil u => simp [traceCost]
  | @cons u v w rest p tr ih =>
    let e : Arc ι := ⟨u,v,p⟩
    have hrst := ih (fun a ha => H a (List.mem_cons_of_mem _ ha))
    have hh := H e (List.mem_cons_self)
    have he := gap_cost_le (hr u) (hr v) (ht u) (ht v) hh.1 hh.2.1 hh.2.2
    change gapCost e (bound e)+traceCost bound rest≤θ w-θ u
    change gapCost e (bound e)≤θ v-θ u at he
    linarith only [he,hrst]

def weightedTotal {ι : Type} (bound : Arc ι→ℝ) (ls : List (Nat×List (Arc ι))) : ℝ :=
  (ls.map (fun q => (q.1:ℝ)*traceCost bound q.2)).sum

theorem circulation_le {ι : Type} {r θ : ι → ℝ} {bound : Arc ι→ℝ}
    {ls : List (Nat×List (Arc ι))}
    (hr : ∀ i,0<r i) (ht : ∀ i,θ i∈Icc 0 Real.pi)
    (walk : ∀ q∈ls, ∃ i,Trace i i q.2)
    (H : ∀ q∈ls,∀ e∈q.2, (if e.wrap then θ e.dst≤θ e.src else θ e.src≤θ e.dst)
      ∧ sep (r e.src) (r e.dst) (θ e.dst-θ e.src)
      ∧ bound e≤angle (r e.src) (r e.dst)) :
    weightedTotal bound ls≤0 := by
  induction ls with
  | nil => simp [weightedTotal]
  | cons e es ih =>
    have hE : e∈e::es := List.mem_cons_self
    obtain ⟨i,hi⟩ := walk e hE
    have first := trace_le hi hr ht (H e hE)
    have f0 : traceCost bound e.2≤0 := by simpa only [sub_self] using first
    have W : (0:ℝ)≤e.1 := Nat.cast_nonneg _
    have first_nonpos := mul_nonpos_of_nonneg_of_nonpos W f0
    have rest := ih (fun q hq => walk q (List.mem_cons_of_mem _ hq))
      (fun q hq => H q (List.mem_cons_of_mem _ hq))
    change (e.1:ℝ)*traceCost bound e.2+weightedTotal bound es≤0
    linarith only [first_nonpos,rest]

end
end A023393RealCirculation

open scoped BigOperators

namespace A023393FinalLiteralCertificates
structure WeightedRow where
  weight : Int
  coefficients : Array Int
  upper : Int

structure Cell where
  affine : Array Int
  constant : Int
  divisor : Int
  terms : List WeightedRow

def entry (v : Array Int) (i : Nat) : Int := (v[i]?).getD 0

def combine (ls : List WeightedRow) (i : Nat) : Int :=
  match ls with
  | [] => 0
  | h :: q => h.weight * entry h.coefficients i + combine q i

def combineBounds : List WeightedRow → Int
  | [] => 0
  | h :: q => h.weight * h.upper + combineBounds q

def good (c : Cell) : Bool :=
  (c.terms.all fun w => decide (0 ≤ w.weight)) &&
    ((List.range 7).all (fun i => decide (combine c.terms i = -entry c.affine i)) &&
      decide (combineBounds c.terms < c.constant ∧ 0 < c.divisor))

noncomputable def eval (a : Array Int) (x : Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 7, (entry a i.val : ℝ) * x i

noncomputable def realSum (x : Fin 7 → ℝ) : List WeightedRow → ℝ
  | [] => 0
  | t :: ts => (t.weight : ℝ) * eval t.coefficients x + realSum x ts

theorem combine_real (x : Fin 7 → ℝ) (ts : List WeightedRow) :
    (∑ i : Fin 7, (combine ts i.val : ℝ) * x i) = realSum x ts := by
  induction ts with
  | nil => simp [combine, realSum]
  | cons t ts ih =>
    simp only [combine, Int.cast_add, Int.cast_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, realSum, eval, Finset.mul_sum, ih]

theorem realSum_bounded (x : Fin 7 → ℝ) (ts : List WeightedRow)
    (W : ∀ t ∈ ts, 0 ≤ t.weight)
    (H : ∀ t ∈ ts, eval t.coefficients x ≤ (t.upper : ℝ)) :
    realSum x ts ≤ (combineBounds ts : ℝ) := by
  induction ts with
  | nil => simp [realSum, combineBounds]
  | cons t ts ih =>
    have a : 0 ≤ (t.weight : ℝ) := by
      have w0 : (0:Int) ≤ t.weight := W t (by simp)
      exact_mod_cast w0
    have b := mul_le_mul_of_nonneg_left (H t (by simp)) a
    have d := ih (fun u h => W u (by simp [h])) (fun u h => H u (by simp [h]))
    simpa only [realSum, combineBounds, Int.cast_add, Int.cast_mul] using add_le_add b d

theorem verified_cell_positive (c : Cell) (h : good c = true) (x : Fin 7 → ℝ)
    (domain : ∀ t ∈ c.terms, eval t.coefficients x ≤ (t.upper : ℝ)) :
    0 < ((c.constant : ℝ) + eval c.affine x) / (c.divisor : ℝ) := by
  have a := Bool.and_eq_true_iff.mp h
  have b := Bool.and_eq_true_iff.mp a.2
  have ww : ∀ r ∈ c.terms, 0 ≤ r.weight :=
    fun r hr => of_decide_eq_true (List.all_eq_true.mp a.1 r hr)
  have ne : ∀ i : Fin 7, combine c.terms i.val = -entry c.affine i.val := by
    intro i
    exact of_decide_eq_true (List.all_eq_true.mp b.1 i.val (List.mem_range.mpr i.isLt))
  have nereal : ∀ i : Fin 7, (combine c.terms i.val : ℝ) = -(entry c.affine i.val : ℝ) := by
    intro i
    rw [ne, Int.cast_neg]
  have bound : combineBounds c.terms < c.constant ∧ 0 < c.divisor := of_decide_eq_true b.2
  have order : (combineBounds c.terms : ℝ) < (c.constant : ℝ) := Int.cast_lt.mpr bound.1
  have wt := realSum_bounded x c.terms ww domain
  have negEval : realSum x c.terms = -eval c.affine x := by
    rw [← combine_real]
    simp only [nereal, neg_mul, eval, Finset.sum_neg_distrib]
  rw [negEval] at wt
  exact div_pos (by linarith only [wt, order]) (Int.cast_pos.mpr bound.2)





structure LiteralStep where
  src : Nat
  dst : Nat
  wrap : Bool
  row : Array Int
  constant : Int

structure LiteralWalk where
  weight : Nat
  steps : List LiteralStep

structure LiteralLeaf where
  geometry : Cell
  arcs : List LiteralWalk

def trailFrom (i : Nat) : List LiteralStep → Option Nat
  | [] => some i
  | a :: as => if i = a.src then trailFrom a.dst as else none

def saneStep (s : LiteralStep) : Bool :=
  decide (s.src < 14 ∧ s.dst < 14 ∧ s.src ≠ s.dst ∧ s.row.size = 7)

def closedWalk (t : LiteralWalk) : Bool :=
  match t.steps with
  | [] => false
  | s::_ => decide (0<t.weight ∧ trailFrom s.src t.steps=some s.src) && t.steps.all saneStep

def stepConst (D : Int) (s : LiteralStep) : Int :=
  s.constant - if s.wrap then D*1000000 else 0

def stepsCoeff (i : Nat) : List LiteralStep → Int
  | [] => 0
  | a :: as => entry a.row i + stepsCoeff i as

def stepsConst (D : Int) : List LiteralStep → Int
  | [] => 0
  | a :: as => stepConst D a + stepsConst D as

def walkCoeff (i : Nat) : List LiteralWalk → Int
  | [] => 0
  | t :: ts => (t.weight:Int)*stepsCoeff i t.steps + walkCoeff i ts

def walkConst (D : Int) : List LiteralWalk → Int
  | [] => 0
  | t :: ts => (t.weight:Int)*stepsConst D t.steps + walkConst D ts

def leafVerified (c : LiteralLeaf) : Bool :=
  good c.geometry && (c.arcs.all closedWalk &&
    ((List.range 7).all (fun i => decide (walkCoeff i c.arcs = entry c.geometry.affine i)) &&
      decide (walkConst c.geometry.divisor c.arcs = c.geometry.constant)))


open Set
open scoped BigOperators

noncomputable section

def arcOf (s : LiteralStep) : A023393RealCirculation.Arc Nat := ⟨s.src,s.dst,s.wrap⟩

noncomputable def realNumer (D : Int) (x : Fin 7→ℝ) (s : LiteralStep) : ℝ :=
  eval s.row x + (stepConst D s : ℝ)

noncomputable def realSteps (D : Int) (x : Fin 7→ℝ) : List LiteralStep → ℝ
  | [] => 0
  | s::ss => realNumer D x s + realSteps D x ss

noncomputable def realWalks (D : Int) (x : Fin 7→ℝ) : List LiteralWalk → ℝ
  | [] => 0
  | w::ws => (w.weight:ℝ)*realSteps D x w.steps + realWalks D x ws

theorem realSteps_as_integer_row (D : Int) (x : Fin 7→ℝ) (ss : List LiteralStep) :
    (∑ i : Fin 7, (stepsCoeff i.val ss : ℝ)*x i)+(stepsConst D ss : ℝ)=realSteps D x ss := by
  induction ss with
  | nil => simp [stepsCoeff,stepsConst,realSteps]
  | cons s ss ih =>
    simp only [stepsCoeff,stepsConst,Int.cast_add,add_mul,Finset.sum_add_distrib,realSteps,realNumer,eval]
    rw [←ih]
    ring

theorem realWalks_as_integer_row (D : Int) (x : Fin 7→ℝ) (ws : List LiteralWalk) :
    (∑ i : Fin 7, (walkCoeff i.val ws : ℝ)*x i)+(walkConst D ws : ℝ)=realWalks D x ws := by
  induction ws with
  | nil => simp [walkCoeff,walkConst,realWalks]
  | cons w ws ih =>
    simp only [walkCoeff,walkConst,Int.cast_add,Int.cast_natCast,Int.cast_mul,add_mul,mul_assoc,Finset.sum_add_distrib,realWalks]
    rw [←realSteps_as_integer_row,←ih,mul_add,Finset.mul_sum]
    ring

theorem signed_term_identity (D : Int) (x : Fin 7→ℝ) (s : LiteralStep) (k : ℝ)
    (kp : k*((D:ℝ)*1000000)=Real.pi) :
    k*realNumer D x s=A023393RealCirculation.gapCost (arcOf s) (k*(eval s.row x+(s.constant:ℝ))) := by
  rcases s with ⟨i,j,b,w,n⟩
  cases b
  · change k*(eval w x+((n-0:Int):ℝ))=k*(eval w x+(n:ℝ))-0
    rw [sub_zero,sub_zero]
  · change k*(eval w x+((n-D*1000000:Int):ℝ))=k*(eval w x+(n:ℝ))-Real.pi
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    rw [←kp]
    ring

theorem signed_walk_le {D : Int} {x : Fin 7→ℝ} {k : ℝ} {θ : Nat→ℝ}
    {ss : List LiteralStep} {i j : Nat} (trace : trailFrom i ss=some j)
    (H : ∀ s∈ss,k*realNumer D x s≤θ s.dst-θ s.src) :
    k*realSteps D x ss≤θ j-θ i := by
  induction ss generalizing i with
  | nil =>
    have E : i=j := Option.some.inj trace
    subst j
    simp [realSteps]
  | cons s ss ih =>
    have hx : (if i=s.src then trailFrom s.dst ss else none)=some j := trace
    split at hx
    next I =>
      have q := ih hx (fun u hu => H u (List.mem_cons_of_mem s hu))
      have q' := H s List.mem_cons_self
      change k*(realNumer D x s+realSteps D x ss)≤θ j-θ i
      rw [I,mul_add]
      linarith only [q,q']
    next => contradiction

theorem signed_walks_nonpos {D : Int} {x : Fin 7→ℝ} {k : ℝ} {θ : Nat→ℝ}
    {ws : List LiteralWalk} (closed : ws.all closedWalk=true)
    (H : ∀ w∈ws,∀ s∈w.steps,k*realNumer D x s≤θ s.dst-θ s.src) :
    k*realWalks D x ws≤0 := by
  induction ws with
  | nil => simp [realWalks]
  | cons w ws ih =>
    have E : closedWalk w=true ∧ ws.all closedWalk=true :=
      Bool.and_eq_true_iff.mp closed
    have tail := ih E.2 (fun w' hw' => H w' (List.mem_cons_of_mem w hw'))
    have h0 : k*realSteps D x w.steps≤0 := by
      cases W : w.steps with
      | nil => simp [realSteps]
      | cons a as =>
        have hw : closedWalk w=true := E.1
        unfold closedWalk at hw
        simp only [W] at hw
        have go : trailFrom a.src (a::as)=some a.src :=
          (of_decide_eq_true (Bool.and_eq_true_iff.mp hw).1 : (0<w.weight ∧ trailFrom a.src (a::as)=some a.src)).2
        have hstep : ∀ s∈(a::as),k*realNumer D x s≤θ s.dst-θ s.src := by
          rw [←W]
          exact H w List.mem_cons_self
        simpa only [sub_self] using signed_walk_le go hstep
    have w0 : (0:ℝ)≤w.weight := Nat.cast_nonneg _
    have ht := mul_nonpos_of_nonneg_of_nonpos w0 h0
    change k*((w.weight:ℝ)*realSteps D x w.steps+realWalks D x ws)≤0
    rw [mul_add]
    have swap : k*((w.weight:ℝ)*realSteps D x w.steps)=(w.weight:ℝ)*(k*realSteps D x w.steps) := by ring
    rw [swap]
    linarith only [ht,tail]

theorem certificate_angular_infeasible {c : LiteralLeaf} (cert : leafVerified c=true) (x : Fin 7→ℝ)
    {r θ : Nat→ℝ} (hr : ∀ i,0<r i) (ht : ∀ i,θ i∈Icc 0 Real.pi)
    (domain : ∀ t∈c.geometry.terms, eval t.coefficients x≤(t.upper:ℝ))
    (physical : ∀ w∈c.arcs,∀ e∈w.steps,
      (if e.wrap then θ e.dst≤θ e.src else θ e.src≤θ e.dst)
      ∧ A023393RealCirculation.sep (r e.src) (r e.dst) (θ e.dst-θ e.src)
      ∧ (Real.pi/((c.geometry.divisor:ℝ)*1000000))*(eval e.row x+(e.constant:ℝ))
        ≤A023393RealCirculation.angle (r e.src) (r e.dst)) : False := by
  have D := Bool.and_eq_true_iff.mp cert
  have data := Bool.and_eq_true_iff.mp D.2
  have rowMatch := Bool.and_eq_true_iff.mp data.2
  have cst : walkConst c.geometry.divisor c.arcs=c.geometry.constant :=
    of_decide_eq_true rowMatch.2
  have row (i : Fin 7) : walkCoeff i.val c.arcs=entry c.geometry.affine i.val :=
    of_decide_eq_true (List.all_eq_true.mp rowMatch.1 i.val (List.mem_range.mpr i.isLt))
  have Z := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp D.1).2
  have B : combineBounds c.geometry.terms<c.geometry.constant ∧ 0<c.geometry.divisor :=
    of_decide_eq_true Z.2
  let D0 := c.geometry.divisor
  let k : ℝ := Real.pi/((D0:ℝ)*1000000)
  have hD : 0<(D0:ℝ) := Int.cast_pos.mpr B.2
  have tp : 0<(D0:ℝ)*1000000 := mul_pos hD (by norm_num)
  have kp : k*((D0:ℝ)*1000000)=Real.pi := div_mul_cancel₀ Real.pi tp.ne'
  have kpos : 0<k := div_pos Real.pi_pos tp
  have phase (w : LiteralWalk) (hw : w∈c.arcs) (e : LiteralStep) (he : e∈w.steps) :
      k*realNumer D0 x e≤θ e.dst-θ e.src := by
    have E := physical w hw e he
    rw [signed_term_identity _ _ _ _ kp]
    exact A023393RealCirculation.gap_cost_le (e:=arcOf e) (hr e.src) (hr e.dst) (ht e.src) (ht e.dst)
      E.1 E.2.1 E.2.2
  have G := signed_walks_nonpos (x:=x) data.1 phase
  have Eq : realWalks D0 x c.arcs=eval c.geometry.affine x+(c.geometry.constant:ℝ) := by
    rw [←realWalks_as_integer_row]
    change (∑ i : Fin 7, (walkCoeff i.val c.arcs : ℝ)*x i)+(walkConst c.geometry.divisor c.arcs:ℝ)=_
    simp only [row,cst,eval]
  rw [Eq] at G
  have pos := verified_cell_positive c.geometry D.1 x domain
  have N : 0<(c.geometry.constant:ℝ)+eval c.geometry.affine x := by
    have H := (lt_div_iff₀ hD).mp pos
    simpa only [zero_mul] using H
  have F : 0<k*(eval c.geometry.affine x+(c.geometry.constant:ℝ)) := by
    apply mul_pos kpos
    linarith only [N]
  exact (not_lt_of_ge G) F

end
end A023393FinalLiteralCertificates

#print axioms A023393FinalLiteralCertificates.realSteps_as_integer_row
#print axioms A023393FinalLiteralCertificates.realWalks_as_integer_row
#print axioms A023393FinalLiteralCertificates.signed_term_identity
#print axioms A023393FinalLiteralCertificates.signed_walk_le
#print axioms A023393FinalLiteralCertificates.signed_walks_nonpos
#print axioms A023393FinalLiteralCertificates.certificate_angular_infeasible
