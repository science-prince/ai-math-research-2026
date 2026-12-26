import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
#print axioms A023393RealCirculation.sep_cap
#print axioms A023393RealCirculation.angle_of_directed_gap
#print axioms A023393RealCirculation.gap_cost_le
#print axioms A023393RealCirculation.trace_of_walk
#print axioms A023393RealCirculation.trace_le
#print axioms A023393RealCirculation.circulation_le
