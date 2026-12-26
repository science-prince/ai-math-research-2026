import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option autoImplicit false
set_option warningAsError true
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
set_option maxHeartbeats 1000000
namespace A023393Geometry

abbrev Pt := ℝ × ℝ

def sq (p : Pt) : ℝ := p.1 ^ 2 + p.2 ^ 2
def diff (p q : Pt) : Pt := (p.1-q.1,p.2-q.2)
def dip (p q : Pt) : Pt := ((p.1-q.1)/2,(p.2-q.2)/2)
def mid (p q : Pt) : Pt := ((p.1+q.1)/2,(p.2+q.2)/2)
def neg (p : Pt) : Pt := (-p.1,-p.2)
def scale (r : ℝ) (p : Pt) : Pt := (r*p.1,r*p.2)

theorem sq_nonnegative (p : Pt) : 0 ≤ sq p := by
  unfold sq
  positivity

theorem norm_pair (a b : Pt) :
    sq (dip a b) + sq (mid a b) = (sq a + sq b)/2 := by
  simp [sq,dip,mid] <;> ring

theorem midpoint_symmetric (a b : Pt) : mid a b = mid b a := by
  ext <;> simp [mid] <;> ring

theorem diplacement_neg (a b : Pt) : dip b a = neg (dip a b) := by
  ext <;> simp [dip,neg] <;> ring

theorem diploma (a b c d : Pt) :
    sq (diff (dip a b) (dip c d)) + sq (diff (mid a b) (mid c d)) =
      (sq (diff a c)+sq (diff b d))/2 := by
  simp [sq,dip,mid,diff] <;> ring

theorem opposite_difference (a b : Pt) :
    diff (dip a b) (dip b a) = diff a b := by
  ext <;> simp [dip,diff] <;> ring

theorem scale_sq (r : ℝ) (p : Pt) : sq (scale r p) = r^2*sq p := by
  simp [scale,sq] <;> ring

theorem scale_diff (r : ℝ) (p q : Pt) :
    diff (scale r p) (scale r q) = scale r (diff p q) := by
  ext <;> simp [diff,scale] <;> ring

theorem scale_neg (r : ℝ) (p : Pt) :
    scale r (neg p) = neg (scale r p) := by
  ext <;> simp [scale,neg] <;> ring

def Q {n : ℕ} (p : Fin n → Bool → Pt) (i : Fin n) (b : Bool) : Pt :=
    scale (5013/5000) (dip (p i b) (p i (!b)))

/-- A full real-coordinate bridge for approximate antipodality. -/
theorem paired_projection {n : ℕ} (p : Fin n → Bool → Pt)
    (hp : ∀ i b, sq (p i b) ≤ 25)
    (hs : ∀ i j b c, i ≠ j ∨ b ≠ c → 4 ≤ sq (diff (p i b) (p j c)))
    (hm : ∀ i j, sq (diff (mid (p i false) (p i true)) (mid (p j false) (p j true)))
        ≤ (1439/10000 : ℝ)^2) :
    (∀ i b, sq (Q p i b) ≤ (5013/1000 : ℝ)^2) ∧
    (∀ i j b c, i ≠ j ∨ b ≠ c → 4 ≤ sq (diff (Q p i b) (Q p j c))) ∧
    (∀ i b, Q p i (!b) = neg (Q p i b)) := by
  refine ⟨?_,?_,?_⟩
  · intro i b
    have hn := norm_pair (p i b) (p i (!b))
    have h0 := sq_nonnegative (mid (p i b) (p i (!b)))
    have hb : sq (dip (p i b) (p i (!b))) ≤ 25 := by
      linarith [hp i b, hp i (!b)]
    rw [Q,scale_sq]
    nlinarith
  · intro i j b c h
    have hlow : (4-(1439/10000 : ℝ)^2) ≤
        sq (diff (dip (p i b) (p i (!b))) (dip (p j c) (p j (!c)))) := by
      by_cases hij : i=j
      · subst j
        rcases h with hi | hbc
        · exact (hi rfl).elim
        cases b <;> cases c
        · exact (hbc rfl).elim
        · change (4-(1439/10000 : ℝ)^2) ≤ sq (diff (dip (p i false) (p i true)) (dip (p i true) (p i false)))
          rw [opposite_difference]
          linarith [hs i i false true (Or.inr (by decide))]
        · change (4-(1439/10000 : ℝ)^2) ≤ sq (diff (dip (p i true) (p i false)) (dip (p i false) (p i true)))
          rw [opposite_difference]
          linarith [hs i i true false (Or.inr (by decide))]
        · exact (hbc rfl).elim
      · have hm' : sq (diff (mid (p i b) (p i (!b))) (mid (p j c) (p j (!c))))
            ≤ (1439/10000 : ℝ)^2 := by
          cases b <;> cases c
          · exact hm i j
          · simpa only [Bool.not_true, Bool.not_false, midpoint_symmetric (p j true) (p j false)] using hm i j
          · simpa only [Bool.not_true, Bool.not_false, midpoint_symmetric (p i true) (p i false)] using hm i j
          · simpa only [Bool.not_true, Bool.not_false, midpoint_symmetric (p i true) (p i false),
              midpoint_symmetric (p j true) (p j false)] using hm i j
        have he := diploma (p i b) (p i (!b)) (p j c) (p j (!c))
        linarith [hs i j b c (Or.inl hij), hs i j (!b) (!c) (Or.inl hij)]
    simp only [Q,scale_diff,scale_sq]
    nlinarith
  · intro i b
    cases b <;> simp only [Q, Bool.not_false, Bool.not_true]
    · rw [diplacement_neg (p i false) (p i true), scale_neg]
    · rw [diplacement_neg (p i true) (p i false), scale_neg]

#print axioms A023393Geometry.paired_projection
end A023393Geometry
