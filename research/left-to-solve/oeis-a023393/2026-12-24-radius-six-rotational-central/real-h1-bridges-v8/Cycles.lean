import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace A023393Cycles

variable {ι : Type}

/-- Integer lower bounds on all directed angle-coordinate differences. -/
def Admits (W : ι → ι → ℤ) (t : ι → ℝ) : Prop :=
  ∀ i j, (W i j : ℝ) ≤ t j - t i

def Via (W : ι → ι → ℤ) (k : ι) (i j : ι) : ℤ :=
  max (W i j) (W i k + W k j)

theorem via_sound {W : ι → ι → ℤ} {t : ι → ℝ} (h : Admits W t) (k : ι) :
    Admits (Via W k) t := by
  intro i j
  have hi := h i k
  have hj := h k j
  have hsum : ((W i k + W k j : ℤ) : ℝ) ≤ t j-t i := by
    rw [Int.cast_add]
    linarith only [hi,hj]
  unfold Via
  rcases le_total (W i k + W k j) (W i j) with hl | hl
  · rw [max_eq_left hl]
    exact h i j
  · rw [max_eq_right hl]
    exact hsum

/-- Apply guarded Floyd long-path updates. The output need not be assumed closed. -/
def turn (W : ι → ι → ℤ) : List ι → (ι → ι → ℤ)
  | [] => W
  | k :: ks => turn (Via W k) ks

theorem turn_sound {W : ι → ι → ℤ} (ks : List ι) {t : ι → ℝ} (h : Admits W t) :
    Admits (turn W ks) t := by
  induction ks generalizing W with
  | nil => exact h
  | cons k ks ih => exact ih (via_sound h k)

theorem reject_if_diagonal_pos (W : ι → ι → ℤ) (ks : List ι) (i : ι)
    (hc : 0 < turn W ks i i) : ¬ ∃ t, Admits W t := by
  rintro ⟨t,h⟩
  have h0 := turn_sound ks h i i
  rw [sub_self] at h0
  have hp : (0:ℝ) < (turn W ks i i : ℝ) := by exact_mod_cast hc
  exact not_le_of_gt hp h0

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

/-- A single explicit positive closed walk suffices as a certificate. -/
theorem reject_if_walk_pos (W : ι → ι → ℤ) (a : ι) (ws : List ι)
    (hc : endpoint a ws = a) (hp : 0 < walkCost W a ws) :
    ¬ ∃ t, Admits W t := by
  rintro ⟨t,h⟩
  have h0 := walk_sound a ws h
  rw [hc,sub_self] at h0
  have hg : (0:ℝ) < (walkCost W a ws : ℝ) := by exact_mod_cast hp
  exact not_le_of_gt hg h0

/-- Certify a maximum-closure step in which a new vertex is connected to all old vertices. -/
theorem insertion_rejects {t : ι → ℝ} (x : ℝ) {W : ι → ι → ℤ}
    {left right : ι → ℤ} (hi : Admits W t)
    (hl : ∀ i, (left i : ℝ) ≤ x-t i) (hr : ∀ i, (right i : ℝ) ≤ t i-x)
    {i j : ι} (hbad : 0 < right i + W i j + left j) : False := by
  have h1 := hr i
  have h2 := hi i j
  have h3 := hl j
  have h4 : (0:ℝ) < ((right i + W i j + left j : ℤ) : ℝ) := by exact_mod_cast hbad
  push_cast at h4
  linarith only [h1,h2,h3,h4]

#print axioms A023393Cycles.turn_sound
#print axioms A023393Cycles.reject_if_diagonal_pos
#print axioms A023393Cycles.reject_if_walk_pos
#print axioms A023393Cycles.insertion_rejects

end A023393Cycles
