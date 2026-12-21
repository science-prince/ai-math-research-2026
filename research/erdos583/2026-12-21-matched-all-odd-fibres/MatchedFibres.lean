import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

namespace MatchedFibres

/-- No collision between the outputs of two defined tracks in a matching. -/
def PartialInj {A B : Type} (f : A → Option B) : Prop :=
  ∀ a a' b, f a = some b → f a' = some b → a = a'

theorem partialInj_bind {A B C : Type} {f : A → Option B} {g : B → Option C}
    (hf : PartialInj f) (hg : PartialInj g) :
    PartialInj (fun a => (f a).bind g) := by
  intro a a' c h ha
  cases h1 : f a with
  | none => simp [h1] at h
  | some b =>
    cases h2 : f a' with
    | none => simp [h2] at ha
    | some b' =>
      simp [h1] at h
      simp [h2] at ha
      have ee : b = b' := hg b b' c h ha
      subst b'
      exact hf a a' b h1 h2

theorem no_late_start {A B C : Type} {f : A → Option B} {g : B → Option C}
    (hn : ∀ b c, g b = some c → ∃ a, f a = some b)
    {b : B} {c : C} (h : g b = some c) :
    ∃ a, (f a).bind g = some c := by
  obtain ⟨a, ha⟩ := hn b c h
  exact ⟨a, by simp [ha, h]⟩

def follow {A : Type} : List (A → Option A) → A → Option A
  | [], x => some x
  | f :: fs, x => (f x).bind (follow fs)

theorem follow_partialInj {A : Type} (fs : List (A → Option A))
    (h : ∀ f ∈ fs, PartialInj f) : PartialInj (follow fs) := by
  induction fs with
  | nil =>
    intro a a' b ha ha'
    simp [follow] at ha ha'
    exact ha.trans ha'.symm
  | cons f fs ih =>
    exact partialInj_bind (h f (by simp)) (ih (fun g hg => h g (by simp [hg])))

theorem endpoint_budget (n p : ℕ) (h₀ : n ≤ 2*p) (h₁ : p ≤ n/2) :
    2*p = n := by omega

theorem dense_matching_fixture {a : ℕ} (ha : 0 < a) :
    12*a < 30*a ∧ 3 ≤ 10*a-5 := by omega

end MatchedFibres

#print axioms MatchedFibres.partialInj_bind
#print axioms MatchedFibres.no_late_start
#print axioms MatchedFibres.follow_partialInj
#print axioms MatchedFibres.endpoint_budget
#print axioms MatchedFibres.dense_matching_fixture
