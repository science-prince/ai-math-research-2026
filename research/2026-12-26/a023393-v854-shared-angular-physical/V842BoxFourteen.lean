import V842CompactOrderTape

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5

structure Box where
  lo : Fin 14 → Nat
  hi : Fin 14 → Nat

def mkBox (lo hi : List Nat) : Box :=
  ⟨fun i=>lo.getD i.val 0, fun i=>hi.getD i.val 0⟩

def Within (B : Box) (r : Fin 14 → ℝ) : Prop :=
  ∀ i, rad (B.lo i) ≤ r i ∧ r i ≤ rad (B.hi i)

def left (B : Box) (k : Fin 14) (c : Nat) : Box :=
  ⟨B.lo,fun i=>if i=k then c else B.hi i⟩
def right (B : Box) (k : Fin 14) (c : Nat) : Box :=
  ⟨fun i=>if i=k then c else B.lo i,B.hi⟩

theorem split_cover {B : Box} {r : Fin 14 → ℝ} (P : Within B r) (i : Fin 14) (k : Nat) :
    Within (left B i k) r ∨ Within (right B i k) r := by
  by_cases H : r i ≤ rad k
  · left
    intro j
    by_cases E : j=i
    · subst j
      exact ⟨(P i).1,by simpa [left] using H⟩
    · simpa [left,E] using P j
  · right
    intro j
    by_cases E : j=i
    · subst j
      exact ⟨by simpa [right] using (le_of_not_ge H),(P i).2⟩
    · simpa [right,E] using P j

theorem transfer_box {B C : Box} {r : Fin 14 → ℝ}
    (E : ∀ i, B.lo i = C.lo i ∧ B.hi i = C.hi i) (P : Within B r) : Within C r := by
  intro i
  exact ⟨by simpa only [(E i).1] using (P i).1,by simpa only [(E i).2] using (P i).2⟩

end A023393LowCert14

