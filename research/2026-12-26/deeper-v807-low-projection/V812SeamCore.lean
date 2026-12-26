import V810ProgramBook
namespace A023393LowProjection
open Set
noncomputable section

def withBroadB (r : Row) (p : Program) : Bool :=
  (p.refineA.all fun a => valid r (trialA a.1) p.word a.2) &&
    valid r (learned (p.refineA.map Prod.fst) media) p.word p.endPlan

theorem broad_b_sound {r : Row} {p : Program} {m θ : Nat→ℝ} (K : r.bCut≤2000)
    (M : Projection m θ) (U : Ready r) (B : region r m) (W : p.word.Pairwise (fun a b=>θ a≤θ b))
    (H : withBroadB r p=true) : False := by
  have A := Bool.and_eq_true_iff.mp H
  apply plan_sound M U B ?_ W A.2
  refine ⟨?_,?_,by simp [learned],by simp [learned]⟩
  · intro i I
    obtain ⟨z,hz,Q⟩ := List.mem_map.mp I
    exact Q ▸ learns_near_a M U B W (List.all_eq_true.mp A.1 z hz)
  · intro i I
    have J : Middle i := by
      change i∈media at I
      simp [media] at I
      rcases I with rfl | rfl | rfl | rfl <;> decide
    have L : (r.bCut:ℝ)≤2000 := by exact_mod_cast K
    exact L.trans (M.medial i J.1 J.2).1

def seamEarly : List Nat := [6,1,2,3,0,4,5]
def seamLate : List Nat := [6,2,3,0,4,5,1]
def admittedSeam (w : List Nat) : Bool := decide (w=seamEarly ∨ w=seamLate)

end
end A023393LowProjection
#print axioms A023393LowProjection.broad_b_sound
