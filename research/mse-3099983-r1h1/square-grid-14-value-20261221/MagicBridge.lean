import Lean

namespace SquareGrid
def Sq (x : Int) : Prop := ∃ y : Int, y * y = x

-- The classical result is a premise of this bridge, not an extra Lean axiom.
def NoFourAP : Prop :=
  ∀ a d : Int, 0 < d → Sq a → Sq (a + d) → Sq (a + 2*d) → Sq (a + 3*d) → False

def rectangle (a d e : Int) : List Int := [a, a+d, a+e, a+d+e]

def magic (c d e : Int) : List Int :=
  [c+d, c-d-e, c+e,
   c-d+e, c, c+d-e,
   c-e, c+d+e, c-d]

theorem magic_bridge (a d e : Int) (hd : 0 < d) (hde : d < e)
    (hn : NoFourAP)
    (h : ∀ x ∈ rectangle a d e, ∀ y ∈ rectangle a d e, Sq (x+y)) :
    let c := 2*a+d+e
    (magic c d e).Nodup ∧
    (∀ z ∈ magic c d e, Sq z) ∧
    ((c+d)+(c-d-e)+(c+e) = 3*c) ∧
    ((c-d+e)+c+(c+d-e) = 3*c) ∧
    ((c-e)+(c+d+e)+(c-d) = 3*c) ∧
    ((c+d)+(c-d+e)+(c-e) = 3*c) ∧
    ((c-d-e)+c+(c+d+e) = 3*c) ∧
    ((c+e)+(c+d-e)+(c-d) = 3*c) ∧
    ((c+d)+c+(c-d) = 3*c) ∧
    ((c+e)+c+(c-e) = 3*c) := by
  dsimp
  have h0 : a ∈ rectangle a d e := by simp [rectangle]
  have h1 : a+d ∈ rectangle a d e := by simp [rectangle]
  have h2 : a+e ∈ rectangle a d e := by simp [rectangle]
  have h3 : a+d+e ∈ rectangle a d e := by simp [rectangle]
  have hstep : e ≠ 2*d := by
    intro he
    have w0 := h _ h0 _ h0
    have w1 := h _ h0 _ h1
    have w2 := h _ h0 _ h2
    have w3 := h _ h0 _ h3
    apply hn (2*a) d hd
    · rwa [show 2*a = a+a by omega]
    · rwa [show 2*a+d = a+(a+d) by omega]
    · rwa [show 2*a+2*d = a+(a+e) by omega]
    · rwa [show 2*a+3*d = a+(a+d+e) by omega]
  refine ⟨?_, ?_, ?_⟩
  · simp only [magic, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, and_true, List.nodup_nil, not_or, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro z hz
    simp only [magic,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show 2*a+d+e+d = (a+d)+(a+d+e) by omega) ▸ h _ h1 _ h3
    · exact (show 2*a+d+e-d-e = a+a by omega) ▸ h _ h0 _ h0
    · exact (show 2*a+d+e+e = (a+e)+(a+d+e) by omega) ▸ h _ h2 _ h3
    · exact (show 2*a+d+e-d+e = (a+e)+(a+e) by omega) ▸ h _ h2 _ h2
    · exact (show 2*a+d+e = (a+d)+(a+e) by omega) ▸ h _ h1 _ h2
    · exact (show 2*a+d+e+d-e = (a+d)+(a+d) by omega) ▸ h _ h1 _ h1
    · exact (show 2*a+d+e-e = a+(a+d) by omega) ▸ h _ h0 _ h1
    · exact (show 2*a+d+e+d+e = (a+d+e)+(a+d+e) by omega) ▸ h _ h3 _ h3
    · exact (show 2*a+d+e-d = a+(a+e) by omega) ▸ h _ h0 _ h2
  · omega

theorem magic_positive (a d e : Int) (ha : 0 < a) (hd : 0 < d) (hde : d < e) :
    ∀ z ∈ magic (2*a+d+e) d e, 0 < z := by
  intro z hz
  simp only [magic,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end SquareGrid
#print axioms SquareGrid.magic_bridge
#print axioms SquareGrid.magic_positive
