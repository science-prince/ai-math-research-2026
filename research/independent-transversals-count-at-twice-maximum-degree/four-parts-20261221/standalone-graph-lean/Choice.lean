import Graph
open FourFinGraph FourFiniteCount

namespace FourChoice

abbrev Choice (m : Nat) := Fin 4 → Fin m
abbrev Quad (m : Nat) := Fin m × Fin m × Fin m × Fin m

def ofQuad (q : Quad m) (i : Fin 4) : Fin m :=
  if i = 0 then q.1 else if i = 1 then q.2.1 else if i = 2 then q.2.2.1 else q.2.2.2

def toQuad (f : Choice m) : Quad m := (f 0, f 1, f 2, f 3)

theorem fin4cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have hu : i.val < 4 := i.isLt
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : i.val = 1
  · exact Or.inr (Or.inl (Fin.ext h1))
  by_cases h2 : i.val = 2
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
  exact Or.inr (Or.inr (Or.inr (Fin.ext (by omega))))

@[simp] theorem to_from (q : Quad m) : toQuad (ofQuad q) = q := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  rcases q with ⟨x,y,z,w⟩
  simp [toQuad, ofQuad, h10, h20, h21, h30, h31, h32]

@[simp] theorem from_to (f : Choice m) : ofQuad (toQuad f) = f := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  funext i
  obtain hi|hi|hi|hi := fin4cases i <;> rw [hi] <;>
    simp [toQuad, ofQuad, h10, h20, h21, h30, h31, h32]

def good (G : Adj m) (f : Choice m) : Prop :=
    ∀ (i j : Fin 4), i ≠ j → G (i,f i) (j,f j) = false

theorem ordered_iff_good (G : Adj m) (hs : ∀ v w, G v w = G w v) (f : Choice m) :
    independent G (f 0) (f 1) (f 2) (f 3) = true ↔ good G f := by
  unfold independent good
  rw [Bool.not_eq_true']
  simp only [Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ i j hij
    have ha' : G (1,f 1) (0,f 0) = false := (hs _ _).trans ha
    have hb' : G (2,f 2) (0,f 0) = false := (hs _ _).trans hb
    have hc' : G (3,f 3) (0,f 0) = false := (hs _ _).trans hc
    have hd' : G (2,f 2) (1,f 1) = false := (hs _ _).trans hd
    have he' : G (3,f 3) (1,f 1) = false := (hs _ _).trans he
    have hf' : G (3,f 3) (2,f 2) = false := (hs _ _).trans hf
    obtain hi|hi|hi|hi := fin4cases i <;>
      obtain hj|hj|hj|hj := fin4cases j <;>
      rw [hi,hj] at hij ⊢ <;> first | contradiction | assumption
  · intro h
    exact ⟨⟨⟨⟨⟨h 0 1 (by decide),h 0 2 (by decide)⟩,h 0 3 (by decide)⟩,
         h 1 2 (by decide)⟩,h 1 3 (by decide)⟩,h 2 3 (by decide)⟩

theorem choices_counted (G : Adj m) (hs : ∀ v w, G v w = G w v)
    (f : Choice m) : good G f ↔
      independent G (toQuad f).1 (toQuad f).2.1 (toQuad f).2.2.1 (toQuad f).2.2.2 = true :=
  (ordered_iff_good G hs f).symm

end FourChoice
#print axioms FourChoice.from_to
#print axioms FourChoice.choices_counted
