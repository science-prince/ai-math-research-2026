import Std

namespace Green21FiniteAudit

/-- q,r give the unique third vertex (q*x+r*y)%p for our concrete equations. -/
def hit (p q r : Nat) (distinct : Bool) (xs : List Nat) : Bool :=
  xs.any fun x => xs.any fun y =>
    let z := (q*x+r*y)%p
    ((!distinct) || (x != y && x != z && y != z)) && xs.contains z

theorem hit_mono {p q r : Nat} {distinct : Bool} {xs ys : List Nat}
    (hxy : xs ⊆ ys) (h : hit p q r distinct xs = true) : hit p q r distinct ys = true := by
  simp only [hit, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at *
  obtain ⟨x,hx,y,hy,hside,hz⟩ := h
  exact ⟨x,hxy hx,y,hxy hy,hside,hxy hz⟩

/-- Checks each k-element sublist extension unless the existing list already contains an edge. -/
def noExtension (p q r : Nat) (distinct : Bool) : List Nat → Nat → List Nat → Bool
  | [], k, acc => hit p q r distinct acc || (0 < k)
  | v::vs, k, acc =>
    if hit p q r distinct acc then true else
    match k with
    | 0 => false
    | k+1 => noExtension p q r distinct vs k (v::acc) &&
             noExtension p q r distinct vs (k+1) acc

theorem noExtension_sound {p q r : Nat} {distinct : Bool}
    {rest chosen acc : List Nat} {k : Nat}
    (hsub : chosen.Sublist rest) (hsize : chosen.length = k)
    (hcheck : noExtension p q r distinct rest k acc = true) :
    hit p q r distinct (chosen ++ acc) = true := by
  induction rest generalizing chosen acc k with
  | nil =>
    cases hsub
    simp only [List.length_nil] at hsize
    subst k
    simpa [noExtension] using hcheck
  | cons v vs ih =>
    by_cases hb : hit p q r distinct acc = true
    · exact hit_mono (List.sublist_append_right chosen acc).subset hb
    cases k with
    | zero => simp [noExtension, hb] at hcheck
    | succ k =>
      have hf : noExtension p q r distinct vs k (v::acc) = true ∧
          noExtension p q r distinct vs (k+1) acc = true := by
        simpa [noExtension, hb] using hcheck
      cases hsub with
      | cons _ hs => exact ih hs hsize hf.2
      | cons_cons _ hs =>
        have hh := ih (k := k) hs (by simpa using hsize) hf.1
        exact hit_mono (by
          intro n hn
          simp only [List.mem_cons, List.mem_append] at hn ⊢
          rcases hn with ha | ha | ha
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl ha)
          · exact Or.inr ha) hh

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem cert23Distinct :
    noExtension 23 13 3 true (List.range' 2 21) 5 [1] = true := by decide

theorem cert23All :
    noExtension 23 13 3 false (List.range' 2 21) 4 [1] = true := by decide


#print axioms noExtension_sound
#print axioms cert23Distinct
#print axioms cert23All
end Green21FiniteAudit
