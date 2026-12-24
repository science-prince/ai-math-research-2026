
import Lean

namespace SquareAdditiveSupport

def eight (x d e : Int) : List Int :=
  [x,x+e,x+2*e,x+d,x+d+e,x+d+2*e,x+2*d,x+2*d+e]

def nine (x d e : Int) : List Int := (x+2*d+2*e) :: eight x d e

theorem nineDistinctOfEight (x d e : Int) (h : (eight x d e).Nodup) :
    (nine x d e).Nodup := by
  change ((x+2*d+2*e) :: eight x d e).Nodup
  apply List.nodup_cons.mpr
  refine ⟨?_, h⟩
  simp only [eight, List.mem_cons, List.not_mem_nil, or_false, not_or]
  simp only [eight, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true] at h
  omega


theorem mirrorExtendsDistinct {I : Type} (r : I → I) (f : I → Int)
    (o m : I) (c : Int) (inv : ∀ x, r (r x) = x) (fix : r o = o)
    (unique : ∀ x, r x = x → x = o)
    (balance : ∀ x, f x + f (r x) = 2*c)
    (h : ∀ x y, x ≠ m → y ≠ m → f x = f y → x = y) :
    ∀ x y, f x = f y → x = y := by
  classical
  have finj : ∀ y, f m = f y → m = y := by
    intro y hh
    by_cases hm : y = m
    · exact hm.symm
    by_cases hfix : r m = m
    · have hmo := unique m hfix
      have hry : r y ≠ m := by
        intro q
        apply hm
        have e := congrArg r q
        simpa only [inv, hfix] using e
      have hy : f y = f (r y) := by
        have t1 := balance m
        rw [hfix] at t1
        have t2 := balance y
        omega
      apply False.elim
      exact hm ((unique y (h y (r y) hm hry hy).symm).trans hmo.symm)
    · by_cases hy : r y = m
      · have ho : o ≠ m := by
          intro q
          apply hfix
          simpa only [q] using fix
        have hop : f o = f y := by
          have t1 := balance o
          rw [fix] at t1
          have t2 := balance y
          rw [hy] at t2
          omega
        have eq := h o y ho hm hop
        apply False.elim
        apply ho
        simpa only [← eq, fix] using hy
      · have eq := h (r m) (r y) hfix hy (by
          have s1 := balance m
          have s2 := balance y
          omega)
        have e := congrArg r eq
        simpa only [inv] using e
  intro x y hh
  by_cases hx : x = m
  · subst x
    exact finj y hh
  by_cases hy : y = m
  · subst y
    exact (finj x hh.symm).symm
  exact h x y hx hy hh

theorem positiveProgression (u d : Int)
    (h₀ : 0 ≤ u) (h₁ : 0 ≤ u+d) (h₂ : 0 ≤ u+2*d)
    (hleft : u=0 → u+2*d ≠ 2*(u+d))
    (hright : u+2*d=0 → u ≠ 2*(u+d)) :
    0 < u ∧ 0 < u+d ∧ 0 < u+2*d := by
  by_cases hl : u = 0
  · exact False.elim ((hleft hl) (by omega))
  by_cases hr : u+2*d = 0
  · exact False.elim ((hright hr) (by omega))
  omega

theorem fourAPRelaxation (s : List Int) (x d : Int)
    (h : ∀ a b : Int, a ∈ s → a+b ∈ s → a+2*b ∈ s →
      a+3*b ∈ s → b=0)
    (ha : x ∈ s) (hb : x+d ∈ s) (hc : x+2*d ∈ s) (he : x+3*d ∈ s) :
    x = x+d := by
  have hd := h x d ha hb hc he
  omega

def sumset (A B : List Int) : List Int :=
  (A.flatMap fun a => B.map fun b => a+b).eraseDups

def noFourAP (S : List Int) : Bool :=
  S.all fun a => S.all fun b =>
    a == b || !(S.contains (2*b-a) && S.contains (3*b-2*a))

def translateOverlap (A B : List Int) : Nat :=
  ((A.flatMap fun a => B.map fun b => a-b).eraseDups.map fun z =>
    (A.filter fun a => B.contains (a-z)).length).foldl max 0

def shapeIA : List Int := [0,100,10000,1000000,1010000]
def shapeIB : List Int := [0,100,10000,1000000,1000100]
def shapeIIA : List Int := [0,100,10000,1000000,1010000]
def shapeIIB : List Int := [0,100,10000,1000000,-9900]
def shapeRA : List Int := [0,1,100,101,10000]
def shapeRB : List Int := [0,1,100,101,10001]
def shape17A : List Int := [0,100,101,10100,10101]
def shape17B : List Int := [0,100,101,201,10201]

def shape19A : List Int := [0,1,13,17,22]
def shape19B : List Int := [0,1,5,14,21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem allShapeExamples :
    (sumset shapeIA shapeIB).length = 16 ∧ noFourAP (sumset shapeIA shapeIB) = true ∧
    translateOverlap shapeIA shapeIB = 4 ∧
    (sumset shapeIIA shapeIIB).length = 16 ∧ noFourAP (sumset shapeIIA shapeIIB) = true ∧
    translateOverlap shapeIIA shapeIIB = 4 ∧
    (sumset shapeRA shapeRB).length = 16 ∧ noFourAP (sumset shapeRA shapeRB) = true ∧
    translateOverlap shapeRA shapeRB = 4 ∧
    (sumset shape17A shape17B).length = 17 ∧ noFourAP (sumset shape17A shape17B) = true ∧
    translateOverlap shape17A shape17B = 3 ∧
    (sumset shape19A shape19B).length = 19 ∧ noFourAP (sumset shape19A shape19B) = true ∧
    translateOverlap shape19A shape19B = 2 := by decide

#print axioms nineDistinctOfEight
#print axioms mirrorExtendsDistinct
#print axioms positiveProgression
#print axioms fourAPRelaxation
#print axioms allShapeExamples

end SquareAdditiveSupport
