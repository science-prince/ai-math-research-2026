import Init.Data.Int.DivMod.Lemmas

namespace CubicDyadicResidues

abbrev Triplet := Int × Int × Int

def mul (q : Int) : Triplet → Triplet → Triplet
  | (a,b,c), (d,e,f) =>
    let u := b*f+c*e
    let v := c*f
    ((a*d-q*u)%4, (a*e+b*d+u-q*v)%4, (a*f+b*e+c*d+v)%4)

def pow (q : Int) (v : Triplet) : Nat → Triplet
  | 0 => (1,0,0)
  | n+1 => mul q (pow q v n) v

theorem one (q : Int) (h : q = 1) :
    pow q (1,-1,0) 7 = (1,2,2) := by
  subst q
  decide

theorem three (q : Int) (h : q = 1) :
    pow q (3,-1,0) 7 = (1,0,0) := by
  subst q
  decide

theorem betaCube : pow 1 (0,1,0) 3 = (3,1,0) := by decide
theorem betaFourth : pow 1 (0,1,0) 4 = (0,3,1) := by decide

#print axioms one
#print axioms three
#print axioms betaCube
#print axioms betaFourth

end CubicDyadicResidues
