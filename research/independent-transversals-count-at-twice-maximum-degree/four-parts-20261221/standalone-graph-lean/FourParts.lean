import Std

namespace FourParts

structure Pattern where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

def edge (g : Pattern) (i j : Nat) : Bool :=
  match min i j, max i j with
  | 0,1 => g.a
  | 0,2 => g.b
  | 0,3 => g.c
  | 1,2 => g.d
  | 1,3 => g.e
  | 2,3 => g.f
  | _,_ => false

def flag (b : Bool) : Int := if b then 1 else 0

def total (g : Pattern) : Nat :=
  ([g.a,g.b,g.c,g.d,g.e,g.f].filter id).length

def opposite (g : Pattern) : Int :=
  flag (g.a && g.f) + flag (g.b && g.e) + flag (g.c && g.d)

def wed (g : Pattern) : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun i =>
    (List.range 4).flatMap fun j =>
      ((List.range 4).filter fun k =>
        decide (j<k) && edge g i j && edge g i k).map fun k =>
          (j,k,6-i-j-k)

def extra (g : Pattern) : Int :=
  ((wed g).map fun (j,k,d) => flag (edge g j d)+flag (edge g k d)).sum

theorem check64 (a b c d e f : Bool) :
    let g : Pattern := ⟨a,b,c,d,e,f⟩
    0 ≤ 4 * ((total g - 1 : Nat) : Int) - 4 * opposite g
      - 2 * ((wed g).length : Int) + extra g := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem pairCap (x y : Rat) (hx : x ≤ 1/2) (hy : y ≤ 1/2) :
    x+y ≤ 1/2+2*x*y := by
  have h := Rat.mul_nonneg (show 0 ≤ 1/2-x by grind) (show 0 ≤ 1/2-y by grind)
  grind

theorem deficitSquare (x T : Rat) (hx : T-1 ≤ x) (hx' : x ≤ 1-T) :
    x*x ≤ (1-T)*(1-T) := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-T-x by grind) (show 0 ≤ 1-T+x by grind)
  grind

theorem margin (t Z : Rat) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : 1-t + t*t/4 - t/8 - 3*(1-t)*(1-t)/4 ≤ Z) :
    (1:Rat)/8 ≤ Z := by
  have H := Rat.mul_nonneg (show 0 ≤ 1-t by grind)
    (show 0 ≤ 5/8 - (1-t)/2 by grind)
  grind

theorem assemble (a b c d e f W E Z : Rat)
    (ht : 0 ≤ a+b+c+d+e+f)
    (hp : a+b+c ≤ 1/2) (hq : a+d+e ≤ 1/2)
    (hr : b+d+f ≤ 1/2) (hs : c+e+f ≤ 1/2)
    (hmom : (a+b+c)*(a+b+c)+(a+d+e)*(a+d+e)
         +(b+d+f)*(b+d+f)+(c+e+f)*(c+e+f)
       ≤ 2*W+(a+b+c+d+e+f)/2+2*(a*a+b*b+c*c+d*d+e*e+f*f)-E)
    (hno : 1-(a+b+c+d+e+f)+(a*f+b*e+c*d)+W/2-E/4 ≤ Z) :
    (1:Rat)/8 ≤ Z := by
  apply margin (a+b+c+d+e+f) Z ht (by grind)
  have H1 := deficitSquare (a-f) (a+b+c+d+e+f) (by grind) (by grind)
  have H2 := deficitSquare (b-e) (a+b+c+d+e+f) (by grind) (by grind)
  have H3 := deficitSquare (c-d) (a+b+c+d+e+f) (by grind) (by grind)
  grind

end FourParts
#print axioms FourParts.check64
#print axioms FourParts.pairCap
#print axioms FourParts.deficitSquare
#print axioms FourParts.margin
#print axioms FourParts.assemble
