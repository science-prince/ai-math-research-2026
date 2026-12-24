import Init

namespace DilogBloch

/-- Coefficient vector for a+b sqrt(3)+c i+d i sqrt(3). -/
structure Q4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def z (a : Int) : Q4 := ⟨a,0,0,0⟩
def ii : Q4 := ⟨0,0,1,0⟩
def qadd (p q : Q4) : Q4 := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def qneg (p : Q4) : Q4 := ⟨-p.a,-p.b,-p.c,-p.d⟩
def qmul (p q : Q4) : Q4 :=
  ⟨p.a*q.a+3*p.b*q.b-p.c*q.c-3*p.d*q.d,
   p.a*q.b+p.b*q.a-p.c*q.d-p.d*q.c,
   p.a*q.c+p.c*q.a+3*(p.b*q.d+p.d*q.b),
   p.a*q.d+p.d*q.a+p.b*q.c+p.c*q.b⟩
def conj (p : Q4) : Q4 := ⟨p.a,p.b,-p.c,-p.d⟩
def pow (p : Q4) : Nat → Q4
  | 0 => z 1
  | k+1 => qmul p (pow p k)

def padd : List Q4 → List Q4 → List Q4
  | [], q => q
  | p, [] => p
  | p::ps, q::qs => qadd p q :: padd ps qs
def pscale (p : Q4) (q : List Q4) : List Q4 := q.map (qmul p)
def pmul : List Q4 → List Q4 → List Q4
  | [], _ => []
  | p::ps, q => padd (pscale p q) (z 0 :: pmul ps q)

def den : List Q4 := [z (-1),z 0,z 1]
def xx : List Q4 := [z 6,z (-2)]
def yy : List Q4 := [z (-1),z 6,z (-1)]
def up : List Q4 := [⟨3,0,-2,0⟩,⟨-4,0,-2,0⟩,z 1]
def um : List Q4 := up.map conj
def zp : List Q4 := [⟨-1,0,6,0⟩,⟨0,0,-2,0⟩,z 1]
def zm : List Q4 := zp.map conj

def eval (p : List Q4) (r : Q4) : Q4 :=
  p.foldr (fun c a => qadd c (qmul r a)) (z 0)

def au : List Q4 := [⟨2,1,1,1⟩,⟨2,-1,1,-1⟩]
def bu : List Q4 := au.map conj
def az : List Q4 := [⟨0,1,1,-1⟩,⟨0,-1,1,1⟩]
def bz : List Q4 := az.map conj

def rootPair (p q : Q4) : List Q4 :=
  [qmul p q,qneg (qadd p q),z 1]

theorem conic_poly :
    pmul yy yy = padd (pmul xx xx)
      (padd (pscale (z 6) (pmul xx den)) (pmul den den)) := by decide

theorem rational_z :
    zp = padd den (pscale ii xx) ∧
    zm = padd den (pscale (qneg ii) xx) := by decide

theorem rational_u :
    pmul (padd (pscale (z 2) (pmul xx den))
      (pscale ii (pmul (padd xx den) yy))) um =
    pscale (qneg ii) (pmul up (padd (pmul xx xx)
      (padd (pscale (z 4) (pmul xx den)) (pmul den den)))) := by decide

theorem split_divisors :
    rootPair ⟨2,1,1,1⟩ ⟨2,-1,1,-1⟩ = up ∧
    rootPair ⟨2,1,-1,-1⟩ ⟨2,-1,-1,1⟩ = um ∧
    rootPair ⟨0,1,1,-1⟩ ⟨0,-1,1,1⟩ = zp ∧
    rootPair ⟨0,1,-1,1⟩ ⟨0,-1,-1,-1⟩ = zm := by decide

theorem away_from_collisions :
    (au ++ bu ++ az ++ bz).Nodup ∧
    (au ++ bu ++ az ++ bz).all (fun a => eval den a != z 0) = true := by decide

theorem opposite_z_roots_of_unity :
    (au ++ bu).all (fun a => eval zp a != z 0 && eval zm a != z 0 &&
      pow (eval zp a) 12 == pow (eval zm a) 12) = true := by decide

theorem opposite_u_roots_of_unity :
    (az ++ bz).all (fun b => eval up b != z 0 && eval um b != z 0 &&
      pow (qmul (qneg ii) (eval up b)) 6 == pow (eval um b) 6) = true := by decide

theorem anchored_values :
    qmul (qneg ii) (eval up (z 3)) = qmul ii (eval um (z 3)) ∧
      eval um (z 3) ≠ z 0 ∧ eval zp (z 3) = eval zm (z 3) ∧
      eval zm (z 3) ≠ z 0 := by decide

/-- Exact special values, doubled to stay in the integral coefficient ring. -/
theorem opposed_values :
    qmul (z 2) (eval zp ⟨2,1,1,1⟩) =
      qmul ⟨0,1,-1,0⟩ (eval zm ⟨2,1,1,1⟩) ∧
    qmul (z 2) (eval zp ⟨2,-1,1,-1⟩) =
      qmul ⟨0,-1,-1,0⟩ (eval zm ⟨2,-1,1,-1⟩) ∧
    qmul (z 2) (qmul (qneg ii) (eval up ⟨0,1,1,-1⟩)) =
      qmul ⟨1,0,0,1⟩ (eval um ⟨0,1,1,-1⟩) ∧
    qmul (z 2) (qmul (qneg ii) (eval up ⟨0,-1,1,1⟩)) =
      qmul ⟨1,0,0,-1⟩ (eval um ⟨0,-1,1,1⟩) := by decide

/-- Exponent-coordinate pair for the bilinear exterior-product identity. -/
def wedge (a b c d : Int) : Int := a*d-b*c

theorem cross_ratio_wedge (a b c d e f : Int) :
    wedge (a-e) (b-f) (c-e) (d-f) =
      wedge a b c d - wedge a b e f + wedge c d e f := by
  simp only [wedge, Int.mul_sub, Int.mul_comm]
  omega

/-- The central term of the log-primitive monodromy commutator. -/
structure Move where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

def comp (p q : Move) : Move := ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b⟩
def inv (p : Move) : Move := ⟨-p.a,-p.b,p.a*p.b-p.c⟩

theorem commutator (a b c d : Int) :
    comp (comp (comp ⟨a,0,c⟩ ⟨0,b,d⟩) (inv ⟨a,0,c⟩)) (inv ⟨0,b,d⟩)
      = ⟨0,0,a*b⟩ := by
  simp [comp, inv]
  omega

theorem sign_test_homogeneous (s a : Int) :
    (s-a)*(s+a) - (1+2*s)*(1+2*s) =
      -(a*a + 1 + 4*s + 3*(s*s)) := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one,
    Int.mul_assoc, Int.mul_comm a s, Int.mul_left_comm s 2 s]
  omega

#print axioms conic_poly
#print axioms rational_z
#print axioms rational_u
#print axioms split_divisors
#print axioms away_from_collisions
#print axioms opposite_z_roots_of_unity
#print axioms opposite_u_roots_of_unity
#print axioms anchored_values
#print axioms opposed_values
#print axioms cross_ratio_wedge
#print axioms commutator
#print axioms sign_test_homogeneous

end DilogBloch
