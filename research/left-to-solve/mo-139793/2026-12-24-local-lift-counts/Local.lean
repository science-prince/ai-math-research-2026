import Lean

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace GaussianLocal

abbrev G := Int × Int
abbrev Mat := List (List G)

def add (x y : G) : G := (x.1+y.1,x.2+y.2)
def sub (x y : G) : G := (x.1-y.1,x.2-y.2)
def mul (x y : G) : G := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def bar (x : G) : G := (x.1,-x.2)
def norm (x : G) : Int := x.1*x.1+x.2*x.2

def item (a : Mat) (i j : Nat) : G := (a[i]?.getD [])[j]?.getD (0,0)
def dot (a b : Mat) (i j : Nat) : G :=
  (List.range b.length).foldl (fun t k => add t (mul (item a i k) (item b k j))) (0,0)
def mm (a b : Mat) : Mat :=
  (List.range a.length).map fun i => (List.range (b.head?.getD []).length).map (dot a b i)
def conjMat (a : Mat) : Mat := a.map (fun r => r.map bar)
def det2 (a : Mat) : G := sub (mul (item a 0 0) (item a 1 1)) (mul (item a 0 1) (item a 1 0))

def A : Mat := [[(1,0)]]
def B : Mat := [[(0,1)]]
def S : Mat := [[(0,0),(1,0)],[(1,0),(0,0)]]
def O : Mat := [[(0,0),(-1,0)],[(1,0),(0,0)]]
def H : Mat := [[(-1,0),(-1,1)],[(1,-1),(0,-1)]]

theorem positiveNorms :
    mm A (conjMat A) = [[(1,0)]] ∧ mm B (conjMat B) = [[(1,0)]] ∧
    mm S (conjMat S) = [[(1,0),(0,0)],[(0,0),(1,0)]] := by decide

theorem quaternionNorms :
    mm O (conjMat O) = [[(-1,0),(0,0)],[(0,0),(-1,0)]] ∧
    mm H (conjMat H) = [[(-1,0),(0,0)],[(0,0),(-1,0)]] := by decide

theorem blockDets : det2 O = (1,0) ∧ det2 H = (0,-1) ∧ det2 S = (-1,0) := by decide

theorem rightQuaternionDet (u v : G) :
    det2 [[u,sub (0,0) (bar v)],[v,bar u]] = (norm u+norm v,0) := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  simp [det2,item,sub,mul,bar,norm]
  constructor <;> grind

def label (m n : Nat) : List (Nat × Nat × Nat) :=
  (List.range m).flatMap fun r => (List.range n).flatMap fun c => [(r,c,0),(r,c,1)]

def tCoeff (L R : Mat) (r c i j f : Nat) : G :=
  let v : G := if f = 0 then (1,0) else (0,1)
  sub (if c=j then mul (item L r i) (bar v) else (0,0))
      (if r=i then mul v (item R j c) else (0,0))

def encode (v : List Int) : Nat :=
  v.foldr (fun e x => (e % 2).toNat + 2*x) 0

def cols (L R : Mat) : List Nat :=
  (label L.length R.length).map fun (i,j,f) => encode <|
    (label L.length R.length).map fun (r,c,t) =>
      let g := tCoeff L R r c i j f
      if t=0 then g.1 else g.2

def eliminate (x : Nat) (basis : List Nat) : Nat :=
  basis.foldl (fun x v => min x (x ^^^ v)) x

def rank2 (vs : List Nat) : Nat :=
  (vs.foldl (fun basis v =>
    let x := eliminate v basis
    if x=0 then basis else basis++[x]) []).length

theorem nonnegativeRanks :
    (cols A A).length = 2 ∧ (cols B B).length = 2 ∧
    rank2 (cols A A) = 0 ∧ rank2 (cols B B) = 0 ∧
    rank2 (cols A B) = 1 ∧ rank2 (cols B A) = 1 ∧
    rank2 (cols A S) = 2 ∧ rank2 (cols B S) = 2 ∧
    rank2 (cols S A) = 2 ∧ rank2 (cols S B) = 2 ∧
    rank2 (cols S S) = 4 := by decide

theorem quaternionRanks :
    rank2 (cols O O) = 4 ∧ rank2 (cols O H) = 4 ∧
    rank2 (cols H O) = 4 ∧ rank2 (cols H H) = 2 := by decide

theorem quaternionHalfDetWitness :
    (cols H H)[0]?.getD 0 = (cols H H)[1]?.getD 1 ∧
    tCoeff H H 0 1 0 0 0 = (1,-1) := by decide

theorem isAntiDifference {d : Nat} (T : (Fin d → Int) → (Fin d → Int))
    (h₂ : ∀ v, T (T v) = v)
    (hsub : ∀ v w, T (fun i => v i - w i) = fun i => T v i - T w i)
    (v : Fin d → Int) :
    T (fun i => T v i - v i) = fun i => -(T v i - v i) := by
  rw [hsub,h₂]
  funext i
  omega

theorem doubledAntiImage {d : Nat} (T : (Fin d → Int) → (Fin d → Int))
    (v : Fin d → Int) (hv : T v = fun i => -v i) :
    ∃ w : Fin d → Int, ∀ i, T w i - w i = -2 * v i := by
  refine ⟨v,?_⟩
  intro i
  rw [hv]
  change -v i - v i = -2 * v i
  omega

theorem gaussianHalfTrace (k x y u v : Int) (k2 : k*k = 2*k*u) :
    (let M : Mat := [[(1+k*x,k*y),(0,0)],[(0,0),(1+k*v,0)]]
     (det2 M).2 % (2*k) = (k*y) % (2*k)) := by
  simp [det2,item,sub,mul]
  have le : (k*y)*(1+k*v) = (k*y)+(2*k)*(u*y*v) := by
    calc
      (k*y)*(1+k*v) = (k*y)+(k*k)*(y*v) := by grind
      _ = (k*y)+(2*k)*(u*y*v) := by rw [k2]; grind
  rw [le]
  simp

def gl (q n : Nat) : Nat :=
  (List.range n).foldl (fun p j => p * (q^n-q^j)) 1

def glFull (m k : Nat) : Nat := 2^((2*k-1)*m*m) * gl 2 m

def plusLocal (a b c k : Nat) : Nat :=
  let m := a+b+2*c
  2^(k*m*m-c*c) * gl 2 a * gl 2 b * gl 2 c

def minusLocal (e f k : Nat) : Nat :=
  let m := 2*(e+f)
  2^(k*m*m-f*f) * gl 4 e * gl 2 f

def plusLift (a b c k : Nat) : Nat :=
  glFull (a+b+2*c) k * 2^(k-1+(if a+b=0 then 0 else 1)) / (2^(2*k-2) * plusLocal a b c k)

def minusLift (e f k : Nat) : Nat :=
  glFull (2*(e+f)) k * 2^(k-1+(if e=0 then 0 else 1)) / (2^(2*k-2) * minusLocal e f k)

def plusTypes (m : Nat) : List (Nat × Nat × Nat) :=
  (List.range (m/2+1)).flatMap fun c =>
  (List.range (m-2*c+1)).map fun a => (a,m-2*c-a,c)

def plusSum (m k : Nat) : Nat :=
  (plusTypes m).foldl (fun s (a,b,c) => s+plusLift a b c k) 0

def minusSum (m k : Nat) : Nat :=
  if m%2≠0 then 0 else
    (List.range (m/2+1)).foldl (fun s e => s+minusLift e (m/2-e) k) 0

theorem rankTwoFour :
    plusLift 0 2 0 2 = 16 ∧ plusLift 1 1 0 2 = 96 ∧
    plusLift 2 0 0 2 = 16 ∧ plusLift 0 0 1 2 = 96 ∧
    minusLift 0 1 2 = 96 ∧ minusLift 1 0 2 = 32 := by decide

theorem rankFourTotals :
    plusSum 4 2 = 5337382912 ∧ minusSum 4 2 = 2649751552 ∧
    plusSum 4 3 = 5337382912 * 2^15 ∧ minusSum 4 3 = 2649751552 * 2^15 := by decide

theorem smallerRanks :
    plusSum 1 2 = 4 ∧ minusSum 1 2 = 0 ∧
    plusSum 2 2 = 224 ∧ minusSum 2 2 = 128 ∧
    plusSum 3 2 = 373760 ∧ minusSum 3 2 = 0 := by decide

theorem oddExamples :
    (gl 9 2)/(gl 3 2) = 120 ∧ (gl 25 2)/(gl 5 2) = 780 ∧ gl 5 2 = 480 := by decide

def reprOdd : List (Nat × Nat × Nat × Nat) :=
  [(1,0,0,0),(1,1,1,0),(1,2,0,0),(1,1,1,2)]
def squareSum (x : Nat × Nat × Nat × Nat) : Nat :=
  let (a,b,c,d):=x
  a*a+b*b+c*c+d*d

theorem oddNormSeeds :
    reprOdd.map squareSum = [1,3,5,7] ∧
    reprOdd.all (fun v => v.1%2=1) = true := by decide

theorem normBitStep (p x : Int) :
    (x+p)*(x+p)-x*x = 2*p*x+p*p := by grind

def plusAll (m k : Nat) : Nat :=
  (plusTypes m).foldl (fun s (a,b,c) =>
    s+glFull m (k-1) * 2^(m*m+a*a+b*b) / plusLocal a b c (k-1)) 0

def minusAll (m k : Nat) : Nat :=
  if m%2≠0 then 0 else
    (List.range (m/2+1)).foldl (fun s e =>
      s+glFull m (k-1) * 2^(m*m+2*e*e) / minusLocal e (m/2-e) (k-1)) 0

theorem genuineTrialCounts :
    plusAll 2 3 = 17408 ∧ minusAll 2 3 = 5120 ∧
    plusAll 2 4 = 278528 ∧ minusAll 2 4 = 81920 := by decide

def residues4 : List (Nat × Nat × Nat × Nat) :=
  (List.range 4).flatMap fun a =>
  (List.range 4).flatMap fun b =>
  (List.range 4).flatMap fun c =>
  (List.range 4).map fun d => (a,b,c,d)

def oddCount (x : Nat × Nat × Nat × Nat) : Nat :=
  let (a,b,c,d):=x
  a%2+b%2+c%2+d%2

def valPattern (x : Nat × Nat × Nat × Nat) : Bool :=
  let s := squareSum x
  let b := oddCount x
  if b=0 then true else
  if b%2=1 then decide (s%2=1) else
  if b=2 then decide (s%4=2) else decide (s%8=4)

theorem primitiveNormResidues : residues4.all valPattern = true := by decide

theorem normShiftFour (x y : Int) :
    (x+4*y)*(x+4*y)-x*x = 8*(x*y+2*y*y) := by grind

#print axioms genuineTrialCounts
#print axioms primitiveNormResidues
#print axioms normShiftFour

#print axioms positiveNorms
#print axioms quaternionNorms
#print axioms blockDets
#print axioms rightQuaternionDet
#print axioms nonnegativeRanks
#print axioms quaternionRanks
#print axioms quaternionHalfDetWitness
#print axioms isAntiDifference
#print axioms doubledAntiImage
#print axioms gaussianHalfTrace
#print axioms rankTwoFour
#print axioms rankFourTotals
#print axioms smallerRanks
#print axioms oddExamples
#print axioms oddNormSeeds
#print axioms normBitStep

end GaussianLocal
