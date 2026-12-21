import Std

namespace SteinerOrder54

def mat : List (Nat × Nat × Nat × Nat) :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
  (List.range 3).flatMap fun c => (List.range 3).map fun d => (a,b,c,d)
def det : Nat × Nat × Nat × Nat → Nat
  | (a,b,c,d) => (a*d + 9 - b*c) % 3
def mm : (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) →
     (Nat × Nat × Nat × Nat)
  | (a,b,c,d), (e,f,g,h) => ((a*e+b*g)%3,(a*f+b*h)%3,(c*e+d*g)%3,(c*f+d*h)%3)
def mid : Nat × Nat × Nat × Nat := (1,0,0,1)
def neg : Nat × Nat × Nat × Nat := (2,0,0,2)
def slInvol : List (Nat × Nat × Nat × Nat) :=
  mat.filter fun u => det u == 1 && mm u u == mid && u != mid

theorem onlySLInvolution : slInvol = [neg] := by decide
theorem negSquare : mm (0,2,1,0) (0,2,1,0) = neg := by decide
theorem splitInvolutionCentralizers :
  (mat.filter fun u => det u != 0 && mm u u == mid && u != mid && u != neg).all
   (fun u => ((mat.filter fun v => det v != 0 && mm u v == mm v u).length) == 4) = true := by decide

theorem quotientOrbitArithmetic (f b a : Nat)
    (hf : f ≤ 3) (hb : b ≤ 4) (hz : f = 0 ∨ b = 0)
    (h : f + 3*b + 9*a = 15) : f = 0 ∧ b = 2 ∧ a = 1 := by
  rcases hz with hz | hz <;> omega

def orbitSizes := [27,36]
theorem primeOrbitCheck : orbitSizes.all (fun m => m % 5 != 0 && m % 11 > 1) = true := by decide
theorem fourSylowsArithmetic :
  ((([108,216].flatMap fun m => [12,24].map fun q => (m,q)).filter
       fun u => u.1 % u.2 == 0).map fun u => u.1 / u.2) = [9,18,9] := by decide

def mod3 (x : Nat) : Nat := x%3
def tr (a b c j : Nat) : Nat :=
  if j<27 then
    let x := j/9; let y := j/3%3; let z := j%3
    9 * mod3 (a+x) + 3 * mod3 (b+y) + mod3 (c+z+a*y)
  else if j<36 then
    let y := (j-27)/3; let z := j%3
    27 + 3 * mod3 (b+y) + mod3 (c+z+a*y)
  else
    let x := (j-36)/3; let z := j%3
    36 + 3 * mod3 (a+x) + mod3 (c+z+9-(a+x)*b%3)
def flip (j : Nat) : Nat :=
  if j<27 then
    let a := j/9; let b := j/3%3; let c := j%3
    9*b + 3*a + mod3 (a*b+3-c)
  else if j<36 then
    36+3*((j-27)/3) + mod3 (3-j%3)
  else
    27+3*((j-36)/3) + mod3 (3-j%3)

-- k = 2*(9*a+3*b+c)+t, t in {0,1}; zero-based point indices.
def perm (k j : Nat) : Nat :=
  let q := k/2
  tr (q/9) (q/3%3) (q%3) (if k%2=0 then j else flip j)
def it (k : Nat) : Nat → Nat → Nat
  | 0, j => j
  | n+1, j => perm k (it k n j)
def orb (k j size : Nat) : List Nat :=
  (List.range size).map fun n => it k n j
def mask (l : List Nat) : Nat := (l.map fun j => 2^j).sum
def size (m : Nat) : Nat := ((List.range 45).filter m.testBit).length
def within (B D : Nat) : Nat := size (B &&& D)
def T : Nat := mask ((orb 24 0 3) ++ (orb 24 27 3))
def allPts := List.range 45
def Cand : List Nat :=
  (((allPts.map fun j => mask (orb 24 j 3)).filter fun B => within T B == 0).eraseDups).map
      fun B => T ||| B

def len3Fixed (k : Nat) : List Nat :=
  allPts.filter fun j => it k 3 j == j
def forced6 (k p : Nat) : Nat := mask (len3Fixed k ++ orb k p 6)
def allowed : List Nat :=
  [117469191,68585259008,
   forced6 37 0,forced6 39 0,forced6 41 0,
   forced6 37 27,forced6 39 27,forced6 41 27]

theorem sigmaOrbitCertificate :
  (allPts.map (perm 24)).eraseDups.length=45 ∧
  (allPts.all fun j => it 24 3 j == j && perm 24 j != j)=true ∧
  (T = 18421387265) ∧ Cand.length=13 := by decide
theorem checkForcedSources :
  ([37,39,41].all fun k =>
    (allPts.map (perm k)).eraseDups.length == 45 &&
    (allPts.all fun j => it k 6 j == j && it k 2 j != j) &&
    (len3Fixed k).length == 3 &&
    !((len3Fixed k).contains 0) && !((len3Fixed k).contains 27)) = true := by decide
theorem centralBlocks :
  mask ([0,1,2,12,13,14,24,25,26]) = 117469191 ∧
  mask ([27,28,29,30,31,32,33,34,35]) = 68585259008 := by decide
theorem thirteenConflicts :
  (Cand.all fun B =>
    size B == 9 && allowed.any (fun M => B != M && within M B >= 6)) = true := by decide

#print axioms onlySLInvolution
#print axioms negSquare
#print axioms splitInvolutionCentralizers
#print axioms quotientOrbitArithmetic
#print axioms primeOrbitCheck
#print axioms fourSylowsArithmetic
#print axioms sigmaOrbitCertificate
#print axioms checkForcedSources
#print axioms centralBlocks
#print axioms thirteenConflicts

end SteinerOrder54
