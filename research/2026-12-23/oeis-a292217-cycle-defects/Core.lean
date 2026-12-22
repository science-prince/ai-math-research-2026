import Lean

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! Exact auxiliary algebra for A292217; no analytic or infinitude claim. -/
namespace AliquotFaults

def pathEdges (x : Int) : List Int → Int → List Int
  | [], y => [x+y]
  | a::t, y => (x+a)::pathEdges a t y

def alt : List Int → Int
  | [] => 0
  | a::t => a-alt t

def sign : Nat → Int
  | 0 => 1
  | n+1 => -sign n

theorem signParity (n : Nat) : sign n = (if n % 2 = 0 then 1 else -1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [sign, ih]
    by_cases h : n%2=0
    · have h' : (n+1)%2 ≠ 0 := by omega
      simp [h,h']
    · have h' : (n+1)%2 = 0 := by omega
      simp [h,h']

theorem totalPath (x y : Int) (t : List Int) :
    (pathEdges x t y).sum = x+y+2*t.sum := by
  induction t generalizing x with
  | nil => simp [pathEdges]
  | cons a t ih =>
    simp only [pathEdges, List.sum_cons]
    rw [ih]
    omega

theorem altPath (x y : Int) (t : List Int) :
    alt (pathEdges x t y) = x+sign t.length*y := by
  induction t generalizing x with
  | nil => simp [pathEdges,alt,sign]
  | cons a t ih =>
    simp only [pathEdges, alt, List.length_cons, sign]
    rw [ih]
    grind

def split : List Int → List Int × List Int
  | [] => ([],[])
  | a :: t => (a :: (split t).2, (split t).1)

theorem splitTotal (xs : List Int) :
    (split xs).1.sum + (split xs).2.sum = xs.sum := by
  induction xs with
  | nil => decide
  | cons a t ih =>
    simp only [split,List.sum_cons]
    omega

theorem splitAlt (xs : List Int) :
    (split xs).1.sum - (split xs).2.sum = alt xs := by
  induction xs with
  | nil => decide
  | cons a t ih =>
    simp only [split,List.sum_cons,alt]
    omega

theorem evenBothHalves (x : Int) (t : List Int) (h : t.length%2=1) :
    (split (pathEdges x t x)).1.sum = x+t.sum ∧
    (split (pathEdges x t x)).2.sum = x+t.sum := by
  have ht := totalPath x x t
  have ha := altPath x x t
  have h' : t.length%2 ≠ 0 := by omega
  have hs : sign t.length = -1 := by rw [signParity]; simp [h']
  rw [hs] at ha
  have h1 := splitTotal (pathEdges x t x)
  have h2 := splitAlt (pathEdges x t x)
  omega

theorem oddAltTwice (x : Int) (t : List Int) (h : t.length%2=0) :
    alt (pathEdges x t x) = 2*x := by
  rw [altPath, signParity]
  simp [h]
  omega

theorem allMultipleAlt (xs : List Int) (m : Int)
    (h : ∀ a ∈ xs, a%m=0) : alt xs % m = 0 := by
  induction xs with
  | nil => simp [alt]
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [alt]
    rw [Int.sub_emod,h1,h2]
    simp

theorem nonmultipleSummand (xs : List Int) (m : Int)
    (h : xs.sum % m ≠ 0) : ∃ a ∈ xs, a%m≠0 := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    by_cases h1 : a%m=0
    · have h2 : t.sum % m ≠ 0 := by
        intro h0
        apply h
        rw [List.sum_cons, Int.add_emod, h1,h0]
        simp
      obtain ⟨b,hb,hb'⟩ := ih h2
      exact ⟨b,by simp [hb],hb'⟩
    · exact ⟨a,by simp,h1⟩

theorem evenHalfWitnesses (x m : Int) (t : List Int)
    (he : t.length%2=1) (hf : (x+t.sum)%m ≠ 0) :
    (∃ a ∈ (split (pathEdges x t x)).1, a%m≠0) ∧
    (∃ a ∈ (split (pathEdges x t x)).2, a%m≠0) := by
  obtain ⟨h1,h2⟩ := evenBothHalves x t he
  constructor
  · apply nonmultipleSummand
    rwa [h1]
  · apply nonmultipleSummand
    rwa [h2]

theorem soleDefectAlt (x y m : Int) (t : List Int)
    (h : ∀ a ∈ pathEdges y t x, a%m=0) :
    alt (pathEdges x (y::t) x)%m = (x+y)%m := by
  have h0 := allMultipleAlt (pathEdges y t x) m h
  simp only [pathEdges,alt]
  rw [Int.sub_emod,h0,Int.sub_zero,Int.emod_emod]

theorem noSoleDefectEven (x y m : Int) (t : List Int)
    (ht : t.length%2=0) (h : ∀ a ∈ pathEdges y t x, a%m=0) :
    (x+y)%m=0 := by
  have hs := soleDefectAlt x y m t h
  have hc := altPath x x (y::t)
  have hp : (y::t).length%2 ≠ 0 := by
    simp only [List.length_cons]
    omega
  rw [signParity,if_neg hp] at hc
  have hz : alt (pathEdges x (y::t) x) = 0 := by omega
  rw [hz,Int.zero_emod] at hs
  exact hs.symm

theorem soleDefectOdd (x y m : Int) (t : List Int)
    (ht : t.length%2=1) (h : ∀ a ∈ pathEdges y t x, a%m=0) :
    (x+y)%m=(2*x)%m := by
  have hs := soleDefectAlt x y m t h
  have hp : (y::t).length%2=0 := by
    simp only [List.length_cons]
    omega
  rw [oddAltTwice x (y::t) hp] at hs
  exact hs.symm

theorem splitFactorA (a b d e : Int) (h : d*e=a*b) :
    (a+d)*(a+e)=a*(a+b+d+e) := by grind

theorem splitFactorB (a b d e : Int) (h : d*e=a*b) :
    (b+d)*(b+e)=b*(a+b+d+e) := by grind

theorem borhoSum (a b A B d e D U V : Int)
    (h : d*e=a*b)
    (hU : D^2*U=A*B^2*(a+d)*(a+e))
    (hV : D^2*V=B*A^2*(b+d)*(b+e)) :
    D^2*(U+V)=A*B*(a+b+d+e)*(a*B+b*A) := by
  have hU' : D^2*U=A*B^2*a*(a+b+d+e) := by
    calc D^2*U = A*B^2*((a+d)*(a+e)) := by grind
         _ = A*B^2*(a*(a+b+d+e)) := by rw [splitFactorA a b d e h]
         _ = _ := by grind
  have hV' : D^2*V=B*A^2*b*(a+b+d+e) := by
    calc D^2*V = B*A^2*((b+d)*(b+e)) := by grind
         _ = B*A^2*(b*(a+b+d+e)) := by rw [splitFactorB a b d e h]
         _ = _ := by grind
  calc
    D^2*(U+V)=D^2*U+D^2*V := by grind
    _ = _ := by rw [hU',hV']; grind

theorem shiftR (a b A B d e : Int) :
    let D := a*B+b*A-A*B
    let T := a+b+d+e
    (A-a)*B^2*T+B*(2*a+d+e)*D = A*B*b*T+B*(a-b)*D := by
  dsimp
  grind

theorem shiftU (a b A B d e : Int) :
    let D := a*B+b*A-A*B
    let T := a+b+d+e
    (B-b)*A^2*T+A*(2*b+d+e)*D = A*B*a*T+A*(b-a)*D := by
  dsimp
  grind

def residue5 (a b A B d e : Int) : Bool × Bool :=
  let D := a*B+b*A-A*B
  let T := a+b+d+e
  let ok := (d*e-a*b)%5 == 0 && D%5 != 0 &&
    (B*(a+d)-D)%5 != 0 && (B*(a+e)-D)%5 != 0 &&
    (A*(b+d)-D)%5 != 0 && (A*(b+e)-D)%5 != 0 &&
    (A*B*b*T+B*(a-b)*D-D^2)%5 != 0 &&
    (A*B*a*T+A*(b-a)*D-D^2)%5 != 0
  (ok, ok && (A*B*T*(a*B+b*A))%5 != 0)

def row5 (a b : Int) : Nat × Nat :=
  let rows := (List.range 5).flatMap fun A =>
    (List.range 5).flatMap fun B =>
      (List.range 5).flatMap fun d =>
        (List.range 5).map fun e =>
          residue5 a b (Int.ofNat A) (Int.ofNat B) (Int.ofNat d) (Int.ofNat e)
  rows.foldl (fun (u,v) (eligible,bad) => (u+(if eligible then 1 else 0),v+(if bad then 1 else 0))) (0,0)

theorem ratio5table :
    ([(1,1),(2,3),(3,2)] : List (Int × Int)).map
      (fun (p,i) => ((p*i)%5, ((p+1)*i)%5)) = [(1,2),(1,4),(1,3)] := by decide
theorem atFiveLocalRatio : (5:Int)*4 = 5*(5-1) := by decide
theorem balancedCycleFactor : ((5:Int)+1)*5=3*10 := by decide
theorem binaryCore5Factor : (2:Int)*15-2 = 2*14 := by decide
theorem crtLeadingLevel : ((1:Int)*3)*8 = 3*(2*4) := by decide
theorem publishedFirstSum : (12496:Int)+14288+15472+14536+14264=71056 := by decide
theorem borho66Sum : (39436853599990:Int)+49492156514570+62074019438326+49491465978122=200494495531008 := by decide
theorem borho66Mod : (200494495531008:Int)%10=8 := by decide
theorem borho66Params : (171710:Int)*129024+71806*387072-387072*129024=7225344 := by decide

theorem residueRow0 : (List.range 5).map (fun b => row5 0 (Int.ofNat b)) = [(88,0),(51,33),(51,33),(51,33),(51,33)] := by decide

theorem residueRow1 : (List.range 5).map (fun b => row5 1 (Int.ofNat b)) = [(51,33),(51,6),(48,0),(48,0),(52,4)] := by decide

theorem residueRow2 : (List.range 5).map (fun b => row5 2 (Int.ofNat b)) = [(51,33),(48,0),(51,6),(52,4),(48,0)] := by decide

theorem residueRow3 : (List.range 5).map (fun b => row5 3 (Int.ofNat b)) = [(51,33),(48,0),(52,4),(51,6),(48,0)] := by decide

theorem residueRow4 : (List.range 5).map (fun b => row5 4 (Int.ofNat b)) = [(51,33),(52,4),(48,0),(48,0),(51,6)] := by decide

end AliquotFaults
#print axioms AliquotFaults.signParity
#print axioms AliquotFaults.totalPath
#print axioms AliquotFaults.altPath
#print axioms AliquotFaults.splitTotal
#print axioms AliquotFaults.splitAlt
#print axioms AliquotFaults.evenBothHalves
#print axioms AliquotFaults.oddAltTwice
#print axioms AliquotFaults.allMultipleAlt
#print axioms AliquotFaults.nonmultipleSummand
#print axioms AliquotFaults.evenHalfWitnesses
#print axioms AliquotFaults.soleDefectAlt
#print axioms AliquotFaults.noSoleDefectEven
#print axioms AliquotFaults.soleDefectOdd
#print axioms AliquotFaults.splitFactorA
#print axioms AliquotFaults.splitFactorB
#print axioms AliquotFaults.borhoSum
#print axioms AliquotFaults.shiftR
#print axioms AliquotFaults.shiftU
#print axioms AliquotFaults.ratio5table
#print axioms AliquotFaults.atFiveLocalRatio
#print axioms AliquotFaults.balancedCycleFactor
#print axioms AliquotFaults.binaryCore5Factor
#print axioms AliquotFaults.crtLeadingLevel
#print axioms AliquotFaults.publishedFirstSum
#print axioms AliquotFaults.borho66Sum
#print axioms AliquotFaults.borho66Mod
#print axioms AliquotFaults.borho66Params
#print axioms AliquotFaults.residueRow0
#print axioms AliquotFaults.residueRow1
#print axioms AliquotFaults.residueRow2
#print axioms AliquotFaults.residueRow3
#print axioms AliquotFaults.residueRow4
