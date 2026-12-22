import Std
namespace JohnsonReverse19
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def bit (x i : Nat) : Bool := x.testBit i
def weight (i : Nat) : Nat := 1 <<< i
def bNat (x : Bool) : Nat := if x then 1 else 0
def edgeList (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => ((List.range n).filter (i < ·)).map (i, ·))
def edgeIdx (n i j : Nat) : Nat :=
  (edgeList n).findIdx (· == (min i j, max i j))

def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: as => (a, as) :: (picks as).map (fun (b, bs) => (b, a :: bs))

def perms {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, l => (picks l).flatMap fun (a, s) => (perms n s).map (a :: ·)

def C5edges (l : List Nat) : Nat :=
  let v := 0 :: l
  (List.zip v (l ++ [0])).foldl (fun m (i,j) => m + weight (edgeIdx 5 i j)) 0

def cyc5 : List Nat := ((perms 4 [1,2,3,4]).map C5edges).eraseDups
def decompCode (c : Nat) := min c (Nat.xor 1023 c)
def decomps : List Nat := (cyc5.map decompCode).eraseDups

def permBit5 (p : List Nat) (c : Nat) : Nat :=
  ((edgeList 5).zipIdx).foldl
    (fun t ((u,v),i) => t + if bit c i then weight (edgeIdx 5 (p.getD u 5) (p.getD v 5)) else 0) 0

def decompPairs : List (Nat × Nat) :=
  decomps.flatMap fun a => (decomps.filter (a < ·)).map (a, ·)

def pairAction (p : List Nat) (s : Nat × Nat) : Nat × Nat :=
  let a := decompCode (permBit5 p s.1)
  let b := decompCode (permBit5 p s.2)
  (min a b, max a b)

theorem cycleSizes : cyc5.length = 12 ∧ decomps.length = 6 ∧ decompPairs.length = 15 := by
  decide

theorem decompTransitive :
    let images := (perms 5 [0,1,2,3,4]).map (fun p => pairAction p (decompPairs.getD 0 (0,0)))
    images.eraseDups.length = 15 ∧ images.all (decompPairs.contains ·) = true := by
  decide

def fanValid (a b c d : Nat) : Bool :=
  (List.range 10).all fun i => bNat (bit a i) + bNat (bit b i) +
    bNat (bit c i) + bNat (bit d i) == 2

def allFanTuples : List (Nat × Nat × Nat × Nat) :=
  cyc5.flatMap fun a => cyc5.flatMap fun b => cyc5.flatMap fun c =>
    (cyc5.filter (fanValid a b c ·)).map (a,b,c,·)

def connectedFanTuples : List (Nat × Nat × Nat × Nat) :=
  allFanTuples.filter (fun (a,b,c,d) => [a,b,c,d].eraseDups.length == 4)

theorem fanTupleCounts :
    allFanTuples.length = 396 ∧ connectedFanTuples.length = 360 := by
  decide

theorem fanComplementTypes :
    allFanTuples.all (fun (a,b,c,d) =>
      let D := [a,b,c,d]
      D.all (fun i => D.contains (Nat.xor 1023 i)) &&
        (D.eraseDups.length == 2 || D.eraseDups.length == 4)) = true := by
  decide

def repC0 : List Nat := [0,1,2,3,4]
def repC1 : List Nat := [0,1,3,4,2]
def cycleCode5 : List Nat → Nat
  | [] => 0
  | a::as => (List.zip (a::as) (as ++ [a])).foldl
      (fun m (i,j) => m + weight (edgeIdx 5 i j)) 0

def repCycleMasks : List Nat :=
  let a := cycleCode5 repC0
  let b := cycleCode5 repC1
  [a, Nat.xor 1023 a, b, Nat.xor 1023 b]

def faceMask (a b c : Nat) := weight a + weight b + weight c
def lexNat : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => if a == b then lexNat as bs else a < b

def sortedInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a::as =>
    if lexNat ((List.range 9).filter (bit x ·)) ((List.range 9).filter (bit a ·)) then
      x::a::as else a::sortedInsert x as

def repFacesRebuild : List Nat :=
  let tetra := [faceMask 0 1 2, faceMask 0 1 3, faceMask 0 2 3, faceMask 1 2 3]
  let fans := (repCycleMasks.zipIdx).flatMap fun (m,a) =>
    ((edgeList 5).zipIdx).filterMap (fun ((i,j),t) =>
      if bit m t then some (faceMask a (4+i) (4+j)) else none)
  (tetra ++ fans).foldl (fun out x => sortedInsert x out) []

def repFaces : List Nat :=
  [7, 11, 13, 49, 273, 97, 193, 385, 14, 82, 146, 162, 290,
   322, 52, 84, 164, 324, 388, 152, 280, 104, 296, 200]

theorem repFacesCheck : repFacesRebuild = repFaces := by decide

def incident (i j : Nat) : List Nat := repFaces.filter (fun f => bit f i && bit f j)
def firstFace (i j : Nat) : Nat := (incident i j).headD 0

theorem fanPairDouble :
    repFaces.length = 24 ∧ repFaces.eraseDups.length = 24 ∧
      (edgeList 9).all (fun (i,j) => (incident i j).length == 2) = true := by
  decide

def allowedBottom (p : List Nat) : Bool :=
  repCycleMasks.all (fun c => repCycleMasks.contains (permBit5 p c))

def fanAutos : List (List Nat) :=
  ((perms 5 [0,1,2,3,4]).filter allowedBottom).map fun p =>
     repCycleMasks.map (fun c => repCycleMasks.findIdx (· == permBit5 p c)) ++ p.map (4+·)

def maskImage (p : List Nat) (T : Nat) : Nat :=
  (List.range 9).foldl (fun out j => out + if bit T j then weight (p.getD j 9) else 0) 0

theorem exactAutos :
    fanAutos.length = 8 ∧ fanAutos.eraseDups.length = 8 ∧
      fanAutos.all (fun p => repFaces.all (fun f => repFaces.contains (maskImage p f))) = true := by
  decide

def placeMap (p : List Nat) : List (Nat × Bool) :=
  (edgeList 9).map (fun (i,j) =>
    let u := p.getD i 9
    let v := p.getD j 9
    (edgeIdx 9 u v, maskImage p (firstFace i j) != firstFace u v))

def transformed (m : List (Nat × Bool)) (x : Nat) : Nat :=
  m.zipIdx.foldl (fun y ((j, f), i) => y + if (bit x i ^^ f) then weight j else 0) 0

def starBit (x i : Nat) : Bool :=
  if i == 0 then false else bit x (i-1)

def normalize (x : Nat) : Nat :=
  (edgeList 9).zipIdx.foldl (fun y ((i,j),k) =>
    y + if bit x k ^^ starBit x i ^^ starBit x j then weight k else 0) 0

def faceParity (x f : Nat) : Nat :=
  ((edgeList 9).zipIdx.foldl (fun y ((i,j),k) =>
      y + if bit f i && bit f j then bNat (bit x k ^^ (firstFace i j != f)) else 0) 0) % 2

def validClass (x : Nat) : Bool :=
  normalize x == x && repFaces.all (fun f => faceParity x f == 0)

def representatives : List Nat :=
  [10501097984, 10501125632, 10501818880, 10501846528,
   10503195136, 10503222784, 10503916032, 10503943680]

def expanded : List Nat :=
  let tables := fanAutos.map placeMap
  representatives.flatMap fun x => tables.map (fun table => normalize (transformed table x))

theorem markedOrbitDistinct :
      expanded.length = 64 ∧ expanded.eraseDups.length = 64 := by
  decide

theorem markedOrbitValid : expanded.all validClass = true := by
  decide

theorem incidenceParity (a b c : Bool) :
    (bNat a + bNat b + bNat c) % 2 = 0 ↔ c = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem twoOccurrences (a : Bool) : bNat a + bNat (!a) = 1 := by cases a <;> decide

theorem liftPairDiff (a b t : Bool) : ((!a) ^^ (!b)) = (a ^^ b) ∧
    ((a ^^ t) ^^ (b ^^ t)) = (a ^^ b) := by
  cases a <;> cases b <;> cases t <;> decide

theorem totalEven (l : List Nat) (h : ∀ n ∈ l, n % 2 = 0) : l.sum % 2 = 0 := by
  induction l with
  | nil => decide
  | cons n ns ih =>
    have hn := h n (by simp)
    have hh : ∀ x ∈ ns, x % 2 = 0 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hi := ih hh
    rw [List.sum_cons, Nat.add_mod, hn, hi]

theorem componentEven (ls : List Nat) (E : Nat) (he : ls.sum = E)
    (hf : ∀ m ∈ ls, m % 2 = 0) : E % 2 = 0 := by
  rw [← he]; exact totalEven ls hf

theorem sharpLabels : 126 * 360 = 45360 ∧ 2^(36-24+2) = 16384 ∧
    2^(36-24+2-8) = 64 ∧ 2^(36-24+1-8) = 32 ∧ 64 / 8 = 8 := by decide

#print axioms cycleSizes
#print axioms decompTransitive
#print axioms fanTupleCounts
#print axioms fanComplementTypes
#print axioms repFacesCheck
#print axioms fanPairDouble
#print axioms exactAutos
#print axioms markedOrbitDistinct
#print axioms markedOrbitValid
#print axioms incidenceParity
#print axioms twoOccurrences
#print axioms liftPairDiff
#print axioms totalEven
#print axioms componentEven
#print axioms sharpLabels
end JohnsonReverse19
