
import Std

namespace TenVertexLink

def fixtures : List (List Nat) :=
  [[6, 57, 513, 306, 170, 90, 928, 848, 712, 452], [14, 57, 561, 259, 166, 86, 928, 848, 712, 452], [14, 49, 553, 277, 170, 86, 928, 848, 712, 452], [14, 49, 553, 261, 162, 86, 928, 848, 712, 452], [14, 49, 521, 261, 162, 82, 928, 848, 712, 452], [14, 561, 297, 149, 42, 86, 928, 840, 708, 450], [14, 561, 281, 149, 46, 82, 928, 840, 708, 450], [14, 561, 281, 133, 38, 82, 928, 840, 708, 450], [14, 897, 193, 113, 616, 344, 60, 774, 674, 402], [14, 389, 195, 113, 616, 344, 60, 774, 674, 400], [30, 57, 561, 291, 135, 78, 928, 848, 712, 452], [30, 561, 297, 165, 99, 30, 912, 840, 708, 450]]
def witnesses : List (List (List Nat)) :=
  [[[5, 58, 960]], [[11, 52, 960]], [[13, 50, 960]], [[13, 50, 960]], [[13, 50, 960]], [[13, 50, 960]], [[13, 50, 960]], [[13, 50, 960]], [[5, 898, 120]], [[7, 120, 896]], [[21, 42, 960]], [[13, 50, 960], [19, 44, 960]]]

def verts : List Nat := List.range 10
def fAdj (F : List Nat) (i j : Nat) : Bool :=
  (F[i]?.getD 0).testBit j
def hAdj (F : List Nat) (i j : Nat) : Bool :=
  i != j && !fAdj F i j

def hDeg (F : List Nat) (i : Nat) : Nat :=
  (verts.filter (hAdj F i)).length
def triangles (F : List Nat) : Nat :=
  (verts.flatMap fun i => verts.flatMap fun j =>
    verts.filter fun k => i < j && j < k && hAdj F i j && hAdj F i k && hAdj F j k).length

def shp (C : List Nat) : Bool :=
  let S := C.map (fun m => (verts.filter (m.testBit ·)).length)
  (S.count 4 == 2 && S.count 2 == 1) || (S.count 4 == 1 && S.count 3 == 2)

def listed (F C : List Nat) : Bool :=
  C.length == 3 && shp C &&
  verts.all (fun i => (C.filter (fun m => m.testBit i)).length == 1) &&
  C.all (fun m => verts.all fun i => verts.all fun j =>
    !(m.testBit i && m.testBit j && hAdj F i j))

def noComparable (F : List Nat) : Bool :=
  verts.all fun i => verts.all fun j => i == j ||
    verts.any (fun k => hAdj F i k && !hAdj F j k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem listed_colors :
    (fixtures.zip witnesses).all (fun (F,C) => C != [] && C.all (listed F)) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem degree_and_triangle_profiles :
    fixtures.all (fun F => (verts.all (fun i => 5 ≤ hDeg F i && hDeg F i ≤ 7)) &&
      12 ≤ triangles F && triangles F ≤ 20 && noComparable F) = true := by decide

theorem anchor_minimal_edges (a b c d : Nat)
    (ha : 10 ≤ a) (hb : 10 ≤ b) (hc : 10 ≤ c) (hd : 10 ≤ d) (hs : a+b+c+d ≤ 42) :
    (a = 10 ∧ b = 10) ∨ (a = 10 ∧ c = 10) ∨ (a = 10 ∧ d = 10) ∨
    (b = 10 ∧ c = 10) ∨ (b = 10 ∧ d = 10) ∨ (c = 10 ∧ d = 10) := by omega

#print axioms listed_colors
#print axioms degree_and_triangle_profiles
#print axioms anchor_minimal_edges

def cycleVerts : List Nat := List.range 14
def cAdj (i j : Nat) : Bool := (j+14-i)%14 ∈ ([1,4,7,10,13] : List Nat)
def cNbr (i : Nat) : List Nat := cycleVerts.filter (cAdj i)
def baseRainbow : List (List Nat) := [[1,3,6,9,12],[2,4],[5,7],[8,10],[11,13]]
def shifted (x : Nat) : List (List Nat) :=
  baseRainbow.map (List.map (fun i => (i+x)%14))
def rainbowAt (x : Nat) : Bool :=
  let R := shifted x
  R.length == 5 &&
    cycleVerts.all (fun i => (R.flatten.count i) == (if i == x then 0 else 1)) &&
    R.all (fun C => C.any (cAdj x) && C.all (fun i => C.all (fun j => !cAdj i j)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem cycle_fixture :
    cycleVerts.all (fun i => (cNbr i).length == 5 && rainbowAt i &&
      cycleVerts.all (fun j => (i == j || cNbr i != cNbr j) &&
        (!cAdj i j || cycleVerts.all (fun k => !(cAdj i k && cAdj j k))))) = true := by decide
#print axioms cycle_fixture

end TenVertexLink
