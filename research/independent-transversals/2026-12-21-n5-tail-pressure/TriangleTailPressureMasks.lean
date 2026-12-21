import Std.Tactic
namespace TriangleTailPressureMasks

def V : List Nat := List.range 5
abbrev Edge := Nat × Nat
def pairs : List Edge := V.flatMap fun i => (V.filter (i < ·)).map fun j => (i,j)
def bit (i j : Nat) : Nat := 2 ^ pairs.idxOf (min i j, max i j)
def wedges : List (Nat × Nat × Nat) := V.flatMap fun i =>
  (pairs.filter fun (j,k) => i != j && i != k).map fun (j,k) => (i,j,k)
def maskE : List Nat := pairs.map fun (i,j) => bit i j
def maskM : List Nat := pairs.flatMap fun (i,j) =>
  (pairs.filter fun (k,l) => i < k && i != l && j != k && j != l).map fun (k,l) => bit i j + bit k l
def maskW : List Nat := wedges.map fun (i,j,k) => bit i j + bit i k
def maskL : List Nat := pairs.flatMap fun (i,j) => V.flatMap fun k =>
  (V.filter fun l => i != k && j != k && i != l && j != l && k != l).map
    fun l => bit i j + bit i k + bit j l
def maskS : List Nat := wedges.flatMap fun (i,j,k) =>
  (V.filter fun l => i != l && k < l).map fun l => bit i j + bit i k + bit i l
def maskJ : List Nat := wedges.flatMap fun (i,j,k) =>
  (pairs.filter fun (l,t) => i != l && j != l && k != l && i != t && j != t && k != t).map
    fun (l,t) => bit i j + bit i k + bit l t
def maskT : List Nat := pairs.flatMap fun (i,j) =>
  (V.filter (j < ·)).map fun k => bit i j + bit i k + bit j k
def maskR : List Nat := V.map fun k =>
  (((pairs.filter fun (i,j) => i != k && j != k).map fun (i,j) => bit i j).foldl (· + ·) 0)

def fastE : List Nat := [1,2,4,8,16,32,64,128,256,512]
def fastM : List Nat := [129,257,513,34,66,514,20,68,260,24,40,136,528,288,192]
def fastW : List Nat := [3,5,9,6,10,12,17,33,65,48,80,96,18,130,258,144,272,384,36,132,516,160,544,640,72,264,520,320,576,768]
def fastL : List Nat := [35,67,21,69,25,41,131,259,22,262,26,138,133,517,38,518,44,140,265,521,74,522,76,268,145,273,50,304,82,208,161,545,52,560,100,224,321,577,88,592,104,352,162,642,148,656,388,416,322,770,280,784,392,448,580,772,552,800,648,704]
def fastS : List Nat := [7,11,13,14,49,81,97,112,146,274,386,400,164,548,644,672,328,584,776,832]
def fastJ : List Nat := [515,261,137,70,42,28,529,289,193,56,84,98,530,194,290,152,276,385,292,196,532,168,546,641,200,296,536,324,578,769]
def fastT : List Nat := [19,37,73,134,266,524,176,336,608,896]
def fastR : List Nat := [1008,910,621,347,183]

theorem literal_lists :
    fastE = maskE ∧ fastM = maskM ∧ fastW = maskW ∧ fastL = maskL ∧
    fastS = maskS ∧ fastJ = maskJ ∧ fastT = maskT ∧ fastR = maskR := by decide

def count (m : Nat) (xs : List Nat) : Nat :=
  (xs.filter fun a => (m &&& a) == a).length
def countDel (m : Nat) (xs : List Nat) : Nat :=
  (xs.filter fun a => (m &&& a) == 0).length


abbrev Description := Nat × List Nat × Nat
def triangles : List Description := pairs.flatMap fun (i,j) =>
  (V.filter (j < ·)).map fun k =>
    let inside := fun w => w == i || w == j || w == k
    let cut := (pairs.filter fun (a,b) => inside a != inside b).map fun (a,b) => bit a b
    let other := (pairs.filter fun (a,b) => !inside a && !inside b).head!
    (bit i j + bit i k + bit j k,cut,bit other.1 other.2)
def fastTriangles : List Description := [
  (19,[4,8,32,64,128,256],512),
  (37,[2,8,16,64,128,512],256),
  (73,[2,4,16,32,256,512],128),
  (134,[1,8,16,32,256,512],64),
  (266,[1,4,16,64,128,512],32),
  (524,[1,2,32,64,128,256],16),
  (176,[1,2,4,64,256,512],8),
  (336,[1,2,8,32,128,512],4),
  (608,[1,4,8,16,128,256],2),
  (896,[2,4,8,16,32,64],1)]
theorem literal_triangles : fastTriangles = triangles := by decide

def charge (Es Ms Ws Ls Ss Js Rs : List Nat) (Ts : List Description) (m : Nat) : Bool := Id.run do
  let e := count m Es
  let p := count m Ms
  let w := count m Ws
  let l := count m Ls
  let s := count m Ss
  let j := count m Js
  let i4 := countDel m Rs
  let i5 : Nat := if e == 0 then 1 else 0
  let lo := 60 + 72*p + 50*w + 3*i4
  let hi := 75*i5 + 66*e + 36*l + 56*j + 28*s
  let q : Int := Int.ofNat hi - Int.ofNat lo
  let present := Ts.filter fun (ti,_,_) => (m &&& ti) == ti
  let t := Int.ofNat present.length
  if present.isEmpty then return decide (0 ≤ q)
  return present.all fun (_,cut,tail) =>
    let k := Int.ofNat (count m cut)
    let a : Int := if (m &&& tail) == tail then 1 else 0
    let hit : Int := if k > 0 then 1 else 0
    decide (t * (-12 - 6*k + 18*a + 23*max 0 (k-1) + 66*a*hit) ≤ q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem all_masks_fast : (List.range 1024).all
    (charge fastE fastM fastW fastL fastS fastJ fastR fastTriangles) = true := by decide +kernel

theorem all_masks : (List.range 1024).all
    (charge maskE maskM maskW maskL maskS maskJ maskR triangles) = true := by
  rcases literal_lists with ⟨e,m,w,l,s,j,t,r⟩
  rw [← e, ← m, ← w, ← l, ← s, ← j, ← r, ← literal_triangles]
  exact all_masks_fast

theorem pointwise (m : Nat) (hm : m < 1024) :
    charge maskE maskM maskW maskL maskS maskJ maskR triangles m = true :=
  List.all_eq_true.mp all_masks m (List.mem_range.mpr hm)

#print axioms literal_triangles
#print axioms all_masks_fast
#print axioms all_masks
#print axioms pointwise
end TriangleTailPressureMasks
