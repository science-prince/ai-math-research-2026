import Std.Tactic
namespace FivePartRigidity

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


end FivePartRigidity

namespace TriangleExtension

open FivePartRigidity

/-- The three exceptional triangle-containing shapes are:
  K3 + 2 isolates, paw + isolate, and diamond + isolate.
  All counts are exact; the defect is scaled by 3. -/
def check (Es Ms Ws Ls Ss Js Ts Rs : List Nat) (m : Nat) : Bool := Id.run do
  let h := count m Es
  let m_2 := count m Ms
  let w := count m Ws
  let l := count m Ls
  let s := count m Ss
  let j := count m Js
  let t := count m Ts
  let i4 := countDel m Rs
  let i5 : Nat := if h == 0 then 1 else 0
  let lhs := 60 + 72*m_2 + 50*w + 3*i4
  let rhs := 75*i5 + 66*h + 36*l + 56*j + 28*s
  let paw := t == 1 && h == 4 && w == 5
  let expected : Nat :=
    if t == 1 && h == 3 then 12
    else if paw then 18
    else if t == 2 && h == 5 then 2
    else 0
  return (lhs - rhs == expected) && decide (lhs ≤ rhs + 18*t) &&
    (t == 0 || lhs != rhs + 18*t || paw)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem fast_all : (List.range 1024).all
    (check fastE fastM fastW fastL fastS fastJ fastT fastR) = true := by decide +kernel

theorem literal_all : (List.range 1024).all
    (check maskE maskM maskW maskL maskS maskJ maskT maskR) = true := by
  rcases literal_lists with ⟨e,m,w,l,s,j,t,r⟩
  rw [← e, ← m, ← w, ← l, ← s, ← j, ← t, ← r]
  exact fast_all

theorem pointwise (m : Nat) (hm : m < 1024) :
    check maskE maskM maskW maskL maskS maskJ maskT maskR m = true := by
  exact List.all_eq_true.mp literal_all m (List.mem_range.mpr hm)

#print axioms TriangleExtension.pointwise
end TriangleExtension
