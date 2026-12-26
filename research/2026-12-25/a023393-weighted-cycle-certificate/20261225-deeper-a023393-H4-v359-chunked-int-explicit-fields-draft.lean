import Std
import Init.Data.Nat.Sqrt

set_option maxRecDepth 4096
set_option maxHeartbeats 0
set_option autoImplicit false

def upd (f : Nat→Nat) (i v : Nat) : Nat→Nat := fun j => if j=i then v else f j

namespace A023393M5
structure TickRow where
  a : Nat
  b : Nat
  k : Nat
def TickRow.OK (e : TickRow) : Prop :=
  let d : Nat := 1000000000000000
  let y : Nat := e.k*3141592654
  e.a ≤ e.b ∧ e.k ≤ 1000000 ∧
    360*d^6*(e.b-e.a)^2+360*d^4*y^2*(e.a*e.b)+y^6*(e.a*e.b) ≤
       360*d^6*4000000+30*d^2*y^4*(e.a*e.b)
instance (e : TickRow) : Decidable e.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
inductive TickTable where
  | empty
  | node (key : TickRow) (left right : TickTable)
def tableOK : TickTable→Bool
  | .empty => true
  | .node e l r => decide e.OK && (tableOK l && tableOK r)
def look : TickTable→Nat→Nat→Nat
  | .empty,_,_ => 0
  | .node e l r,a,b =>
    if e.a=a ∧ e.b=b then e.k
    else if a < e.a ∨ a=e.a ∧ b < e.b then look l a b else look r a b
end A023393M5


namespace A023393HighestCertificateCorners

def samples (lo hi : Nat→Nat) : List Nat→List (Nat→Nat)
  | [] => [lo]
  | i::is => (samples lo hi is).flatMap (fun x =>
      [upd x i (lo i),upd x i (hi i)])

end A023393HighestCertificateCorners

namespace A023393HighestIntegerEvaluator
open A023393M5
open A023393HighestCertificateCorners

structure RadialBox where
  lo : Nat → Nat
  hi : Nat → Nat

def first (k : Nat) : Nat := k/8
def second (k : Nat) : Nat := k%8

def sortedTick (T : TickTable) (a b : Nat) : Nat :=
  look T (min a b) (max a b)

def flatTick (T : TickTable) (B : RadialBox) (p : Nat) : Nat :=
  let a := first p
  let b := second p
  let hi := B.hi b
  min (sortedTick T (B.lo a) hi) (sortedTick T (min (B.hi a) hi) hi)

def near (a b : Nat) : Bool := decide (a ≤ b+2000 ∧ b ≤ a+2000)

def stable (B : RadialBox) (p : Nat) : Bool :=
  near (B.lo (first p)) (B.hi (second p)) &&
    near (B.hi (first p)) (B.lo (second p))

def atCorner (T : TickTable) (B : RadialBox) (x : Nat → Nat) (p : Nat) : Nat :=
  if stable B p then
    let a := x (first p)
    let b := x (second p)
    if a*a+b*b ≤ 4000000 then 500000 else min 500000 (sortedTick T a b)
  else flatTick T B p

end A023393HighestIntegerEvaluator

namespace A023393HighestChartCosts
abbrev Recipe := Int × List Nat
end A023393HighestChartCosts

namespace A023393RecordedDonorScores
def f : List Int := [37073,31746,32047,26720,14080,8804,9054,3778,23358,18031,18366,13039,365,(-4911),(-4627),(-9903),44185,39068,39351,34234,21192,16126,16358,11292,30470,25353,25670,20553,7477,2411,2677,(-2389),56934,51607,51908,46581,36641,31365,31615,26339,44474,39147,39482,34155,24181,18905,19189,13913,64046,58929,59212,54095,43753,38687,38919,33853,51586,46469,46786,41669,31293,26227,26493,21427]
def g : List Int := [(-9240),(-9681),(-14266),(-14707),20853,20412,15827,15386,(-10942),(-11383),(-15934),(-16375),19213,18772,14221,13780,(-2128),(-2359),(-6962),(-7193),27965,27734,23131,22900,(-3830),(-4061),(-8630),(-8861),26325,26094,21525,21294,(-9240),(-9681),(-14266),(-14707),20853,20412,15827,15386,(-10942),(-11383),(-15934),(-16375),19213,18772,14221,13780,(-2128),(-2359),(-6962),(-7193),27965,27734,23131,22900,(-3830),(-4061),(-8630),(-8861),26325,26094,21525,21294]
def mixed : List Int := (f.zip g).map (fun p => 4*p.1+3*p.2)
theorem exact_scores : f.length=64 ∧ g.length=64 ∧
    f[15]?=some (-9903) ∧ g[11]?=some (-16375) ∧
    mixed.all (fun z => decide (1728 ≤ z))=true ∧ 1728∈mixed := by decide +kernel
#print axioms exact_scores
end A023393RecordedDonorScores

namespace A023393V333ConcreteWeights
open A023393M5 A023393HighestCertificateCorners A023393HighestIntegerEvaluator
open A023393HighestChartCosts A023393RecordedDonorScores

def angles : TickTable := .node ⟨2987,3051,214828⟩ (.node ⟨1652,3140,189556⟩ (.node ⟨1149,2987,136526⟩ (.node ⟨1124,3013,114256⟩ (.node ⟨1124,2987,127223⟩ (.empty) (.empty)) (.node ⟨1124,3051,92355⟩ (.empty) (.empty))) (.node ⟨1149,3051,105613⟩ (.node ⟨1149,3013,124814⟩ (.empty) (.empty)) (.empty))) (.node ⟨1687,3161,189100⟩ (.node ⟨1652,3183,181064⟩ (.node ⟨1652,3161,185448⟩ (.empty) (.empty)) (.node ⟨1687,3140,193016⟩ (.empty) (.empty))) (.node ⟨2987,3013,216329⟩ (.node ⟨1687,3183,184926⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3013,3183,208536⟩ (.node ⟨3013,3051,213936⟩ (.node ⟨2987,3161,210193⟩ (.node ⟨2987,3140,211111⟩ (.empty) (.empty)) (.node ⟨3013,3013,215375⟩ (.empty) (.empty))) (.node ⟨3013,3161,209479⟩ (.node ⟨3013,3140,210363⟩ (.empty) (.empty)) (.empty))) (.node ⟨3051,5013,31594⟩ (.node ⟨3051,3183,207495⟩ (.node ⟨3051,3161,208387⟩ (.empty) (.empty)) (.empty)) (.node ⟨3183,5013,64409⟩ (.node ⟨3161,5013,60466⟩ (.empty) (.empty)) (.empty))))
theorem certified_angles : tableOK angles=true := by decide +kernel
def box : RadialBox :=
  ⟨fun i => (#[1124,1652,2987,3013,3140,3161,3785,5013] : Array Nat)[i]?.getD 0,fun i => (#[1149,1687,3013,3051,3161,3183,3793,5013] : Array Nat)[i]?.getD 0⟩
def F : List Recipe := [(0,[20]),(0,[2,3]),(0,[29]),((-1000000),[13,12])]
def G : List Recipe := [(0,[20]),(0,[19]),(127850,[31,47]),((-1000000),[13,12])]

def evalCycle (P : List Recipe) (x : Nat→Nat) : Int :=
  (P.map (fun e => e.1+(e.2.map (fun z => (atCorner angles box x z:Int))).sum)).sum
/-- A direct six-bit address; no list of updated functions is normalized. -/
def codeCorner (n : Nat) (i : Nat) : Nat :=
  if i < 6 ∧ (n / (2^(5-i)))%2=1 then box.hi i else box.lo i
def test (n : Nat) : Bool :=
  let x := codeCorner n
  let a := evalCycle F x
  let b := evalCycle G x
  decide (a=f[n]?.getD 0 ∧ b=g[n]?.getD 0 ∧ 1728 ≤ 4*a+3*b)

#print axioms certified_angles
theorem scores_0 : (List.range' 0 4).all test=true := by decide +kernel
#print axioms scores_0
theorem scores_4 : (List.range' 4 4).all test=true := by decide +kernel
#print axioms scores_4
theorem scores_8 : (List.range' 8 4).all test=true := by decide +kernel
#print axioms scores_8
theorem scores_12 : (List.range' 12 4).all test=true := by decide +kernel
#print axioms scores_12
theorem scores_16 : (List.range' 16 4).all test=true := by decide +kernel
#print axioms scores_16
theorem scores_20 : (List.range' 20 4).all test=true := by decide +kernel
#print axioms scores_20
theorem scores_24 : (List.range' 24 4).all test=true := by decide +kernel
#print axioms scores_24
theorem scores_28 : (List.range' 28 4).all test=true := by decide +kernel
#print axioms scores_28
theorem scores_32 : (List.range' 32 4).all test=true := by decide +kernel
#print axioms scores_32
theorem scores_36 : (List.range' 36 4).all test=true := by decide +kernel
#print axioms scores_36
theorem scores_40 : (List.range' 40 4).all test=true := by decide +kernel
#print axioms scores_40
theorem scores_44 : (List.range' 44 4).all test=true := by decide +kernel
#print axioms scores_44
theorem scores_48 : (List.range' 48 4).all test=true := by decide +kernel
#print axioms scores_48
theorem scores_52 : (List.range' 52 4).all test=true := by decide +kernel
#print axioms scores_52
theorem scores_56 : (List.range' 56 4).all test=true := by decide +kernel
#print axioms scores_56
theorem scores_60 : (List.range' 60 4).all test=true := by decide +kernel
#print axioms scores_60

theorem complete_codes : (List.range 64).all test=true := by
  have E : List.range 64 = List.range' 0 4++List.range' 4 4++List.range' 8 4++List.range' 12 4++List.range' 16 4++List.range' 20 4++List.range' 24 4++List.range' 28 4++List.range' 32 4++List.range' 36 4++List.range' 40 4++List.range' 44 4++List.range' 48 4++List.range' 52 4++List.range' 56 4++List.range' 60 4 := by decide +kernel
  rw [E]
  simp only [List.all_append,scores_0,scores_4,scores_8,scores_12,scores_16,scores_20,scores_24,scores_28,scores_32,scores_36,scores_40,scores_44,scores_48,scores_52,scores_56,scores_60,Bool.and_self]

#print axioms complete_codes
end A023393V333ConcreteWeights
