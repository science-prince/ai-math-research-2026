import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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


namespace A023393SortedAtlas

/-- Four strictly ordered ordinary slots, no three consecutive, and
one occupied slot isolated. An isolated slot forces at least one of
the two outer separations to be at least two. -/
theorem only_three {a b c d : Nat} (hab : a< b) (hbc : b< c) (hcd : c< d)
    (hd : d< 6) (n₁ : b≠ a+1 ∨ c≠ b+1) (n₂ : c≠ b+1 ∨ d≠ c+1)
    (iso : a+1< b ∨ c+1< d) :
    [a,b,c,d]=[0,1,3,5] ∨ [a,b,c,d]=[0,2,3,5] ∨ [a,b,c,d]=[0,2,4,5] := by
  have H : (a=0 ∧ b=1 ∧ c=3 ∧ d=5) ∨ (a=0 ∧ b=2 ∧ c=3 ∧ d=5) ∨
      (a=0 ∧ b=2 ∧ c=4 ∧ d=5) := by omega
  rcases H with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem outer_separation_from_isolation {a b c d : Nat}
    (I : a+1< b ∨ (a+1< b ∧ b+1< c) ∨ (b+1< c ∧ c+1< d) ∨ c+1< d) :
    a+1< b ∨ c+1< d := by omega

def shapeAtlas : List (List Nat × List Nat) :=
  [
    ([6,2,3,4,5],[0,0,1,3,5]),([6,2,3,4,5],[0,0,2,3,5]),
    ([6,2,3,5,4],[0,0,1,3,5]),([6,2,4,3,5],[0,0,1,3,5]),
    ([6,2,4,3,5],[0,0,2,3,5]),([6,2,4,5,3],[0,0,1,3,5]),
    ([6,2,5,3,4],[0,0,2,4,5]),([6,2,5,4,3],[0,0,2,4,5]),
    ([6,3,2,4,5],[0,0,1,3,5]),([6,3,2,4,5],[0,0,2,3,5]),
    ([6,3,2,5,4],[0,0,1,3,5]),([6,3,4,2,5],[0,0,1,3,5]),
    ([6,3,4,2,5],[0,0,2,3,5]),([6,4,2,3,5],[0,0,1,3,5]),
    ([6,4,2,3,5],[0,0,2,3,5]),([6,4,2,5,3],[0,0,1,3,5]),
    ([6,4,3,2,5],[0,0,1,3,5]),([6,4,3,2,5],[0,0,2,3,5])]

def labels (a b c d : Fin 4) : List Nat := [a.val+2,b.val+2,c.val+2,d.val+2]
def neighbor (a b : Nat) : Bool := decide (a+1=b ∨ b+1=a)

def eligible (slots p : List Nat) : Bool :=
  let j := p.idxOf 5
  decide (p.Nodup ∧ p.idxOf 2< j) &&
    (List.range 4).all (fun k => if k=j then true else
      !(neighbor (slots[k]?.getD 0) (slots[j]?.getD 0)))

theorem atlas_A : ∀ a b c d : Fin 4,
    eligible [0,1,3,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,1,3,5])∈shapeAtlas := by decide +kernel
theorem atlas_B : ∀ a b c d : Fin 4,
    eligible [0,2,3,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,2,3,5])∈shapeAtlas := by decide +kernel
theorem atlas_C : ∀ a b c d : Fin 4,
    eligible [0,2,4,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,2,4,5])∈shapeAtlas := by decide +kernel

theorem covered {slots : List Nat} (a b c d : Fin 4)
    (shape : slots=[0,1,3,5] ∨ slots=[0,2,3,5] ∨ slots=[0,2,4,5])
    (h : eligible slots (labels a b c d)=true) :
    (6::labels a b c d,0::slots)∈shapeAtlas := by
  rcases shape with H | H | H
  · subst slots
    exact atlas_A a b c d h
  · subst slots
    exact atlas_B a b c d h
  · subst slots
    exact atlas_C a b c d h

def lowAtlas : List (Nat × Nat) :=
  [(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,4),(3,0),(3,1),(3,4),(4,1),(4,2)]

theorem atlas_counts : shapeAtlas.length=18 ∧ shapeAtlas.Nodup ∧ lowAtlas.length=12 ∧ lowAtlas.Nodup :=
  by decide +kernel

#print axioms only_three
#print axioms covered
#print axioms atlas_counts
end A023393SortedAtlas

namespace A023393PackedLowAtlas
open A023393M5

def wordBook : Array (List (Fin 8)) := #[[6,0,1,2,3,4,5],[6,0,1,2,3,5,4],[6,0,1,2,4,3,5],[6,0,1,2,4,5,3],[6,0,1,2,5,3,4],[6,0,1,2,5,4,3],[6,0,1,3,2,4,5],[6,0,1,3,2,5,4],[6,0,1,3,4,2,5],[6,0,1,4,2,3,5],[6,0,1,4,2,5,3],[6,0,1,4,3,2,5],[6,0,2,1,3,4,5],[6,0,2,1,3,5,4],[6,0,2,1,4,3,5],[6,0,2,1,4,5,3],[6,0,2,1,5,3,4],[6,0,2,1,5,4,3],[6,0,2,3,4,5,1],[6,0,2,3,5,4,1],[6,0,2,4,3,5,1],[6,0,2,4,5,3,1],[6,0,2,5,3,4,1],[6,0,2,5,4,3,1],[6,0,3,1,2,4,5],[6,0,3,1,2,5,4],[6,0,3,1,4,2,5],[6,0,3,2,4,5,1],[6,0,3,2,5,4,1],[6,0,3,4,2,5,1],[6,0,4,1,2,3,5],[6,0,4,1,2,5,3],[6,0,4,1,3,2,5],[6,0,4,2,3,5,1],[6,0,4,2,5,3,1],[6,0,4,3,2,5,1],[6,1,0,2,3,4,5],[6,1,0,2,3,5,4],[6,1,0,2,4,3,5],[6,1,0,2,4,5,3],[6,1,0,2,5,3,4],[6,1,0,2,5,4,3],[6,1,0,3,2,4,5],[6,1,0,3,2,5,4],[6,1,0,3,4,2,5],[6,1,0,4,2,3,5],[6,1,0,4,2,5,3],[6,1,0,4,3,2,5],[6,1,2,3,4,5,0],[6,1,2,3,5,4,0],[6,1,2,4,3,5,0],[6,1,2,4,5,3,0],[6,1,2,5,3,4,0],[6,1,2,5,4,3,0],[6,1,3,2,4,5,0],[6,1,3,2,5,4,0],[6,1,3,4,2,5,0],[6,1,4,2,3,5,0],[6,1,4,2,5,3,0],[6,1,4,3,2,5,0],[6,2,0,1,3,4,5],[6,2,0,1,3,5,4],[6,2,0,1,4,3,5],[6,2,0,1,4,5,3],[6,2,0,1,5,3,4],[6,2,0,1,5,4,3],[6,2,0,3,1,4,5],[6,2,0,3,1,5,4],[6,2,0,4,1,3,5],[6,2,0,4,1,5,3],[6,2,0,5,1,3,4],[6,2,0,5,1,4,3],[6,2,1,0,3,4,5],[6,2,1,0,3,5,4],[6,2,1,0,4,3,5],[6,2,1,0,4,5,3],[6,2,1,0,5,3,4],[6,2,1,0,5,4,3],[6,2,1,3,0,4,5],[6,2,1,3,0,5,4],[6,2,1,4,0,3,5],[6,2,1,4,0,5,3],[6,2,1,5,0,3,4],[6,2,1,5,0,4,3],[6,2,3,0,1,4,5],[6,2,3,0,1,5,4],[6,2,3,0,4,1,5],[6,2,3,0,5,1,4],[6,2,3,1,0,4,5],[6,2,3,1,0,5,4],[6,2,3,1,4,0,5],[6,2,3,1,5,0,4],[6,2,3,4,0,1,5],[6,2,3,4,1,0,5],[6,2,3,4,1,5,0],[6,2,3,4,5,0,1],[6,2,3,4,5,1,0],[6,2,3,5,0,1,4],[6,2,3,5,1,0,4],[6,2,3,5,1,4,0],[6,2,3,5,4,0,1],[6,2,3,5,4,1,0],[6,2,4,0,1,3,5],[6,2,4,0,1,5,3],[6,2,4,0,3,1,5],[6,2,4,0,5,1,3],[6,2,4,1,0,3,5],[6,2,4,1,0,5,3],[6,2,4,1,3,0,5],[6,2,4,1,5,0,3],[6,2,4,3,0,1,5],[6,2,4,3,1,0,5],[6,2,4,3,1,5,0],[6,2,4,3,5,0,1],[6,2,4,3,5,1,0],[6,2,4,5,0,1,3],[6,2,4,5,1,0,3],[6,2,4,5,1,3,0],[6,2,4,5,3,0,1],[6,2,4,5,3,1,0],[6,2,5,0,1,3,4],[6,2,5,0,1,4,3],[6,2,5,0,3,1,4],[6,2,5,0,4,1,3],[6,2,5,1,0,3,4],[6,2,5,1,0,4,3],[6,2,5,1,3,0,4],[6,2,5,1,4,0,3],[6,2,5,3,0,1,4],[6,2,5,3,1,0,4],[6,2,5,3,1,4,0],[6,2,5,3,4,0,1],[6,2,5,3,4,1,0],[6,2,5,4,0,1,3],[6,2,5,4,1,0,3],[6,2,5,4,1,3,0],[6,2,5,4,3,0,1],[6,2,5,4,3,1,0],[6,3,0,1,2,4,5],[6,3,0,1,2,5,4],[6,3,0,1,4,2,5],[6,3,0,2,1,4,5],[6,3,0,2,1,5,4],[6,3,0,4,1,2,5],[6,3,1,0,2,4,5],[6,3,1,0,2,5,4],[6,3,1,0,4,2,5],[6,3,1,2,0,4,5],[6,3,1,2,0,5,4],[6,3,1,4,0,2,5],[6,3,2,0,1,4,5],[6,3,2,0,1,5,4],[6,3,2,0,4,1,5],[6,3,2,0,5,1,4],[6,3,2,1,0,4,5],[6,3,2,1,0,5,4],[6,3,2,1,4,0,5],[6,3,2,1,5,0,4],[6,3,2,4,0,1,5],[6,3,2,4,1,0,5],[6,3,2,4,1,5,0],[6,3,2,4,5,0,1],[6,3,2,4,5,1,0],[6,3,2,5,0,1,4],[6,3,2,5,1,0,4],[6,3,2,5,1,4,0],[6,3,2,5,4,0,1],[6,3,2,5,4,1,0],[6,3,4,0,1,2,5],[6,3,4,0,2,1,5],[6,3,4,1,0,2,5],[6,3,4,1,2,0,5],[6,3,4,2,0,1,5],[6,3,4,2,1,0,5],[6,3,4,2,1,5,0],[6,3,4,2,5,0,1],[6,3,4,2,5,1,0],[6,4,0,1,2,3,5],[6,4,0,1,2,5,3],[6,4,0,1,3,2,5],[6,4,0,2,1,3,5],[6,4,0,2,1,5,3],[6,4,0,3,1,2,5],[6,4,1,0,2,3,5],[6,4,1,0,2,5,3],[6,4,1,0,3,2,5],[6,4,1,2,0,3,5],[6,4,1,2,0,5,3],[6,4,1,3,0,2,5],[6,4,2,0,1,3,5],[6,4,2,0,1,5,3],[6,4,2,0,3,1,5],[6,4,2,0,5,1,3],[6,4,2,1,0,3,5],[6,4,2,1,0,5,3],[6,4,2,1,3,0,5],[6,4,2,1,5,0,3],[6,4,2,3,0,1,5],[6,4,2,3,1,0,5],[6,4,2,3,1,5,0],[6,4,2,3,5,0,1],[6,4,2,3,5,1,0],[6,4,2,5,0,1,3],[6,4,2,5,1,0,3],[6,4,2,5,1,3,0],[6,4,2,5,3,0,1],[6,4,2,5,3,1,0],[6,4,3,0,1,2,5],[6,4,3,0,2,1,5],[6,4,3,1,0,2,5],[6,4,3,1,2,0,5],[6,4,3,2,0,1,5],[6,4,3,2,1,0,5],[6,4,3,2,1,5,0],[6,4,3,2,5,0,1],[6,4,3,2,5,1,0]]
def lowBoxes : Array (Array (Array Nat)) := #[#[#[1000,1414,2193,2635,2828,3113,3740,5013],#[1000,1414,2193,2635,2828,3113,3740,5013],#[1480,1480,2193,2635,2828,3113,3740,5013]],#[#[1000,1414,2193,2635,2828,3113,3785,5013],#[1000,1414,2193,2635,2828,3113,3785,5013],#[1480,1480,2193,2635,2828,3113,3785,5013]],#[#[1000,1414,2193,2635,2828,3113,3793,5013],#[1000,1414,2193,2635,2828,3113,3793,5013],#[1480,1480,2193,2635,2828,3113,3793,5013]]]
def highBoxes : Array (Array (Array Nat)) := #[#[#[1960,1960,3034,3107,3195,3195,3785,5013],#[1480,1960,3034,3107,3195,3195,3785,5013],#[1960,1960,3034,3107,3195,3195,3785,5013]],#[#[1960,1960,3031,3090,3183,3183,3793,5013],#[1480,1960,3031,3090,3183,3183,3793,5013],#[1960,1960,3031,3090,3183,3183,3793,5013]],#[#[1960,1960,3030,3087,3181,3181,3796,5013],#[1480,1960,3030,3087,3181,3181,3796,5013],#[1960,1960,3030,3087,3181,3181,3796,5013]]]
def masks : Array (Array (Array Nat)) := #[#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,127,127,127,127,127,127,127,127,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,111,126,95,127,127,126,0,127,127,111,95,127,127,95,63,127,127,127,111,63,127,127,127,126,95,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,111,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,111,95,127,127,95,127,127,127,127,111,127,127,127,126,127,126,127,127,95,127,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,63,127,63,127,127,127,127,63,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,127,126,126,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,126,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,126,127,126,127,127,95,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,63,127,63,127,127,127,127,63,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,127,126,126,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,126,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,126,127,126,127,127,95,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def trig : TickTable := .node ⟨1960,3785,95977⟩ (.node ⟨1414,3796,0⟩ (.node ⟨1000,3796,0⟩ (.node ⟨1000,3107,0⟩ (.node ⟨1000,3034,0⟩ (.node ⟨1000,3030,0⟩ (.node ⟨1000,1960,431035⟩ (.empty) (.empty)) (.node ⟨1000,3031,0⟩ (.empty) (.empty))) (.node ⟨1000,3090,0⟩ (.node ⟨1000,3087,0⟩ (.empty) (.empty)) (.empty))) (.node ⟨1000,3195,0⟩ (.node ⟨1000,3183,0⟩ (.node ⟨1000,3181,0⟩ (.empty) (.empty)) (.empty)) (.node ⟨1000,3793,0⟩ (.node ⟨1000,3785,0⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1414,3107,163492⟩ (.node ⟨1414,3034,182744⟩ (.node ⟨1414,3031,183500⟩ (.node ⟨1414,3030,183751⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,3090,168138⟩ (.node ⟨1414,3087,168947⟩ (.empty) (.empty)) (.empty))) (.node ⟨1414,3195,137337⟩ (.node ⟨1414,3183,141153⟩ (.node ⟨1414,3181,141780⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,3793,0⟩ (.node ⟨1414,3785,0⟩ (.empty) (.empty)) (.empty))))) (.node ⟨1480,3793,0⟩ (.node ⟨1480,3090,178961⟩ (.node ⟨1480,3031,192697⟩ (.node ⟨1480,3030,192923⟩ (.node ⟨1480,1960,386058⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,3087,179680⟩ (.node ⟨1480,3034,192018⟩ (.empty) (.empty)) (.empty))) (.node ⟨1480,3183,155336⟩ (.node ⟨1480,3181,155876⟩ (.node ⟨1480,3107,174843⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,3785,0⟩ (.node ⟨1480,3195,152062⟩ (.empty) (.empty)) (.empty)))) (.node ⟨1960,3087,218046⟩ (.node ⟨1960,3030,225382⟩ (.node ⟨1960,1960,340844⟩ (.node ⟨1480,3796,0⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,3034,224874⟩ (.node ⟨1960,3031,225255⟩ (.empty) (.empty)) (.empty))) (.node ⟨1960,3181,205480⟩ (.node ⟨1960,3107,215423⟩ (.node ⟨1960,3090,217654⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,3195,203553⟩ (.node ⟨1960,3183,205206⟩ (.empty) (.empty)) (.empty)))))) (.node ⟨3030,3087,211966⟩ (.node ⟨2635,3181,215637⟩ (.node ⟨2193,3181,213552⟩ (.node ⟨2193,3087,223429⟩ (.node ⟨1960,3796,92888⟩ (.node ⟨1960,3793,93740⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,3107,221363⟩ (.node ⟨2193,3090,223120⟩ (.empty) (.empty)) (.empty))) (.node ⟨2193,3785,134754⟩ (.node ⟨2193,3195,212043⟩ (.node ⟨2193,3183,213337⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,3796,132909⟩ (.node ⟨2193,3793,133414⟩ (.empty) (.empty)) (.empty)))) (.node ⟨2828,3181,212867⟩ (.node ⟨2635,3785,166829⟩ (.node ⟨2635,3195,214677⟩ (.node ⟨2635,3183,215501⟩ (.empty) (.empty)) (.empty)) (.node ⟨2635,3796,165771⟩ (.node ⟨2635,3793,166060⟩ (.empty) (.empty)) (.empty))) (.node ⟨2828,3785,172982⟩ (.node ⟨2828,3195,212094⟩ (.node ⟨2828,3183,212757⟩ (.empty) (.empty)) (.empty)) (.node ⟨2828,3796,172116⟩ (.node ⟨2828,3793,172353⟩ (.empty) (.empty)) (.empty))))) (.node ⟨3090,3793,176335⟩ (.node ⟨3034,3107,211055⟩ (.node ⟨3031,3090,211816⟩ (.node ⟨3030,3796,175618⟩ (.node ⟨3030,3181,208161⟩ (.empty) (.empty)) (.empty)) (.node ⟨3031,3793,175821⟩ (.node ⟨3031,3183,208050⟩ (.empty) (.empty)) (.empty))) (.node ⟨3087,3181,206535⟩ (.node ⟨3034,3785,176361⟩ (.node ⟨3034,3195,207462⟩ (.empty) (.empty)) (.empty)) (.node ⟨3090,3183,206369⟩ (.node ⟨3087,3796,176133⟩ (.empty) (.empty)) (.empty)))) (.node ⟨3181,3181,203583⟩ (.node ⟨3113,3785,176950⟩ (.node ⟨3107,3785,176917⟩ (.node ⟨3107,3195,205406⟩ (.empty) (.empty)) (.empty)) (.node ⟨3113,3796,176305⟩ (.node ⟨3113,3793,176481⟩ (.empty) (.empty)) (.empty))) (.node ⟨3183,3793,176750⟩ (.node ⟨3183,3183,203451⟩ (.node ⟨3181,3796,176582⟩ (.empty) (.empty)) (.empty)) (.node ⟨3195,3785,177199⟩ (.node ⟨3195,3195,202660⟩ (.empty) (.empty)) (.empty))))))
end A023393PackedLowAtlas

namespace A023393PackedLowAtlas

def forbiddenAddr : Array (Array (Array (Array Nat))) := #[#[#[#[0,36],#[12,12],#[216,216],#[216,216],#[18,18]],#[#[216,216],#[60,72],#[66,66],#[216,216],#[216,216]],#[#[216,216],#[78,78],#[84,88],#[86,86],#[216,216]],#[#[216,216],#[216,216],#[90,90],#[92,93],#[216,216]],#[#[48,48],#[216,216],#[216,216],#[94,94],#[95,96]]],#[#[#[0,36],#[12,12],#[216,216],#[216,216],#[18,18]],#[#[216,216],#[60,72],#[66,66],#[216,216],#[216,216]],#[#[216,216],#[78,78],#[84,88],#[86,86],#[216,216]],#[#[216,216],#[216,216],#[90,90],#[92,93],#[216,216]],#[#[48,48],#[216,216],#[216,216],#[94,94],#[95,96]]],#[#[#[1,37],#[13,13],#[216,216],#[216,216],#[19,19]],#[#[216,216],#[61,73],#[67,67],#[216,216],#[216,216]],#[#[216,216],#[79,79],#[85,89],#[87,87],#[216,216]],#[#[216,216],#[216,216],#[91,91],#[97,98],#[216,216]],#[#[49,49],#[216,216],#[216,216],#[99,99],#[100,101]]],#[#[#[2,38],#[14,14],#[216,216],#[216,216],#[20,20]],#[#[216,216],#[62,74],#[68,68],#[216,216],#[216,216]],#[#[216,216],#[80,80],#[102,106],#[104,104],#[216,216]],#[#[216,216],#[216,216],#[108,108],#[110,111],#[216,216]],#[#[50,50],#[216,216],#[216,216],#[112,112],#[113,114]]],#[#[#[2,38],#[14,14],#[216,216],#[216,216],#[20,20]],#[#[216,216],#[62,74],#[68,68],#[216,216],#[216,216]],#[#[216,216],#[80,80],#[102,106],#[104,104],#[216,216]],#[#[216,216],#[216,216],#[108,108],#[110,111],#[216,216]],#[#[50,50],#[216,216],#[216,216],#[112,112],#[113,114]]],#[#[#[3,39],#[15,15],#[216,216],#[216,216],#[21,21]],#[#[216,216],#[63,75],#[69,69],#[216,216],#[216,216]],#[#[216,216],#[81,81],#[103,107],#[105,105],#[216,216]],#[#[216,216],#[216,216],#[109,109],#[115,116],#[216,216]],#[#[51,51],#[216,216],#[216,216],#[117,117],#[118,119]]],#[#[#[4,40],#[16,16],#[216,216],#[216,216],#[22,22]],#[#[216,216],#[64,76],#[70,70],#[216,216],#[216,216]],#[#[216,216],#[82,82],#[120,124],#[122,122],#[216,216]],#[#[216,216],#[216,216],#[126,126],#[128,129],#[216,216]],#[#[52,52],#[216,216],#[216,216],#[130,130],#[131,132]]],#[#[#[5,41],#[17,17],#[216,216],#[216,216],#[23,23]],#[#[216,216],#[65,77],#[71,71],#[216,216],#[216,216]],#[#[216,216],#[83,83],#[121,125],#[123,123],#[216,216]],#[#[216,216],#[216,216],#[127,127],#[133,134],#[216,216]],#[#[53,53],#[216,216],#[216,216],#[135,135],#[136,137]]],#[#[#[6,42],#[24,24],#[216,216],#[216,216],#[27,27]],#[#[216,216],#[138,144],#[141,141],#[216,216],#[216,216]],#[#[216,216],#[147,147],#[150,154],#[152,152],#[216,216]],#[#[216,216],#[216,216],#[156,156],#[158,159],#[216,216]],#[#[54,54],#[216,216],#[216,216],#[160,160],#[161,162]]],#[#[#[6,42],#[24,24],#[216,216],#[216,216],#[27,27]],#[#[216,216],#[138,144],#[141,141],#[216,216],#[216,216]],#[#[216,216],#[147,147],#[150,154],#[152,152],#[216,216]],#[#[216,216],#[216,216],#[156,156],#[158,159],#[216,216]],#[#[54,54],#[216,216],#[216,216],#[160,160],#[161,162]]],#[#[#[7,43],#[25,25],#[216,216],#[216,216],#[28,28]],#[#[216,216],#[139,145],#[142,142],#[216,216],#[216,216]],#[#[216,216],#[148,148],#[151,155],#[153,153],#[216,216]],#[#[216,216],#[216,216],#[157,157],#[163,164],#[216,216]],#[#[55,55],#[216,216],#[216,216],#[165,165],#[166,167]]],#[#[#[8,44],#[26,26],#[216,216],#[216,216],#[29,29]],#[#[216,216],#[140,146],#[143,143],#[216,216],#[216,216]],#[#[216,216],#[149,149],#[168,170],#[169,169],#[216,216]],#[#[216,216],#[216,216],#[171,171],#[172,173],#[216,216]],#[#[56,56],#[216,216],#[216,216],#[174,174],#[175,176]]],#[#[#[8,44],#[26,26],#[216,216],#[216,216],#[29,29]],#[#[216,216],#[140,146],#[143,143],#[216,216],#[216,216]],#[#[216,216],#[149,149],#[168,170],#[169,169],#[216,216]],#[#[216,216],#[216,216],#[171,171],#[172,173],#[216,216]],#[#[56,56],#[216,216],#[216,216],#[174,174],#[175,176]]],#[#[#[9,45],#[30,30],#[216,216],#[216,216],#[33,33]],#[#[216,216],#[177,183],#[180,180],#[216,216],#[216,216]],#[#[216,216],#[186,186],#[189,193],#[191,191],#[216,216]],#[#[216,216],#[216,216],#[195,195],#[197,198],#[216,216]],#[#[57,57],#[216,216],#[216,216],#[199,199],#[200,201]]],#[#[#[9,45],#[30,30],#[216,216],#[216,216],#[33,33]],#[#[216,216],#[177,183],#[180,180],#[216,216],#[216,216]],#[#[216,216],#[186,186],#[189,193],#[191,191],#[216,216]],#[#[216,216],#[216,216],#[195,195],#[197,198],#[216,216]],#[#[57,57],#[216,216],#[216,216],#[199,199],#[200,201]]],#[#[#[10,46],#[31,31],#[216,216],#[216,216],#[34,34]],#[#[216,216],#[178,184],#[181,181],#[216,216],#[216,216]],#[#[216,216],#[187,187],#[190,194],#[192,192],#[216,216]],#[#[216,216],#[216,216],#[196,196],#[202,203],#[216,216]],#[#[58,58],#[216,216],#[216,216],#[204,204],#[205,206]]],#[#[#[11,47],#[32,32],#[216,216],#[216,216],#[35,35]],#[#[216,216],#[179,185],#[182,182],#[216,216],#[216,216]],#[#[216,216],#[188,188],#[207,209],#[208,208],#[216,216]],#[#[216,216],#[216,216],#[210,210],#[211,212],#[216,216]],#[#[59,59],#[216,216],#[216,216],#[213,213],#[214,215]]],#[#[#[11,47],#[32,32],#[216,216],#[216,216],#[35,35]],#[#[216,216],#[179,185],#[182,182],#[216,216],#[216,216]],#[#[216,216],#[188,188],#[207,209],#[208,208],#[216,216]],#[#[216,216],#[216,216],#[210,210],#[211,212],#[216,216]],#[#[59,59],#[216,216],#[216,216],#[213,213],#[214,215]]]]
end A023393PackedLowAtlas


namespace A023393PackedLowAtlas
open A023393SortedAtlas

def ray (a : Nat) : Fin 8 := ⟨a%8,Nat.mod_lt _ (by decide)⟩

def physicalWord (shape a b : Nat) (flip : Bool) : List (Fin 8) :=
  let labels := (shapeAtlas[shape]?.getD ([],[])).1
  let low : List (Fin 8) := if flip then [1,0] else [0,1]
  labels.zipIdx.flatMap (fun (v,j) => ray v ::
    low.filter (fun l => decide (j=(if l=0 then a else b))))

def addrOf (s a b : Nat) (flip : Bool) : Nat :=
  let P := forbiddenAddr[s]?.getD #[]
  let Q := P[a]?.getD #[]
  let R := Q[b]?.getD #[]
  R[(if flip then 1 else 0)]?.getD 216

def checkChoice (s a b : Nat) (flip : Bool) : Bool :=
  if (a,b)∈lowAtlas then true else
    let i := addrOf s a b flip
    decide (i<wordBook.size ∧ wordBook[i]?.getD []=physicalWord s a b flip)

def checkShape (s : Nat) : Bool :=
  (List.range 5).all (fun a => (List.range 5).all (fun b =>
    checkChoice s a b false && checkChoice s a b true))

theorem address_shape_0 : checkShape 0=true := by decide +kernel
theorem address_shape_1 : checkShape 1=true := by decide +kernel
theorem address_shape_2 : checkShape 2=true := by decide +kernel
theorem address_shape_3 : checkShape 3=true := by decide +kernel
theorem address_shape_4 : checkShape 4=true := by decide +kernel
theorem address_shape_5 : checkShape 5=true := by decide +kernel
theorem address_shape_6 : checkShape 6=true := by decide +kernel
theorem address_shape_7 : checkShape 7=true := by decide +kernel
theorem address_shape_8 : checkShape 8=true := by decide +kernel
theorem address_shape_9 : checkShape 9=true := by decide +kernel
theorem address_shape_10 : checkShape 10=true := by decide +kernel
theorem address_shape_11 : checkShape 11=true := by decide +kernel
theorem address_shape_12 : checkShape 12=true := by decide +kernel
theorem address_shape_13 : checkShape 13=true := by decide +kernel
theorem address_shape_14 : checkShape 14=true := by decide +kernel
theorem address_shape_15 : checkShape 15=true := by decide +kernel
theorem address_shape_16 : checkShape 16=true := by decide +kernel
theorem address_shape_17 : checkShape 17=true := by decide +kernel

theorem checkAllShapes : (List.range 18).all checkShape=true := by
  have E : List.range 18=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] := by decide +kernel
  rw [E]
  simp only [List.all_cons,List.all_nil,address_shape_0,address_shape_1,address_shape_2,address_shape_3,address_shape_4,address_shape_5,address_shape_6,address_shape_7,address_shape_8,address_shape_9,address_shape_10,address_shape_11,address_shape_12,address_shape_13,address_shape_14,address_shape_15,address_shape_16,address_shape_17,Bool.and_self]

theorem address_sound {s a b : Nat} (hs : s<18) (ha : a<5) (hb : b<5)
    (flip : Bool) (h : (a,b)∉lowAtlas) :
    addrOf s a b flip<wordBook.size ∧
      wordBook[addrOf s a b flip]?.getD []=physicalWord s a b flip := by
  have A := (List.all_eq_true.mp checkAllShapes) s (List.mem_range.mpr hs)
  have B := (List.all_eq_true.mp A) a (List.mem_range.mpr ha)
  have C := (List.all_eq_true.mp B) b (List.mem_range.mpr hb)
  have F : checkChoice s a b flip=true := by
    cases flip
    · exact (Bool.and_eq_true_iff.mp C).1
    · exact (Bool.and_eq_true_iff.mp C).2
  exact of_decide_eq_true (by simpa only [checkChoice,if_neg h] using F)

#print axioms address_sound
end A023393PackedLowAtlas


namespace A023393PackedLowAtlas
theorem word_book_good : wordBook.toList.all (fun w => decide (w.Nodup ∧ w.length=7))=true :=
  by decide +kernel
end A023393PackedLowAtlas


namespace A023393CertifiedHighAngles
noncomputable section
def tick (k : Int) : ℝ := (k:ℝ)*(Real.pi/1000000)
end
end A023393CertifiedHighAngles
namespace A023393HighestChartCosts
open A023393CertifiedHighAngles
noncomputable section
def pair (a b : Nat) : Nat := 8*min a b+max a b
def turn (b : Bool) : Int := if b then 1000000 else 0
structure Low (b g : Nat→Nat) (w t u : Nat→ℝ) : Prop where
  fromHigh : ∀ i a, i < 5 → a < 2 →
    w (pair (b i) a) ≤ u a-t i+tick (turn (decide (g a< i)))
  toHigh : ∀ j c, j < 5 → c < 2 →
    w (pair c (b j)) ≤ t j-u c+tick (turn (decide (j≤ g c)))
  inside : ∀ a c, a<2 → c<2 → a≠ c →
    w (pair a c) ≤ u c-u a+tick (turn (decide (g c< g a)))


end
end A023393HighestChartCosts

namespace A023393PhysicalLowPlacement
noncomputable section

structure Gap (t : Fin 5→ℝ) (u : ℝ) (g : Fin 5) : Prop where
  before : ∀ i,i≤ g → t i≤ u
  after : ∀ i,g< i → u< t i

/-- A point goes after the last high phase not exceeding it. Equality
at a high phase is permitted, and cannot create a missing case. -/
theorem exists_gap (t : Fin 5→ℝ) (hm : Monotone t) (u : ℝ) (h0 : t 0≤ u) :
    ∃ g,Gap t u g := by
  classical
  let D := (Finset.univ : Finset (Fin 5)).filter (fun i => t i≤ u)
  have n : D.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩⟩
  let g := D.max' n
  have gD : g∈D := Finset.max'_mem D n
  have gu : t g≤ u := (Finset.mem_filter.mp gD).2
  refine ⟨g,⟨fun i hi => (hm hi).trans gu,?_⟩⟩
  intro i hi
  by_contra! H
  have iD : i∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
  exact (not_le_of_gt hi) (Finset.le_max' D i iD)

def lowOrder (flip : Bool) : List (Fin 8) := if flip then [1,0] else [0,1]

def block (b : Fin 5→Fin 8) (g0 g1 : Fin 5) (flip : Bool) (i : Fin 5) : List (Fin 8) :=
  b i::(lowOrder flip).filter (fun j => decide (i=(if j=0 then g0 else g1)))

theorem lowOrder_chronological (θ : Fin 8→ℝ) (flip : Bool)
    (h : if flip then θ 1≤ θ 0 else θ 0≤ θ 1) :
    (lowOrder flip).Pairwise (fun i j => θ i≤ θ j) := by
  cases flip
  · simpa [lowOrder] using h
  · simpa [lowOrder] using h

theorem block_member {b : Fin 5→Fin 8} {g0 g1 : Fin 5} {flip : Bool} {i : Fin 5}
    {x : Fin 8} (X : x∈block b g0 g1 flip i) :
    x=b i ∨ (x=0 ∧ i=g0) ∨ (x=1 ∧ i=g1) := by
  rcases List.mem_cons.mp X with E | E
  · exact Or.inl E
  · have HH := List.mem_filter.mp E
    have H0 : x=0 ∨ x=1 := by
      cases flip
      · simpa [lowOrder] using HH.1
      · have S : x=1 ∨ x=0 := by simpa [lowOrder] using HH.1
        exact S.symm
    rcases H0 with rfl|rfl
    · exact Or.inr (Or.inl ⟨rfl,by simpa using of_decide_eq_true HH.2⟩)
    · exact Or.inr (Or.inr ⟨rfl,by simpa using of_decide_eq_true HH.2⟩)

theorem chronological_blocks {θ : Fin 8→ℝ} {b : Fin 5→Fin 8} {g0 g1 : Fin 5}
    (flip : Bool) (hm : Monotone (θ ∘ b)) (G0 : Gap (θ ∘ b) (θ 0) g0)
    (G1 : Gap (θ ∘ b) (θ 1) g1)
    (hl : if flip then θ 1≤ θ 0 else θ 0≤ θ 1) :
    ((List.finRange 5).flatMap (block b g0 g1 flip)).Pairwise (fun i j => θ i≤ θ j) := by
  have lower (i : Fin 5) (x : Fin 8) (hx : x∈block b g0 g1 flip i) : θ (b i)≤ θ x := by
    rcases block_member hx with rfl | ⟨rfl,hi⟩ | ⟨rfl,hi⟩
    · exact le_rfl
    · exact G0.before i hi.le
    · exact G1.before i hi.le
  have beyond (i j : Fin 5) (hij : i<j) (x : Fin 8) (hx : x∈block b g0 g1 flip i) :
      θ x≤ θ (b j) := by
    rcases block_member hx with rfl | ⟨rfl,hi⟩ | ⟨rfl,hi⟩
    · exact hm hij.le
    · exact (G0.after j (by simpa only [←hi] using hij)).le
    · exact (G1.after j (by simpa only [←hi] using hij)).le
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_cons.mpr
    refine ⟨fun x hx => lower i x (List.mem_cons_of_mem _ hx),?_⟩
    exact List.Pairwise.sublist List.filter_sublist (lowOrder_chronological θ flip hl)
  · exact (List.pairwise_lt_finRange 5).imp (fun h x hx y hy =>
      (beyond _ _ h x hx).trans (lower _ y hy))

#print axioms exists_gap
#print axioms chronological_blocks
end
end A023393PhysicalLowPlacement


namespace A023393PackedLowAtlas
open A023393SortedAtlas A023393PhysicalLowPlacement
noncomputable section

def chartLabels (s : Nat) : List Nat := (shapeAtlas[s]?.getD ([],[])).1

def chartRay (s : Nat) (i : Fin 5) : Fin 8 :=
  ray ((chartLabels s)[i.val]?.getD 0)

private theorem five_labels : ∀ s : Fin 18,(chartLabels s.val).length=5 := by decide +kernel

private theorem zip_idx_five (A : List Nat) (L : A.length=5) :
    A.zipIdx=(List.finRange 5).map (fun i : Fin 5 => (A[i.val]?.getD 0,i.val)) := by
  apply List.ext_getElem
  · simp [L]
  · intro i hi hj
    have P : i<A.length := by simpa only [List.length_zipIdx] using hi
    simp [List.getElem_zipIdx]; simp only [getElem?_pos A i P,Option.getD_some]

theorem physicalWord_eq_blocks (s : Fin 18) (a b : Fin 5) (f : Bool) :
    physicalWord s.val a.val b.val f=
      (List.finRange 5).flatMap (block (chartRay s.val) a b f) := by
  have E : (chartLabels s.val).zipIdx=(List.finRange 5).map
        (fun i : Fin 5 => ((chartLabels s.val)[i.val]?.getD 0,i.val)) :=
    zip_idx_five (chartLabels s.val) (five_labels s)
  have D (i : Fin 5) (j : Fin 8) :
      decide (i.val=(if j=0 then a.val else b.val)) =
      decide (i=(if j=0 then a else b)) := by
    by_cases J : j=0
    · simp [J,Fin.ext_iff]
    · simp [J,Fin.ext_iff]
  unfold physicalWord
  change (chartLabels s.val).zipIdx.flatMap (fun (v,j) => ray v ::
    (lowOrder f).filter (fun l => decide (j=(if l=0 then a.val else b.val)))) = _
  rw [E,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  change ray ((chartLabels s.val)[i.val]?.getD 0) ::
      (lowOrder f).filter (fun l => decide (i.val = (if l = 0 then a.val else b.val))) =
    ray ((chartLabels s.val)[i.val]?.getD 0) ::
      (lowOrder f).filter (fun l => decide (i = (if l = 0 then a else b)))
  simp only [D]

theorem indexed_physical_word_nodup (s : Fin 18) (a b : Fin 5) (f : Bool)
    (bad : (a.val,b.val)∉lowAtlas) : (physicalWord s.val a.val b.val f).Nodup := by
  obtain ⟨I,E⟩ := address_sound s.isLt a.isLt b.isLt f bad
  have R : wordBook[addrOf s.val a.val b.val f]?.getD []∈wordBook.toList := by
    simpa only [Array.getElem?_eq_getElem I,Option.getD_some] using Array.getElem_mem_toList I
  have H := (List.all_eq_true.mp word_book_good) _ R
  have H0 : (wordBook[addrOf s.val a.val b.val f]?.getD []).Nodup ∧
      (wordBook[addrOf s.val a.val b.val f]?.getD []).length=7 := of_decide_eq_true H
  simpa only [E] using H0.1

/-- Given the actual once-sorted high rays, the two low rays have some
valid gap placement. The finite proof is used only after constructing
their true chronological order. -/
theorem allowed_real_low_gaps (s : Fin 18) (θ : Fin 8→ℝ)
    (sorted : Monotone (θ ∘ chartRay s.val))
    (anchor0 : θ (chartRay s.val 0)≤ θ 0)
    (anchor1 : θ (chartRay s.val 0)≤ θ 1)
    (excludes : ∀ a b : Fin 5,∀ f : Bool,
      (a.val,b.val)∉lowAtlas →
      (physicalWord s.val a.val b.val f).Nodup →
      (physicalWord s.val a.val b.val f).Pairwise (fun i j => θ i≤ θ j) → False) :
    ∃ a b : Fin 5,(a.val,b.val)∈lowAtlas ∧
      Gap (θ ∘ chartRay s.val) (θ 0) a ∧ Gap (θ ∘ chartRay s.val) (θ 1) b := by
  obtain ⟨a,A⟩ := exists_gap (θ ∘ chartRay s.val) sorted (θ 0) anchor0
  obtain ⟨b,B⟩ := exists_gap (θ ∘ chartRay s.val) sorted (θ 1) anchor1
  refine ⟨a,b,?_,A,B⟩
  by_contra K
  let f : Bool := decide (θ 1< θ 0)
  have flipOrder : if f then θ 1≤ θ 0 else θ 0≤ θ 1 := by
    by_cases h : θ 1< θ 0
    · simpa [f,h] using h.le
    · simpa [f,h] using (le_of_not_gt h)
  have H := chronological_blocks f sorted A B flipOrder
  rw [←physicalWord_eq_blocks s a b f] at H
  exact excludes a b f K (indexed_physical_word_nodup s a b f K) H

#print axioms physicalWord_eq_blocks
#print axioms indexed_physical_word_nodup
#print axioms allowed_real_low_gaps
end
end A023393PackedLowAtlas


namespace A023393LowChartPhysicalOrder
open A023393HighestChartCosts A023393CertifiedHighAngles
noncomputable section

structure Placement (g : Nat→Nat) (t u : Nat→ℝ) : Prop where
  bounds : ∀ a < 2,g a < 5
  separate : ∀ a c,a < 2 → c < 2 → a ≠ c → g a ≠ g c
  previous : ∀ a i,a < 2 → i < 5 → i ≤ g a → t i ≤ u a
  following : ∀ a i,a < 2 → i < 5 → g a < i → u a ≤ t i

theorem order_of_low_gaps {g : Nat→Nat} {t u : Nat→ℝ} (D : Placement g t u)
    {a c : Nat} (ha : a < 2) (hc : c < 2) (h : g a < g c) : u a ≤ u c :=
  (D.following a (g c) ha (D.bounds c hc) h).trans
    (D.previous c (g c) hc (D.bounds c hc) le_rfl)

/-- This is the real chronology behind the three direction flags in
an admissible low-ray detour. In particular different low gaps
guarantee the correct direction for the low-to-low chord. -/
theorem chart_low {b g : Nat→Nat} {w t u : Nat→ℝ} (D : Placement g t u)
    (HL : ∀ i a,i < 5 → a < 2 → ∀ f : Bool,
      (if f then u a ≤ t i else t i ≤ u a) →
      w (pair (b i) a) ≤ u a-t i+tick (turn f))
    (LH : ∀ j c,j < 5 → c < 2 → ∀ f : Bool,
      (if f then t j ≤ u c else u c ≤ t j) →
      w (pair c (b j)) ≤ t j-u c+tick (turn f))
    (LL : ∀ a c,a < 2 → c < 2 → a ≠ c → ∀ f : Bool,
      (if f then u c ≤ u a else u a ≤ u c) →
      w (pair a c) ≤ u c-u a+tick (turn f)) : Low b g w t u := by
  refine ⟨?_,?_,?_⟩
  · intro i a hi ha
    apply HL i a hi ha (decide (g a < i))
    by_cases H : g a < i
    · simpa [H] using D.following a i ha hi H
    · simpa [H] using D.previous a i ha hi (Nat.le_of_not_gt H)
  · intro j c hj hc
    apply LH j c hj hc (decide (j ≤ g c))
    by_cases H : j ≤ g c
    · simpa [H] using D.previous c j hc hj H
    · simpa [H] using D.following c j hc hj (Nat.lt_of_not_ge H)
  · intro a c ha hc hn
    apply LL a c ha hc hn (decide (g c < g a))
    by_cases H : g c < g a
    · simpa [H] using order_of_low_gaps D hc ha H
    · have W : g a < g c := lt_of_le_of_ne (Nat.le_of_not_gt H) (D.separate a c ha hc hn)
      simpa [H] using order_of_low_gaps D ha hc W

#print axioms order_of_low_gaps
#print axioms chart_low
end
end A023393LowChartPhysicalOrder
