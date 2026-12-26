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

namespace A023393PackedLowAtlas
open A023393M5

def wordBook : Array (List (Fin 8)) := #[[6,0,1,2,3,4,5],[6,0,1,2,3,5,4],[6,0,1,2,4,3,5],[6,0,1,2,4,5,3],[6,0,1,2,5,3,4],[6,0,1,2,5,4,3],[6,0,1,3,2,4,5],[6,0,1,3,2,5,4],[6,0,1,3,4,2,5],[6,0,1,4,2,3,5],[6,0,1,4,2,5,3],[6,0,1,4,3,2,5],[6,0,2,1,3,4,5],[6,0,2,1,3,5,4],[6,0,2,1,4,3,5],[6,0,2,1,4,5,3],[6,0,2,1,5,3,4],[6,0,2,1,5,4,3],[6,0,2,3,4,5,1],[6,0,2,3,5,4,1],[6,0,2,4,3,5,1],[6,0,2,4,5,3,1],[6,0,2,5,3,4,1],[6,0,2,5,4,3,1],[6,0,3,1,2,4,5],[6,0,3,1,2,5,4],[6,0,3,1,4,2,5],[6,0,3,2,4,5,1],[6,0,3,2,5,4,1],[6,0,3,4,2,5,1],[6,0,4,1,2,3,5],[6,0,4,1,2,5,3],[6,0,4,1,3,2,5],[6,0,4,2,3,5,1],[6,0,4,2,5,3,1],[6,0,4,3,2,5,1],[6,1,0,2,3,4,5],[6,1,0,2,3,5,4],[6,1,0,2,4,3,5],[6,1,0,2,4,5,3],[6,1,0,2,5,3,4],[6,1,0,2,5,4,3],[6,1,0,3,2,4,5],[6,1,0,3,2,5,4],[6,1,0,3,4,2,5],[6,1,0,4,2,3,5],[6,1,0,4,2,5,3],[6,1,0,4,3,2,5],[6,1,2,3,4,5,0],[6,1,2,3,5,4,0],[6,1,2,4,3,5,0],[6,1,2,4,5,3,0],[6,1,2,5,3,4,0],[6,1,2,5,4,3,0],[6,1,3,2,4,5,0],[6,1,3,2,5,4,0],[6,1,3,4,2,5,0],[6,1,4,2,3,5,0],[6,1,4,2,5,3,0],[6,1,4,3,2,5,0],[6,2,0,1,3,4,5],[6,2,0,1,3,5,4],[6,2,0,1,4,3,5],[6,2,0,1,4,5,3],[6,2,0,1,5,3,4],[6,2,0,1,5,4,3],[6,2,0,3,1,4,5],[6,2,0,3,1,5,4],[6,2,0,4,1,3,5],[6,2,0,4,1,5,3],[6,2,0,5,1,3,4],[6,2,0,5,1,4,3],[6,2,1,0,3,4,5],[6,2,1,0,3,5,4],[6,2,1,0,4,3,5],[6,2,1,0,4,5,3],[6,2,1,0,5,3,4],[6,2,1,0,5,4,3],[6,2,1,3,0,4,5],[6,2,1,3,0,5,4],[6,2,1,4,0,3,5],[6,2,1,4,0,5,3],[6,2,1,5,0,3,4],[6,2,1,5,0,4,3],[6,2,3,0,1,4,5],[6,2,3,0,1,5,4],[6,2,3,0,4,1,5],[6,2,3,0,5,1,4],[6,2,3,1,0,4,5],[6,2,3,1,0,5,4],[6,2,3,1,4,0,5],[6,2,3,1,5,0,4],[6,2,3,4,0,1,5],[6,2,3,4,1,0,5],[6,2,3,4,1,5,0],[6,2,3,4,5,0,1],[6,2,3,4,5,1,0],[6,2,3,5,0,1,4],[6,2,3,5,1,0,4],[6,2,3,5,1,4,0],[6,2,3,5,4,0,1],[6,2,3,5,4,1,0],[6,2,4,0,1,3,5],[6,2,4,0,1,5,3],[6,2,4,0,3,1,5],[6,2,4,0,5,1,3],[6,2,4,1,0,3,5],[6,2,4,1,0,5,3],[6,2,4,1,3,0,5],[6,2,4,1,5,0,3],[6,2,4,3,0,1,5],[6,2,4,3,1,0,5],[6,2,4,3,1,5,0],[6,2,4,3,5,0,1],[6,2,4,3,5,1,0],[6,2,4,5,0,1,3],[6,2,4,5,1,0,3],[6,2,4,5,1,3,0],[6,2,4,5,3,0,1],[6,2,4,5,3,1,0],[6,2,5,0,1,3,4],[6,2,5,0,1,4,3],[6,2,5,0,3,1,4],[6,2,5,0,4,1,3],[6,2,5,1,0,3,4],[6,2,5,1,0,4,3],[6,2,5,1,3,0,4],[6,2,5,1,4,0,3],[6,2,5,3,0,1,4],[6,2,5,3,1,0,4],[6,2,5,3,1,4,0],[6,2,5,3,4,0,1],[6,2,5,3,4,1,0],[6,2,5,4,0,1,3],[6,2,5,4,1,0,3],[6,2,5,4,1,3,0],[6,2,5,4,3,0,1],[6,2,5,4,3,1,0],[6,3,0,1,2,4,5],[6,3,0,1,2,5,4],[6,3,0,1,4,2,5],[6,3,0,2,1,4,5],[6,3,0,2,1,5,4],[6,3,0,4,1,2,5],[6,3,1,0,2,4,5],[6,3,1,0,2,5,4],[6,3,1,0,4,2,5],[6,3,1,2,0,4,5],[6,3,1,2,0,5,4],[6,3,1,4,0,2,5],[6,3,2,0,1,4,5],[6,3,2,0,1,5,4],[6,3,2,0,4,1,5],[6,3,2,0,5,1,4],[6,3,2,1,0,4,5],[6,3,2,1,0,5,4],[6,3,2,1,4,0,5],[6,3,2,1,5,0,4],[6,3,2,4,0,1,5],[6,3,2,4,1,0,5],[6,3,2,4,1,5,0],[6,3,2,4,5,0,1],[6,3,2,4,5,1,0],[6,3,2,5,0,1,4],[6,3,2,5,1,0,4],[6,3,2,5,1,4,0],[6,3,2,5,4,0,1],[6,3,2,5,4,1,0],[6,3,4,0,1,2,5],[6,3,4,0,2,1,5],[6,3,4,1,0,2,5],[6,3,4,1,2,0,5],[6,3,4,2,0,1,5],[6,3,4,2,1,0,5],[6,3,4,2,1,5,0],[6,3,4,2,5,0,1],[6,3,4,2,5,1,0],[6,4,0,1,2,3,5],[6,4,0,1,2,5,3],[6,4,0,1,3,2,5],[6,4,0,2,1,3,5],[6,4,0,2,1,5,3],[6,4,0,3,1,2,5],[6,4,1,0,2,3,5],[6,4,1,0,2,5,3],[6,4,1,0,3,2,5],[6,4,1,2,0,3,5],[6,4,1,2,0,5,3],[6,4,1,3,0,2,5],[6,4,2,0,1,3,5],[6,4,2,0,1,5,3],[6,4,2,0,3,1,5],[6,4,2,0,5,1,3],[6,4,2,1,0,3,5],[6,4,2,1,0,5,3],[6,4,2,1,3,0,5],[6,4,2,1,5,0,3],[6,4,2,3,0,1,5],[6,4,2,3,1,0,5],[6,4,2,3,1,5,0],[6,4,2,3,5,0,1],[6,4,2,3,5,1,0],[6,4,2,5,0,1,3],[6,4,2,5,1,0,3],[6,4,2,5,1,3,0],[6,4,2,5,3,0,1],[6,4,2,5,3,1,0],[6,4,3,0,1,2,5],[6,4,3,0,2,1,5],[6,4,3,1,0,2,5],[6,4,3,1,2,0,5],[6,4,3,2,0,1,5],[6,4,3,2,1,0,5],[6,4,3,2,1,5,0],[6,4,3,2,5,0,1],[6,4,3,2,5,1,0]]
def lowBoxes : Array (Array (Array Nat)) := #[#[#[1000,1414,2193,2635,2828,3113,3740,5013],#[1000,1414,2193,2635,2828,3113,3740,5013],#[1480,1480,2193,2635,2828,3113,3740,5013]],#[#[1000,1414,2193,2635,2828,3113,3785,5013],#[1000,1414,2193,2635,2828,3113,3785,5013],#[1480,1480,2193,2635,2828,3113,3785,5013]],#[#[1000,1414,2193,2635,2828,3113,3793,5013],#[1000,1414,2193,2635,2828,3113,3793,5013],#[1480,1480,2193,2635,2828,3113,3793,5013]]]
def highBoxes : Array (Array (Array Nat)) := #[#[#[1960,1960,3034,3107,3195,3195,3785,5013],#[1480,1960,3034,3107,3195,3195,3785,5013],#[1960,1960,3034,3107,3195,3195,3785,5013]],#[#[1960,1960,3031,3090,3183,3183,3793,5013],#[1480,1960,3031,3090,3183,3183,3793,5013],#[1960,1960,3031,3090,3183,3183,3793,5013]],#[#[1960,1960,3030,3087,3181,3181,3796,5013],#[1480,1960,3030,3087,3181,3181,3796,5013],#[1960,1960,3030,3087,3181,3181,3796,5013]]]
def masks : Array (Array (Array Nat)) := #[#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,127,127,127,127,127,127,127,127,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,111,126,95,127,127,126,0,127,127,111,95,127,127,95,63,127,127,127,111,63,127,127,127,126,95,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,111,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,111,95,127,127,95,127,127,127,127,111,127,127,127,126,127,126,127,127,95,127,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,63,127,63,127,127,127,127,63,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,127,126,126,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,126,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,126,127,126,127,127,95,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,63,127,63,127,127,127,127,63,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,127,126,126,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,126,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,126,127,126,127,127,95,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def trig : TickTable := .node ⟨2193,3785,134754⟩ (.node ⟨1480,3195,152062⟩ (.node ⟨1414,3195,137337⟩ (.node ⟨1414,3087,168947⟩ (.node ⟨1414,3031,183500⟩ (.node ⟨1414,3030,183751⟩ (.node ⟨1000,1960,431035⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,3034,182744⟩ (.empty) (.empty))) (.node ⟨1414,3181,141780⟩ (.node ⟨1414,3107,163492⟩ (.node ⟨1414,3090,168138⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,3183,141153⟩ (.empty) (.empty)))) (.node ⟨1480,3087,179680⟩ (.node ⟨1480,3031,192697⟩ (.node ⟨1480,3030,192923⟩ (.node ⟨1480,1960,386058⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,3034,192018⟩ (.empty) (.empty))) (.node ⟨1480,3181,155876⟩ (.node ⟨1480,3107,174843⟩ (.node ⟨1480,3090,178961⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,3183,155336⟩ (.empty) (.empty))))) (.node ⟨1960,3195,203553⟩ (.node ⟨1960,3087,218046⟩ (.node ⟨1960,3031,225255⟩ (.node ⟨1960,3030,225382⟩ (.node ⟨1960,1960,340844⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,3034,224874⟩ (.empty) (.empty))) (.node ⟨1960,3181,205480⟩ (.node ⟨1960,3107,215423⟩ (.node ⟨1960,3090,217654⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,3183,205206⟩ (.empty) (.empty)))) (.node ⟨2193,3090,223120⟩ (.node ⟨1960,3796,92888⟩ (.node ⟨1960,3793,93740⟩ (.node ⟨1960,3785,95977⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,3087,223429⟩ (.empty) (.empty))) (.node ⟨2193,3183,213337⟩ (.node ⟨2193,3181,213552⟩ (.node ⟨2193,3107,221363⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,3195,212043⟩ (.empty) (.empty)))))) (.node ⟨3031,3793,175821⟩ (.node ⟨2828,3183,212757⟩ (.node ⟨2635,3195,214677⟩ (.node ⟨2635,3181,215637⟩ (.node ⟨2193,3796,132909⟩ (.node ⟨2193,3793,133414⟩ (.empty) (.empty)) (.empty)) (.node ⟨2635,3183,215501⟩ (.empty) (.empty))) (.node ⟨2635,3796,165771⟩ (.node ⟨2635,3793,166060⟩ (.node ⟨2635,3785,166829⟩ (.empty) (.empty)) (.empty)) (.node ⟨2828,3181,212867⟩ (.empty) (.empty)))) (.node ⟨3030,3087,211966⟩ (.node ⟨2828,3793,172353⟩ (.node ⟨2828,3785,172982⟩ (.node ⟨2828,3195,212094⟩ (.empty) (.empty)) (.empty)) (.node ⟨2828,3796,172116⟩ (.empty) (.empty))) (.node ⟨3031,3090,211816⟩ (.node ⟨3030,3796,175618⟩ (.node ⟨3030,3181,208161⟩ (.empty) (.empty)) (.empty)) (.node ⟨3031,3183,208050⟩ (.empty) (.empty))))) (.node ⟨3113,3785,176950⟩ (.node ⟨3087,3796,176133⟩ (.node ⟨3034,3785,176361⟩ (.node ⟨3034,3195,207462⟩ (.node ⟨3034,3107,211055⟩ (.empty) (.empty)) (.empty)) (.node ⟨3087,3181,206535⟩ (.empty) (.empty))) (.node ⟨3107,3195,205406⟩ (.node ⟨3090,3793,176335⟩ (.node ⟨3090,3183,206369⟩ (.empty) (.empty)) (.empty)) (.node ⟨3107,3785,176917⟩ (.empty) (.empty)))) (.node ⟨3183,3183,203451⟩ (.node ⟨3181,3181,203583⟩ (.node ⟨3113,3796,176305⟩ (.node ⟨3113,3793,176481⟩ (.empty) (.empty)) (.empty)) (.node ⟨3181,3796,176582⟩ (.empty) (.empty))) (.node ⟨3195,3195,202660⟩ (.node ⟨3183,3793,176750⟩ (.empty) (.empty)) (.node ⟨3195,3785,177199⟩ (.empty) (.empty))))))
end A023393PackedLowAtlas


namespace A023393PackedLowAtlas
open A023393M5 A023393HighestIntegerEvaluator

def B (band mode : Nat) : RadialBox :=
  ⟨fun i => ((lowBoxes[band]?.getD #[])[mode]?.getD #[])[i]?.getD 0,
   fun i => ((highBoxes[band]?.getD #[])[mode]?.getD #[])[i]?.getD 0⟩

def maskAt (band mode word : Nat) : Nat :=
  ((masks[band]?.getD #[])[mode]?.getD #[])[word]?.getD 0
def selected (w : List (Fin 8)) (mask : Nat) : List (Fin 8) :=
  w.filter (fun i => mask.testBit i.val)

def pairCode (i j : Fin 8) : Nat := 8*min i.val j.val+max i.val j.val

def endOf (a : Fin 8) : List (Fin 8)→Fin 8
  | [] => a
  | b::R => endOf b R
def legs (a : Fin 8) : List (Fin 8)→List Nat
  | [] => []
  | b::R => pairCode a b::legs b R
def cost (b : RadialBox) (w : List (Fin 8)) : Nat :=
  match w with
  | [] => 0
  | a::R =>
    ((legs a R).map (flatTick trig b)).sum+flatTick trig b (pairCode (endOf a R) a)

def accepted (band mode word : Nat) : Bool :=
  let m := maskAt band mode word
  if m=0 then true else
    let Q := selected (wordBook[word]?.getD []) m
    decide (2≤ Q.length ∧ 1000000 < cost (B band mode) Q)

def covered (band word : Nat) : Bool :=
  decide (0< maskAt band 0 word ∨ (0< maskAt band 1 word ∧ 0< maskAt band 2 word))

theorem table_good : tableOK trig=true := by decide +kernel
theorem word_book_good : wordBook.toList.all (fun w => decide (w.Nodup ∧ w.length=7))=true :=
  by decide +kernel
theorem actual_boxes_good : ∀ (b m : Fin 3) (i : Fin 8),
    0< (B b.val m.val).lo i.val ∧ (B b.val m.val).lo i.val≤ (B b.val m.val).hi i.val :=
  by decide +kernel

theorem covering_0 : (List.range 216).all (covered 0)=true := by decide +kernel
theorem sparse_left_0 : (List.range 216).all (accepted 0 1)=true := by decide +kernel
theorem sparse_right_0 : (List.range 216).all (accepted 0 2)=true := by decide +kernel

theorem root0_0 : (List.range' 0 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_12 : (List.range' 12 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_24 : (List.range' 24 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_36 : (List.range' 36 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_48 : (List.range' 48 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_60 : (List.range' 60 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_72 : (List.range' 72 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_84 : (List.range' 84 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_96 : (List.range' 96 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_108 : (List.range' 108 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_120 : (List.range' 120 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_132 : (List.range' 132 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_144 : (List.range' 144 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_156 : (List.range' 156 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_168 : (List.range' 168 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_180 : (List.range' 180 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_192 : (List.range' 192 12).all (accepted 0 0)=true := by decide +kernel
theorem root0_204 : (List.range' 204 12).all (accepted 0 0)=true := by decide +kernel

theorem root_0 : (List.range 216).all (accepted 0 0)=true := by
  have E : List.range 216=List.range' 0 12++List.range' 12 12++List.range' 24 12++List.range' 36 12++List.range' 48 12++List.range' 60 12++List.range' 72 12++List.range' 84 12++List.range' 96 12++List.range' 108 12++List.range' 120 12++List.range' 132 12++List.range' 144 12++List.range' 156 12++List.range' 168 12++List.range' 180 12++List.range' 192 12++List.range' 204 12 := by decide +kernel
  rw [E]
  simp only [List.all_append,root0_0,root0_12,root0_24,root0_36,root0_48,root0_60,root0_72,root0_84,root0_96,root0_108,root0_120,root0_132,root0_144,root0_156,root0_168,root0_180,root0_192,root0_204,Bool.and_self]

theorem first_mask_checked {mode word : Nat}
    (hm : mode<3) (hw : word<216) (pos : 0< maskAt 0 mode word) :
    let Q := selected (wordBook[word]?.getD []) (maskAt 0 mode word)
    2≤ Q.length ∧ 1000000 < cost (B 0 mode) Q := by
  have H : (List.range 216).all (accepted 0 mode)=true := by
    have H0 : mode=0 ∨ mode=1 ∨ mode=2 := by omega
    rcases H0 with rfl|rfl|rfl
    · exact root_0
    · exact sparse_left_0
    · exact sparse_right_0
  have R := (List.all_eq_true.mp H) word (List.mem_range.mpr hw)
  exact of_decide_eq_true (by simpa only [accepted,if_neg (Nat.ne_of_gt pos)] using R)

theorem covering_1 : (List.range 216).all (covered 1)=true := by decide +kernel
theorem sparse_left_1 : (List.range 216).all (accepted 1 1)=true := by decide +kernel
theorem sparse_right_1 : (List.range 216).all (accepted 1 2)=true := by decide +kernel

theorem root1_0 : (List.range' 0 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_12 : (List.range' 12 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_24 : (List.range' 24 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_36 : (List.range' 36 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_48 : (List.range' 48 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_60 : (List.range' 60 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_72 : (List.range' 72 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_84 : (List.range' 84 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_96 : (List.range' 96 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_108 : (List.range' 108 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_120 : (List.range' 120 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_132 : (List.range' 132 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_144 : (List.range' 144 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_156 : (List.range' 156 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_168 : (List.range' 168 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_180 : (List.range' 180 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_192 : (List.range' 192 12).all (accepted 1 0)=true := by decide +kernel
theorem root1_204 : (List.range' 204 12).all (accepted 1 0)=true := by decide +kernel

theorem root_1 : (List.range 216).all (accepted 1 0)=true := by
  have E : List.range 216=List.range' 0 12++List.range' 12 12++List.range' 24 12++List.range' 36 12++List.range' 48 12++List.range' 60 12++List.range' 72 12++List.range' 84 12++List.range' 96 12++List.range' 108 12++List.range' 120 12++List.range' 132 12++List.range' 144 12++List.range' 156 12++List.range' 168 12++List.range' 180 12++List.range' 192 12++List.range' 204 12 := by decide +kernel
  rw [E]
  simp only [List.all_append,root1_0,root1_12,root1_24,root1_36,root1_48,root1_60,root1_72,root1_84,root1_96,root1_108,root1_120,root1_132,root1_144,root1_156,root1_168,root1_180,root1_192,root1_204,Bool.and_self]

theorem middle_mask_checked {mode word : Nat}
    (hm : mode<3) (hw : word<216) (pos : 0< maskAt 1 mode word) :
    let Q := selected (wordBook[word]?.getD []) (maskAt 1 mode word)
    2≤ Q.length ∧ 1000000 < cost (B 1 mode) Q := by
  have H : (List.range 216).all (accepted 1 mode)=true := by
    have H0 : mode=0 ∨ mode=1 ∨ mode=2 := by omega
    rcases H0 with rfl|rfl|rfl
    · exact root_1
    · exact sparse_left_1
    · exact sparse_right_1
  have R := (List.all_eq_true.mp H) word (List.mem_range.mpr hw)
  exact of_decide_eq_true (by simpa only [accepted,if_neg (Nat.ne_of_gt pos)] using R)


#print axioms table_good
#print axioms actual_boxes_good
#print axioms covering_0
#print axioms first_mask_checked
#print axioms covering_1
#print axioms middle_mask_checked
end A023393PackedLowAtlas
