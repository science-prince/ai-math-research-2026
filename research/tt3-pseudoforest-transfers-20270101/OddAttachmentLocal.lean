import Init
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace AttachmentAudit

def edgeGood (a u v : Nat) : Bool :=
  !(a.testBit u && !(a.testBit v))

def cyclicGood (a : Nat) : Nat → Bool
  | 0 => edgeGood a 0 1
  | 1 => edgeGood a 1 2
  | _ => edgeGood a 2 0

def chainGood (a : Nat) : Nat → Bool
  | 0 => edgeGood a 0 1
  | 1 => edgeGood a 1 2
  | _ => edgeGood a 0 2

def roles : List Nat := [0,1,2]

def twoCompatible (a b : Nat) : Bool :=
  roles.any fun i => chainGood a i && roles.any fun j => i != j && chainGood b j

def threeCompatible (a b c : Nat) : Bool :=
  roles.any fun i => cyclicGood a i &&
    roles.any fun j => i != j && cyclicGood b j &&
    roles.any fun k => k != i && k != j && cyclicGood c k

def allBad (a b c : Nat) : Bool :=
  roles.any fun i => !(cyclicGood a i) && !(cyclicGood b i) && !(cyclicGood c i)

theorem two_chain_exception :
  (List.range 8).all (fun a => (List.range 8).all (fun b =>
    twoCompatible a b == !(a == b && (a == 1 || a == 3)))) = true := by decide

theorem three_cycle_exception :
  (List.range 8).all (fun a => (List.range 8).all (fun b => (List.range 8).all
    (fun c => threeCompatible a b c == !(allBad a b c)))) = true := by decide

theorem cyclic_choice_lb :
  (List.range 8).all (fun a =>
    decide (2 ≤ (roles.filter (cyclicGood a)).length)) = true := by decide

#print axioms two_chain_exception
#print axioms three_cycle_exception
#print axioms cyclic_choice_lb
end AttachmentAudit
