import SevenFinePhases

namespace CubicPackedWitness11
open CubicCompactTail CubicInitPhaseBlock CubicSevenFinePhases

structure Cursor where
  left : Nat
  bits : Nat

/-- Read one 11-bit digit from a natural number, leaving the exact unused suffix. -/
def next (c : Cursor) : Option (Nat × Cursor) :=
  if c.left = 0 then none else some (c.bits % 2048, ⟨c.left-1,c.bits >>> 11⟩)

inductive Symbol
  | refine
  | tail
  | factor (d : Nat)
  | period (idx period : Nat)

/--
  0 is a seven-phase refinement, 1 an independently checked exceptional
  tail, 2 followed by a factor-table index a proper-divisor candidate,
  and 3+3i+(h-1) a congruence modulus index i and period h.
  Tabulated divisors and modular indices are not trusted.
-/
def token (divisors : Array Nat) (c : Cursor) : Option (Symbol × Cursor) := do
  let (w,t) ← next c
  if w = 0 then return (.refine,t) else
  if w = 1 then return (.tail,t) else
  if w = 2 then
    let (u,s) ← next t
    let d ← divisors[u]?
    return (.factor d,s)
  else return (.period ((w-3)/3) ((w-3)%3+1),t)

def fine (ds : Array Nat) : Nat → Cursor → Option (List CubicOneWholePhase.Decision × Cursor)
  | 0,c => some ([],c)
  | n+1,c => do
    let (symbol,s) ← token ds c
    let v ← match symbol with
      | .refine => none
      | .tail => some CubicOneWholePhase.Decision.tail
      | .factor d => some (.factor d)
      | .period i h => some (.period i h)
    let (vs,t) ← fine ds n s
    return (v::vs,t)

def decode (ds : Array Nat) : Nat → Cursor → Option (List Decision360)
  | 0,c => if c.left = 0 ∧ c.bits = 0 then some [] else none
  | n+1,c => do
    let (symbol,s) ← token ds c
    let (v,t) ← match symbol with
      | .tail => none
      | .factor d => some ((.factor d : Decision360),s)
      | .period i h => some ((.direct i h : Decision360),s)
      | .refine => (fine ds 7 s).map (fun a => (Decision360.refine7 a.1.toArray,a.2))
    let vs ← decode ds n t
    return v::vs

def check (J e : Nat) (marks : Array CheckedMark) (ds : Array Nat)
    (ks : List Nat) (n tape : Nat) : Bool :=
  match decode ds ks.length ⟨n,tape⟩ with
  | none => false
  | some vs => checked360 J e marks ks vs

def pack (J e : Nat) (marks : Array CheckedMark) (ds : Array Nat) (ks : List Nat)
    (n tape : Nat) (h : check J e marks ds ks n tape = true) : CheckedCoarse J e := by
  unfold check at h
  cases z : decode ds ks.length ⟨n,tape⟩ with
  | none => simp only [z,Bool.false_eq_true] at h
  | some vs => exact pack360 J e marks ks vs (by simpa only [z] using h)

example : (decode #[157] 1 ⟨1,2⟩).isNone = true := by decide +kernel
example : (decode #[157] 1 ⟨2,2050⟩).isNone = true := by decide +kernel
example : (decode #[157] 0 ⟨0,1⟩).isNone = true := by decide +kernel

#print axioms pack
end CubicPackedWitness11
