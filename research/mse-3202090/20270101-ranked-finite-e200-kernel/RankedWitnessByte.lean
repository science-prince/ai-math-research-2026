import SevenFinePhases

namespace CubicRankedWitnessByte
open CubicCompactTail CubicInitPhaseBlock CubicSevenFinePhases

structure Cursor where
  bytes : Nat
  tape : Nat

def takeByte (c : Cursor) : Option (Nat × Cursor) :=
  if c.bytes = 0 then none else some (c.tape % 256, ⟨c.bytes - 1, c.tape >>> 8⟩)

def takeRank (c : Cursor) : Option (Nat × Cursor) := do
  let (b,s) ← takeByte c
  if b < 224 then return (b,s) else
    let (u,t) ← takeByte s
    return (224 + 256 * (b-224) + u,t)

structure Dictionary where
  size : Nat
  entries : Nat

def glyph (d : Dictionary) (idx : Nat) : Option Nat :=
  if idx < d.size then some ((d.entries >>> (18 * idx)) % 262144) else none

inductive Symbol
  | refine
  | tail
  | factor (d : Nat)
  | period (idx period : Nat)

/-- The entries are untrusted certificate data.  They are consulted only before
    the proof's usual exact divisibility and modular nonimage checks. -/
def token (d : Dictionary) (c : Cursor) : Option (Symbol × Cursor) := do
  let (idx,t) ← takeRank c
  let n ← glyph d idx
  if n = 0 then return (.refine,t) else
  if n = 1 then return (.tail,t) else
  if n = 262143 then none else
  if 65536 ≤ n then return (.factor (n-65536),t) else
    return (.period ((n-2)/3) ((n-2)%3+1),t)

def fine (d : Dictionary) : Nat → Cursor → Option (List CubicOneWholePhase.Decision × Cursor)
  | 0,c => some ([],c)
  | n+1,c => do
    let (s,next) ← token d c
    let v ← match s with
      | .refine => none
      | .tail => some CubicOneWholePhase.Decision.tail
      | .factor f => some (.factor f)
      | .period i h => some (.period i h)
    let (vs,t) ← fine d n next
    return (v::vs,t)

def decode (d : Dictionary) : Nat → Cursor → Option (List Decision360)
  | 0,c => if c.bytes = 0 ∧ c.tape = 0 then some [] else none
  | n+1,c => do
    let (sym,s) ← token d c
    let (v,t) ← match sym with
      | .tail => none
      | .factor f => some ((.factor f : Decision360),s)
      | .period i h => some ((.direct i h : Decision360),s)
      | .refine => (fine d 7 s).map (fun a => (Decision360.refine7 a.1.toArray,a.2))
    let vs ← decode d n t
    return v::vs

def check (J e : Nat) (marks : Array CheckedMark) (d : Dictionary)
    (ks : List Nat) (n tape : Nat) : Bool :=
  match decode d ks.length ⟨n,tape⟩ with
  | none => false
  | some vs => checked360 J e marks ks vs

def pack (J e : Nat) (marks : Array CheckedMark) (d : Dictionary) (ks : List Nat)
    (n tape : Nat) (h : check J e marks d ks n tape = true) : CheckedCoarse J e := by
  unfold check at h
  cases z : decode d ks.length ⟨n,tape⟩ with
  | none => simp only [z,Bool.false_eq_true] at h
  | some vs => exact pack360 J e marks ks vs (by simpa only [z] using h)

example : ((takeRank ⟨2,0x00e0⟩).map (fun p => p.1)) = some 224 := by decide +kernel
example : (takeRank ⟨1,0xe0⟩).isNone = true := by decide +kernel
example : (decode ⟨1,262143⟩ 1 ⟨1,0⟩).isNone = true := by decide +kernel
example : (decode ⟨1,2⟩ 0 ⟨1,0⟩).isNone = true := by decide +kernel
example : (decode ⟨1,2⟩ 1 ⟨1,1⟩).isNone = true := by decide +kernel

#print axioms pack
end CubicRankedWitnessByte
