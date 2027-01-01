import SevenFinePhases

namespace CubicPackedWitnessTape
open CubicCompactTail CubicInitPhaseBlock CubicSevenFinePhases

/--
  A finite tape of genuine arithmetic certificates, with 16-bit words:
  0 starts seven refined certificates, 1 denotes an existing precisely checked
  exceptional tail (fine phases only), 2+3i+(h-1) encodes a modulus index and
  period h, and 32768+d is a proper-factor candidate. Every decoded record is
  checked by the existing exact verifier; the raw data is not trusted.
-/
def word (tape i : Nat) : Nat := (tape >>> (16*i)) % 65536

def fine (w : Nat) : Option CubicOneWholePhase.Decision :=
  if w = 0 then none else if w = 1 then some .tail else if 32768 ≤ w then
    some (.factor (w - 32768)) else some (.period ((w-2)/3) ((w-2)%3+1))

def decode : Nat → Nat → Nat → Option (List Decision360)
  | 0, left, tape => if left = 0 ∧ tape = 0 then some [] else none
  | count+1, left, tape => do
    if left = 0 then none else
      let w := word tape 0
      if w = 0 then
        if left < 8 then none else do
          let rs ← (List.range 7).mapM (fun b => fine (word tape (b+1)))
          let vs ← decode count (left-8) (tape >>> 128)
          return .refine7 rs.toArray :: vs
      else if w = 1 then none else do
        let vs ← decode count (left-1) (tape >>> 16)
        let v := if 32768 ≤ w then .factor (w-32768) else .direct ((w-2)/3) ((w-2)%3+1)
        return v :: vs

def check (J e : Nat) (marks : Array CheckedMark) (ks : List Nat)
    (size tape : Nat) : Bool :=
  match decode ks.length size tape with
  | none => false
  | some vs => checked360 J e marks ks vs

def pack (J e : Nat) (marks : Array CheckedMark) (ks : List Nat)
    (size tape : Nat) (h : check J e marks ks size tape = true) : CheckedCoarse J e := by
  unfold check at h
  cases z : decode ks.length size tape with
  | none => simp [z] at h
  | some vs =>
    exact pack360 J e marks ks vs (by simpa only [z] using h)

example : (decode 1 1 1).isNone = true := by decide +kernel
example : (decode 1 1 0).isNone = true := by decide +kernel
example : decode 0 0 0 = some [] := by
  rfl

#print axioms pack
end CubicPackedWitnessTape
