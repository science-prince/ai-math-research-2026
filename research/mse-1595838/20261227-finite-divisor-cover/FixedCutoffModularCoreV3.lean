import Init

namespace WiderSmallDivisor

def addFactorPair (m d : Nat) : List Nat :=
  if d*d≤m ∧ m%d=0 then
    if m/d=d then [d] else [d,m/d]
  else []

def divs178 (m : Nat) : List Nat :=
  (List.range 178).flatMap (fun i=>addFactorPair m (i+1))

def minimalCover (ds : List Nat) : List Nat :=
  ds.filter (fun r => !ds.any (fun q => decide (q<r ∧ q∣r)))

end WiderSmallDivisor

namespace WiderRankAPCount

def before (a s x : Nat) : Nat := if a≤x then (x-a)/s+1 else 0

end WiderRankAPCount

namespace WiderRankAPWheel

def apTerm (step base i : Nat) : Nat := step*i+base

def bucketFactor (W lo hi step base i : Nat) : Nat :=
  let p:=apTerm step base i
  if lo<p ∧ p≤hi ∧ p.gcd W=1 then p else 1

def apWheelTree (W lo hi step base : Nat) : Nat → Nat → Nat
  | 0,a => bucketFactor W lo hi step base a
  | k+1,a => apWheelTree W lo hi step base k a *
      apWheelTree W lo hi step base k (a+2^k)

end WiderRankAPWheel

namespace WiderRankPositiveAP

def step (m r : Nat) : Nat :=
  (if m % 2 = 1 then 4 else if r % 2 = 1 then 2 else 1) * r

def minusAnchor (m r : Nat) : Nat :=
  if m % 2 = 1 then 2 * r - 1 else step m r - 1

end WiderRankPositiveAP

namespace WiderRankStripped

def stripOne (q : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x =>
    if 0 < x ∧ x % q = 0 then stripOne q n (x / q) else x

def stripMany (fuel : Nat) : List Nat → Nat → Nat
  | [], x => x
  | q::qs, x => stripMany fuel qs (stripOne q fuel x)

def survivingDivisors (F : Nat → Nat) (C : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun r => decide (1 < C.gcd (F r)))

end WiderRankStripped

namespace WiderRankCutoffWheel

private def start (a s B : Nat) : Nat := WiderRankAPCount.before a s B

private def height (a s B cut : Nat) : Nat :=
  (WiderRankAPCount.before a s cut - start a s B).log2 + 1

def checkProgression (C W B cut a s : Nat) : Bool :=
  C.gcd (WiderRankAPWheel.apWheelTree W B cut s a
    (height a s B cut) (start a s B)) == 1

end WiderRankCutoffWheel

namespace WiderFibCore

def step (z : Nat × Nat) (b : Bool) : Nat × Nat :=
  let a := z.1
  let c := z.2
  let x := a * (2 * c + a)
  if b then ((a + c) * (a + c) + a * a, x) else (x, a * a + c * c)

def bits (width n : Nat) : List Bool :=
  match width with
  | 0 => []
  | k + 1 => bits k (n / 2) ++ [n % 2 == 1]

end WiderFibCore

namespace WiderRankFastCutoff

def fastFib (n : Nat) : Nat :=
  (List.foldl WiderFibCore.step (0,1) (WiderFibCore.bits 15 n)).1

def eligible (m fuel : Nat) (L : List Nat) : List Nat :=
  WiderSmallDivisor.minimalCover
    (WiderRankStripped.survivingDivisors fastFib
      (WiderRankStripped.stripMany fuel L (fastFib m)) (WiderSmallDivisor.divs178 m))

def checks (m fuel B cut W : Nat) (L : List Nat) : Bool :=
  let C := WiderRankStripped.stripMany fuel L (fastFib m)
  (eligible m fuel L).all (fun r =>
    WiderRankCutoffWheel.checkProgression C W B cut 1 (WiderRankPositiveAP.step m r) &&
    WiderRankCutoffWheel.checkProgression C W B cut
      (WiderRankPositiveAP.minusAnchor m r) (WiderRankPositiveAP.step m r))

end WiderRankFastCutoff


namespace WiderFibFixedCutoffRepairV1

open WiderRankAPWheel

/-- Verify the already-specified progression product modulo its fixed cofactor,
using exact arithmetic rather than enlarging the per-row proof budget. -/
def residueTree (C W lo hi step base : Nat) : Nat → Nat → Nat
  | 0,a => bucketFactor W lo hi step base a % C
  | k+1,a =>
    if k<5 then apWheelTree W lo hi step base (k+1) a % C
    else (residueTree C W lo hi step base k a *
      residueTree C W lo hi step base k (a+2^k)) % C

theorem residueTree_eq (C W lo hi step base k a : Nat) :
    residueTree C W lo hi step base k a = apWheelTree W lo hi step base k a % C := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [residueTree]
    split
    · rfl
    · rw [ih,ih,apWheelTree]
      exact (Nat.mul_mod _ _ _).symm

theorem gcd_remainder (a b : Nat) : a.gcd (b%a) = a.gcd b := by
  calc
    a.gcd (b%a) = ((b%a)%a).gcd a := Nat.gcd_rec _ _
    _ = (b%a).gcd a := by rw [Nat.mod_mod]
    _ = a.gcd b := (Nat.gcd_rec _ _).symm

private def start (base step lo : Nat) : Nat := WiderRankAPCount.before base step lo

private def height (base step lo hi : Nat) : Nat :=
  (WiderRankAPCount.before base step hi - start base step lo).log2+1

def checkProgressionMod (C W B cut a s : Nat) : Bool :=
  C.gcd (residueTree C W B cut s a (height a s B cut) (start a s B)) == 1

theorem checkProgressionMod_eq (C W B cut a s : Nat) :
    checkProgressionMod C W B cut a s = WiderRankCutoffWheel.checkProgression C W B cut a s := by
  rw [checkProgressionMod,residueTree_eq,gcd_remainder] <;> rfl

def eligibleWith (m C : Nat) : List Nat :=
  WiderSmallDivisor.minimalCover
    (WiderRankStripped.survivingDivisors WiderRankFastCutoff.fastFib C (WiderSmallDivisor.divs178 m))

def checksMod (m fuel B cut W : Nat) (L : List Nat) : Bool :=
  let C := WiderRankStripped.stripMany fuel L (WiderRankFastCutoff.fastFib m)
  (eligibleWith m C).all (fun r =>
    checkProgressionMod C W B cut 1 (WiderRankPositiveAP.step m r) &&
    checkProgressionMod C W B cut (WiderRankPositiveAP.minusAnchor m r) (WiderRankPositiveAP.step m r))

theorem checksMod_eq (m fuel B cut W : Nat) (L : List Nat) :
    checksMod m fuel B cut W L = WiderRankFastCutoff.checks m fuel B cut W L := by
  simp only [checksMod,eligibleWith,WiderRankFastCutoff.checks,WiderRankFastCutoff.eligible,
    checkProgressionMod_eq]

def seen12655 : List Nat := [3,7,13,29,47,281,677,3163,6329,14503]
def old12655 : Bool := WiderRankFastCutoff.checks 12656 64 1001 194573 30030 seen12655
def new12655 : Bool := checksMod 12656 64 1001 194573 30030 seen12655
theorem identical12655 : new12655 = old12655 := checksMod_eq _ _ _ _ _ _

end WiderFibFixedCutoffRepairV1

#print axioms WiderFibFixedCutoffRepairV1.residueTree_eq
#print axioms WiderFibFixedCutoffRepairV1.checkProgressionMod_eq
#print axioms WiderFibFixedCutoffRepairV1.checksMod_eq
#print axioms WiderFibFixedCutoffRepairV1.identical12655
