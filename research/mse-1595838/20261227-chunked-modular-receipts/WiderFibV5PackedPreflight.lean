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


namespace WiderFibModularChunks

open WiderRankAPWheel
open WiderRankFastCutoff (fastFib)

def reducePair (p : Nat) (u : Nat × Nat) : Nat × Nat := (u.1 % p,u.2 % p)

private theorem addMod {p a b a' b' : Nat}
    (ha : a % p = a' % p) (hb : b % p = b' % p) :
    (a + b) % p = (a' + b') % p := by
  calc
    _ = (a % p + b % p) % p := Nat.add_mod _ _ _
    _ = (a' % p + b' % p) % p := by rw [ha,hb]
    _ = _ := (Nat.add_mod _ _ _).symm

private theorem mulMod {p a b a' b' : Nat}
    (ha : a % p = a' % p) (hb : b % p = b' % p) :
    (a * b) % p = (a' * b') % p := by
  calc
    _ = (a % p * (b % p)) % p := Nat.mul_mod _ _ _
    _ = (a' % p * (b' % p)) % p := by rw [ha,hb]
    _ = _ := (Nat.mul_mod _ _ _).symm

private theorem step_reduction (p : Nat) (u : Nat × Nat) (b : Bool) :
    reducePair p (WiderFibCore.step (reducePair p u) b) =
      reducePair p (WiderFibCore.step u b) := by
  obtain ⟨a,c⟩ := u
  have ha := Nat.mod_mod a p
  have hc := Nat.mod_mod c p
  have hx := mulMod ha (addMod (mulMod (rfl : 2 % p = 2 % p) hc) ha)
  have hsum := addMod ha hc
  have h0 := addMod (mulMod ha ha) (mulMod hc hc)
  have h1 := addMod (mulMod hsum hsum) (mulMod ha ha)
  cases b
  · exact Prod.ext hx h0
  · exact Prod.ext h1 hx

private theorem fold_reduction (p : Nat) (bs : List Bool) (u : Nat × Nat) :
    bs.foldl (fun w b => reducePair p (WiderFibCore.step w b)) (reducePair p u) =
      reducePair p (bs.foldl WiderFibCore.step u) := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    change bs.foldl (fun w b => reducePair p (WiderFibCore.step w b))
      (reducePair p (WiderFibCore.step (reducePair p u) b)) =
      reducePair p (bs.foldl WiderFibCore.step (WiderFibCore.step u b))
    rw [step_reduction, ih]

def residue (p m : Nat) : Nat :=
  ((WiderFibCore.bits 15 m).foldl
    (fun w b => reducePair p (WiderFibCore.step w b)) (reducePair p (0,1))).1

theorem residue_eq (p m : Nat) : residue p m = fastFib m % p :=
  congrArg Prod.fst (fold_reduction p (WiderFibCore.bits 15 m) (0,1))

/-- The only computed product is a small bounded subtree.  Reduction modulo
K*P before exact natural division by K gives the stripped cofactor modulo P. -/
def block (m K cut a s k j : Nat) : Bool :=
  let P := apWheelTree 30030 1001 cut s a k j
  Nat.gcd (residue (K * P) m / K) P == 1

def Certified (m K cut a s k j : Nat) : Prop :=
  (fastFib m / K).Coprime (apWheelTree 30030 1001 cut s a k j)

theorem block_sound {m K cut a s k j : Nat} (h : block m K cut a s k j = true) :
    Certified m K cut a s k j := by
  let P := apWheelTree 30030 1001 cut s a k j
  change (Nat.gcd (residue (K * P) m / K) P == 1) = true at h
  rw [residue_eq, Nat.mod_mul_right_div_self,
    ← Nat.gcd_rec P (fastFib m / K), Nat.gcd_comm P (fastFib m / K)] at h
  exact beq_iff_eq.mp h

theorem branch {m K cut a s k j : Nat}
    (H₁ : Certified m K cut a s k j)
    (H₂ : Certified m K cut a s k (j + 2 ^ k)) :
    Certified m K cut a s (k+1) j := by
  change (fastFib m / K).Coprime
    (apWheelTree 30030 1001 cut s a k j *
      apWheelTree 30030 1001 cut s a k (j+2^k))
  exact Nat.Coprime.mul_right H₁ H₂

def start (a s : Nat) : Nat := WiderRankAPCount.before a s 1001
def depth (cut a s : Nat) : Nat :=
  (WiderRankAPCount.before a s cut - start a s).log2 + 1

theorem progression_yes {m K C cut a s : Nat} (hC : C = fastFib m / K)
    (h : Certified m K cut a s (depth cut a s) (start a s)) :
    WiderRankCutoffWheel.checkProgression C 30030 1001 cut a s = true := by
  change (C.gcd (apWheelTree 30030 1001 cut s a (depth cut a s) (start a s)) == 1) = true
  rw [hC]
  exact beq_iff_eq.mpr h

end WiderFibModularChunks


namespace WiderFibV5PackedPreflight

structure Row where
  n : Nat
  cutoff : Nat
  forward : Bool
  lowerPrimes : List Nat
  upperPrimes : List Nat

def Row.lower (r : Row) : Nat := if r.forward then r.n+1 else r.n
def Row.upper (r : Row) : Nat := if r.forward then r.n else r.n+1

def wheeled (r : Row) : Bool :=
  WiderRankFastCutoff.checks r.lower 64 1001 r.cutoff 30030 r.lowerPrimes


open WiderFibModularChunks

private abbrev co (r : Row) : Nat :=
  WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower)
private abbrev rk (r : Row) : List Nat :=
  WiderRankFastCutoff.eligible r.lower 64 r.lowerPrimes
private abbrev qp (r : Row) (a s : Nat) : Bool :=
  WiderRankCutoffWheel.checkProgression (co r) 30030 1001 r.cutoff a s
private abbrev qPair (r : Row) (d : Nat) : Bool :=
  qp r 1 (WiderRankPositiveAP.step r.lower d) &&
    qp r (WiderRankPositiveAP.minusAnchor r.lower d) (WiderRankPositiveAP.step r.lower d)

private theorem andYes {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  simp only [ha,hb,Bool.true_and]

private theorem rowOfRanks {r : Row} {rs : List Nat} (h : rk r = rs)
    (w : rs.all (qPair r) = true) : wheeled r = true := by
  change (rk r).all (qPair r) = true
  exact (congrArg (fun ds : List Nat => ds.all (qPair r)) h).trans w



private def cutRow9164 : Row := ⟨9164,18373,false,[3, 59, 157, 347, 18329],[2, 5, 61, 233]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem r9164 : rk cutRow9164 = [29,79] := by decide +kernel
private abbrev k9164 : Nat := 176742569607
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem e9164 : co cutRow9164 = WiderRankFastCutoff.fastFib 9164 / k9164 := by decide +kernel
private abbrev t9164 := Certified 9164 k9164 18373
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b450 : t9164 1 58 7 18 ∧ t9164 1 58 7 146 ∧ t9164 1 58 7 274 ∧ t9164 1 58 7 402 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w254 : qp cutRow9164 1 58 = true := progression_yes e9164 (branch (branch b450.1 b450.2.1) (branch b450.2.2.1 b450.2.2.2))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b454 : t9164 57 58 7 17 ∧ t9164 57 58 7 145 ∧ t9164 57 58 7 273 ∧ t9164 57 58 7 401 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w255 : qp cutRow9164 57 58 = true := progression_yes e9164 (branch (branch b454.1 b454.2.1) (branch b454.2.2.1 b454.2.2.2))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b458 : t9164 1 158 7 7 := block_sound (by decide +kernel)
set_option maxRecDepth 60000 in
private theorem w256 : qp cutRow9164 1 158 = true := progression_yes e9164 b458
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b459 : t9164 157 158 7 6 := block_sound (by decide +kernel)
set_option maxRecDepth 60000 in
private theorem w257 : qp cutRow9164 157 158 = true := progression_yes e9164 b459
set_option maxRecDepth 60000 in
private theorem cutGate9164 : wheeled cutRow9164 = true := rowOfRanks r9164 (andYes (andYes w254 w255) (andYes (andYes w256 w257) (rfl : true = true)))

private def cutRow11570 : Row := ⟨11570,751805,true,[2, 13, 37, 113, 173, 421, 797, 1217, 3457, 42293, 54833, 514229],[5, 11, 131, 179, 233, 521, 1069, 2081, 24571, 208261]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem r11570 : rk cutRow11570 = [551,203,87,133] := by decide +kernel
private abbrev k11570 : Nat := 31658990210707486823501696883931114
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem e11570 : co cutRow11570 = WiderRankFastCutoff.fastFib 11571 / k11570 := by decide +kernel
private abbrev t11570 := Certified 11571 k11570 751805
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b857 : t11570 1 2204 7 1 ∧ t11570 1 2204 7 129 ∧ t11570 1 2204 7 257 ∧ t11570 1 2204 7 385 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w416 : qp cutRow11570 1 2204 = true := progression_yes e11570 (branch (branch b857.1 b857.2.1) (branch b857.2.2.1 b857.2.2.2))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b861 : t11570 1101 2204 7 0 ∧ t11570 1101 2204 7 128 ∧ t11570 1101 2204 7 256 ∧ t11570 1101 2204 7 384 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w417 : qp cutRow11570 1101 2204 = true := progression_yes e11570 (branch (branch b861.1 b861.2.1) (branch b861.2.2.1 b861.2.2.2))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b865 : t11570 1 812 7 2 ∧ t11570 1 812 7 130 ∧ t11570 1 812 7 258 ∧ t11570 1 812 7 386 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b869 : t11570 1 812 7 514 ∧ t11570 1 812 7 642 ∧ t11570 1 812 7 770 ∧ t11570 1 812 7 898 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w418 : qp cutRow11570 1 812 = true := progression_yes e11570 (branch (branch (branch b865.1 b865.2.1) (branch b865.2.2.1 b865.2.2.2)) (branch (branch b869.1 b869.2.1) (branch b869.2.2.1 b869.2.2.2)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b873 : t11570 405 812 7 1 ∧ t11570 405 812 7 129 ∧ t11570 405 812 7 257 ∧ t11570 405 812 7 385 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b877 : t11570 405 812 7 513 ∧ t11570 405 812 7 641 ∧ t11570 405 812 7 769 ∧ t11570 405 812 7 897 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w419 : qp cutRow11570 405 812 = true := progression_yes e11570 (branch (branch (branch b873.1 b873.2.1) (branch b873.2.2.1 b873.2.2.2)) (branch (branch b877.1 b877.2.1) (branch b877.2.2.1 b877.2.2.2)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b881 : t11570 1 348 7 3 ∧ t11570 1 348 7 131 ∧ t11570 1 348 7 259 ∧ t11570 1 348 7 387 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b885 : t11570 1 348 7 515 ∧ t11570 1 348 7 643 ∧ t11570 1 348 7 771 ∧ t11570 1 348 7 899 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b889 : t11570 1 348 7 1027 ∧ t11570 1 348 7 1155 ∧ t11570 1 348 7 1283 ∧ t11570 1 348 7 1411 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b893 : t11570 1 348 7 1539 ∧ t11570 1 348 7 1667 ∧ t11570 1 348 7 1795 ∧ t11570 1 348 7 1923 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b897 : t11570 1 348 7 2051 ∧ t11570 1 348 7 2179 ∧ t11570 1 348 7 2307 ∧ t11570 1 348 7 2435 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b901 : t11570 1 348 7 2563 ∧ t11570 1 348 7 2691 ∧ t11570 1 348 7 2819 ∧ t11570 1 348 7 2947 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b905 : t11570 1 348 7 3075 ∧ t11570 1 348 7 3203 ∧ t11570 1 348 7 3331 ∧ t11570 1 348 7 3459 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b909 : t11570 1 348 7 3587 ∧ t11570 1 348 7 3715 ∧ t11570 1 348 7 3843 ∧ t11570 1 348 7 3971 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w420 : qp cutRow11570 1 348 = true := progression_yes e11570 (branch (branch (branch (branch (branch b881.1 b881.2.1) (branch b881.2.2.1 b881.2.2.2)) (branch (branch b885.1 b885.2.1) (branch b885.2.2.1 b885.2.2.2))) (branch (branch (branch b889.1 b889.2.1) (branch b889.2.2.1 b889.2.2.2)) (branch (branch b893.1 b893.2.1) (branch b893.2.2.1 b893.2.2.2)))) (branch (branch (branch (branch b897.1 b897.2.1) (branch b897.2.2.1 b897.2.2.2)) (branch (branch b901.1 b901.2.1) (branch b901.2.2.1 b901.2.2.2))) (branch (branch (branch b905.1 b905.2.1) (branch b905.2.2.1 b905.2.2.2)) (branch (branch b909.1 b909.2.1) (branch b909.2.2.1 b909.2.2.2)))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b913 : t11570 173 348 7 3 ∧ t11570 173 348 7 131 ∧ t11570 173 348 7 259 ∧ t11570 173 348 7 387 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b917 : t11570 173 348 7 515 ∧ t11570 173 348 7 643 ∧ t11570 173 348 7 771 ∧ t11570 173 348 7 899 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b921 : t11570 173 348 7 1027 ∧ t11570 173 348 7 1155 ∧ t11570 173 348 7 1283 ∧ t11570 173 348 7 1411 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b925 : t11570 173 348 7 1539 ∧ t11570 173 348 7 1667 ∧ t11570 173 348 7 1795 ∧ t11570 173 348 7 1923 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b929 : t11570 173 348 7 2051 ∧ t11570 173 348 7 2179 ∧ t11570 173 348 7 2307 ∧ t11570 173 348 7 2435 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b933 : t11570 173 348 7 2563 ∧ t11570 173 348 7 2691 ∧ t11570 173 348 7 2819 ∧ t11570 173 348 7 2947 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b937 : t11570 173 348 7 3075 ∧ t11570 173 348 7 3203 ∧ t11570 173 348 7 3331 ∧ t11570 173 348 7 3459 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b941 : t11570 173 348 7 3587 ∧ t11570 173 348 7 3715 ∧ t11570 173 348 7 3843 ∧ t11570 173 348 7 3971 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w421 : qp cutRow11570 173 348 = true := progression_yes e11570 (branch (branch (branch (branch (branch b913.1 b913.2.1) (branch b913.2.2.1 b913.2.2.2)) (branch (branch b917.1 b917.2.1) (branch b917.2.2.1 b917.2.2.2))) (branch (branch (branch b921.1 b921.2.1) (branch b921.2.2.1 b921.2.2.2)) (branch (branch b925.1 b925.2.1) (branch b925.2.2.1 b925.2.2.2)))) (branch (branch (branch (branch b929.1 b929.2.1) (branch b929.2.2.1 b929.2.2.2)) (branch (branch b933.1 b933.2.1) (branch b933.2.2.1 b933.2.2.2))) (branch (branch (branch b937.1 b937.2.1) (branch b937.2.2.1 b937.2.2.2)) (branch (branch b941.1 b941.2.1) (branch b941.2.2.1 b941.2.2.2)))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b945 : t11570 1 532 7 2 ∧ t11570 1 532 7 130 ∧ t11570 1 532 7 258 ∧ t11570 1 532 7 386 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b949 : t11570 1 532 7 514 ∧ t11570 1 532 7 642 ∧ t11570 1 532 7 770 ∧ t11570 1 532 7 898 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b953 : t11570 1 532 7 1026 ∧ t11570 1 532 7 1154 ∧ t11570 1 532 7 1282 ∧ t11570 1 532 7 1410 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b957 : t11570 1 532 7 1538 ∧ t11570 1 532 7 1666 ∧ t11570 1 532 7 1794 ∧ t11570 1 532 7 1922 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w422 : qp cutRow11570 1 532 = true := progression_yes e11570 (branch (branch (branch (branch b945.1 b945.2.1) (branch b945.2.2.1 b945.2.2.2)) (branch (branch b949.1 b949.2.1) (branch b949.2.2.1 b949.2.2.2))) (branch (branch (branch b953.1 b953.2.1) (branch b953.2.2.1 b953.2.2.2)) (branch (branch b957.1 b957.2.1) (branch b957.2.2.1 b957.2.2.2))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b961 : t11570 265 532 7 2 ∧ t11570 265 532 7 130 ∧ t11570 265 532 7 258 ∧ t11570 265 532 7 386 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b965 : t11570 265 532 7 514 ∧ t11570 265 532 7 642 ∧ t11570 265 532 7 770 ∧ t11570 265 532 7 898 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b969 : t11570 265 532 7 1026 ∧ t11570 265 532 7 1154 ∧ t11570 265 532 7 1282 ∧ t11570 265 532 7 1410 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b973 : t11570 265 532 7 1538 ∧ t11570 265 532 7 1666 ∧ t11570 265 532 7 1794 ∧ t11570 265 532 7 1922 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w423 : qp cutRow11570 265 532 = true := progression_yes e11570 (branch (branch (branch (branch b961.1 b961.2.1) (branch b961.2.2.1 b961.2.2.2)) (branch (branch b965.1 b965.2.1) (branch b965.2.2.1 b965.2.2.2))) (branch (branch (branch b969.1 b969.2.1) (branch b969.2.2.1 b969.2.2.2)) (branch (branch b973.1 b973.2.1) (branch b973.2.2.1 b973.2.2.2))))
set_option maxRecDepth 60000 in
private theorem cutGate11570 : wheeled cutRow11570 = true := rowOfRanks r11570 (andYes (andYes w416 w417) (andYes (andYes w418 w419) (andYes (andYes w420 w421) (andYes (andYes w422 w423) (rfl : true = true)))))

private def cutRow12655 : Row := ⟨12655,194573,true,[3, 7, 13, 29, 47, 281, 677, 3163, 6329, 14503],[5, 20249, 45557]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem r12655 : rk cutRow12655 = [112,113] := by decide +kernel
private abbrev k12655 : Nat := 143861195842638841660821
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem e12655 : co cutRow12655 = WiderRankFastCutoff.fastFib 12656 / k12655 := by decide +kernel
private abbrev t12655 := Certified 12656 k12655 194573
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1067 : t12655 1 112 7 9 ∧ t12655 1 112 7 137 ∧ t12655 1 112 7 265 ∧ t12655 1 112 7 393 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1071 : t12655 1 112 7 521 ∧ t12655 1 112 7 649 ∧ t12655 1 112 7 777 ∧ t12655 1 112 7 905 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1075 : t12655 1 112 7 1033 ∧ t12655 1 112 7 1161 ∧ t12655 1 112 7 1289 ∧ t12655 1 112 7 1417 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1079 : t12655 1 112 7 1545 ∧ t12655 1 112 7 1673 ∧ t12655 1 112 7 1801 ∧ t12655 1 112 7 1929 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w478 : qp cutRow12655 1 112 = true := progression_yes e12655 (branch (branch (branch (branch b1067.1 b1067.2.1) (branch b1067.2.2.1 b1067.2.2.2)) (branch (branch b1071.1 b1071.2.1) (branch b1071.2.2.1 b1071.2.2.2))) (branch (branch (branch b1075.1 b1075.2.1) (branch b1075.2.2.1 b1075.2.2.2)) (branch (branch b1079.1 b1079.2.1) (branch b1079.2.2.1 b1079.2.2.2))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1083 : t12655 111 112 7 8 ∧ t12655 111 112 7 136 ∧ t12655 111 112 7 264 ∧ t12655 111 112 7 392 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1087 : t12655 111 112 7 520 ∧ t12655 111 112 7 648 ∧ t12655 111 112 7 776 ∧ t12655 111 112 7 904 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1091 : t12655 111 112 7 1032 ∧ t12655 111 112 7 1160 ∧ t12655 111 112 7 1288 ∧ t12655 111 112 7 1416 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1095 : t12655 111 112 7 1544 ∧ t12655 111 112 7 1672 ∧ t12655 111 112 7 1800 ∧ t12655 111 112 7 1928 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w479 : qp cutRow12655 111 112 = true := progression_yes e12655 (branch (branch (branch (branch b1083.1 b1083.2.1) (branch b1083.2.2.1 b1083.2.2.2)) (branch (branch b1087.1 b1087.2.1) (branch b1087.2.2.1 b1087.2.2.2))) (branch (branch (branch b1091.1 b1091.2.1) (branch b1091.2.2.1 b1091.2.2.2)) (branch (branch b1095.1 b1095.2.1) (branch b1095.2.2.1 b1095.2.2.2))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1099 : t12655 1 226 7 5 ∧ t12655 1 226 7 133 ∧ t12655 1 226 7 261 ∧ t12655 1 226 7 389 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1103 : t12655 1 226 7 517 ∧ t12655 1 226 7 645 ∧ t12655 1 226 7 773 ∧ t12655 1 226 7 901 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w480 : qp cutRow12655 1 226 = true := progression_yes e12655 (branch (branch (branch b1099.1 b1099.2.1) (branch b1099.2.2.1 b1099.2.2.2)) (branch (branch b1103.1 b1103.2.1) (branch b1103.2.2.1 b1103.2.2.2)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1107 : t12655 225 226 7 4 ∧ t12655 225 226 7 132 ∧ t12655 225 226 7 260 ∧ t12655 225 226 7 388 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem b1111 : t12655 225 226 7 516 ∧ t12655 225 226 7 644 ∧ t12655 225 226 7 772 ∧ t12655 225 226 7 900 := ⟨block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel),block_sound (by decide +kernel)⟩
set_option maxRecDepth 60000 in
private theorem w481 : qp cutRow12655 225 226 = true := progression_yes e12655 (branch (branch (branch b1107.1 b1107.2.1) (branch b1107.2.2.1 b1107.2.2.2)) (branch (branch b1111.1 b1111.2.1) (branch b1111.2.2.1 b1111.2.2.2)))
set_option maxRecDepth 60000 in
private theorem cutGate12655 : wheeled cutRow12655 = true := rowOfRanks r12655 (andYes (andYes w478 w479) (andYes (andYes w480 w481) (rfl : true = true)))

theorem allChunkGates : [cutRow9164,cutRow11570,cutRow12655].all wheeled = true := by
  simp only [List.all_cons,List.all_nil,cutGate9164,cutGate11570,cutGate12655,Bool.true_and]

theorem sample9164 : wheeled cutRow9164 = true := cutGate9164
theorem sample11570 : wheeled cutRow11570 = true := cutGate11570
theorem sample12655 : wheeled cutRow12655 = true := cutGate12655

end WiderFibV5PackedPreflight
#print axioms WiderFibV5PackedPreflight.allChunkGates
#print axioms WiderFibV5PackedPreflight.sample9164
#print axioms WiderFibV5PackedPreflight.sample11570
#print axioms WiderFibV5PackedPreflight.sample12655
