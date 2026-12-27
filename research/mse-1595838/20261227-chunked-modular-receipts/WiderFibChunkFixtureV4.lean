import FixedCutoffModularCoreV3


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


namespace WiderFibModularChunkFixture

open WiderFibModularChunks
open WiderRankCutoffWheel (checkProgression)

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

def seen9164 : List Nat := [3,59,157,347,18329]
private def C9164 : Nat := WiderRankStripped.stripMany 64 seen9164 (WiderRankFastCutoff.fastFib 9164)
private theorem r9164 : WiderRankFastCutoff.eligible 9164 64 seen9164 = [29,79] := by decide +kernel
private def K9164 : Nat := 176742569607
private theorem e9164 : C9164 = WiderRankFastCutoff.fastFib 9164 / K9164 := by decide +kernel
private theorem b9164_0_0 : Certified 9164 K9164 18373 1 58 7 18 :=
  block_sound (by decide +kernel)
private theorem b9164_0_1 : Certified 9164 K9164 18373 1 58 7 146 :=
  block_sound (by decide +kernel)
private theorem b9164_0_2 : Certified 9164 K9164 18373 1 58 7 274 :=
  block_sound (by decide +kernel)
private theorem b9164_0_3 : Certified 9164 K9164 18373 1 58 7 402 :=
  block_sound (by decide +kernel)
private theorem p9164_0 : checkProgression C9164 30030 1001 18373 1 58 = true :=
  progression_yes e9164 (branch (branch b9164_0_0 b9164_0_1) (branch b9164_0_2 b9164_0_3))
private theorem b9164_1_0 : Certified 9164 K9164 18373 57 58 7 17 :=
  block_sound (by decide +kernel)
private theorem b9164_1_1 : Certified 9164 K9164 18373 57 58 7 145 :=
  block_sound (by decide +kernel)
private theorem b9164_1_2 : Certified 9164 K9164 18373 57 58 7 273 :=
  block_sound (by decide +kernel)
private theorem b9164_1_3 : Certified 9164 K9164 18373 57 58 7 401 :=
  block_sound (by decide +kernel)
private theorem p9164_1 : checkProgression C9164 30030 1001 18373 57 58 = true :=
  progression_yes e9164 (branch (branch b9164_1_0 b9164_1_1) (branch b9164_1_2 b9164_1_3))
private theorem b9164_2_0 : Certified 9164 K9164 18373 1 158 7 7 :=
  block_sound (by decide +kernel)
private theorem p9164_2 : checkProgression C9164 30030 1001 18373 1 158 = true :=
  progression_yes e9164 b9164_2_0
private theorem b9164_3_0 : Certified 9164 K9164 18373 157 158 7 6 :=
  block_sound (by decide +kernel)
private theorem p9164_3 : checkProgression C9164 30030 1001 18373 157 158 = true :=
  progression_yes e9164 b9164_3_0
theorem sample9164 : WiderRankFastCutoff.checks 9164 64 1001 18373 30030 seen9164 = true := by
  change ((WiderRankFastCutoff.eligible 9164 64 seen9164).all (fun r =>
    checkProgression C9164 30030 1001 18373 1 (WiderRankPositiveAP.step 9164 r) &&
    checkProgression C9164 30030 1001 18373 (WiderRankPositiveAP.minusAnchor 9164 r)
      (WiderRankPositiveAP.step 9164 r))) = true
  rw [r9164]
  change ((checkProgression C9164 30030 1001 18373 1 58 && checkProgression C9164 30030 1001 18373 57 58) && ((checkProgression C9164 30030 1001 18373 1 158 && checkProgression C9164 30030 1001 18373 157 158) && true)) = true
  simp only [p9164_0,p9164_1,p9164_2,p9164_3,Bool.true_and]

def seen12655 : List Nat := [3,7,13,29,47,281,677,3163,6329,14503]
private def C12655 : Nat := WiderRankStripped.stripMany 64 seen12655 (WiderRankFastCutoff.fastFib 12656)
private theorem r12655 : WiderRankFastCutoff.eligible 12656 64 seen12655 = [112,113] := by decide +kernel
private def K12655 : Nat := 143861195842638841660821
private theorem e12655 : C12655 = WiderRankFastCutoff.fastFib 12656 / K12655 := by decide +kernel
private theorem b12655_0_0 : Certified 12656 K12655 194573 1 112 7 9 :=
  block_sound (by decide +kernel)
private theorem b12655_0_1 : Certified 12656 K12655 194573 1 112 7 137 :=
  block_sound (by decide +kernel)
private theorem b12655_0_2 : Certified 12656 K12655 194573 1 112 7 265 :=
  block_sound (by decide +kernel)
private theorem b12655_0_3 : Certified 12656 K12655 194573 1 112 7 393 :=
  block_sound (by decide +kernel)
private theorem b12655_0_4 : Certified 12656 K12655 194573 1 112 7 521 :=
  block_sound (by decide +kernel)
private theorem b12655_0_5 : Certified 12656 K12655 194573 1 112 7 649 :=
  block_sound (by decide +kernel)
private theorem b12655_0_6 : Certified 12656 K12655 194573 1 112 7 777 :=
  block_sound (by decide +kernel)
private theorem b12655_0_7 : Certified 12656 K12655 194573 1 112 7 905 :=
  block_sound (by decide +kernel)
private theorem b12655_0_8 : Certified 12656 K12655 194573 1 112 7 1033 :=
  block_sound (by decide +kernel)
private theorem b12655_0_9 : Certified 12656 K12655 194573 1 112 7 1161 :=
  block_sound (by decide +kernel)
private theorem b12655_0_10 : Certified 12656 K12655 194573 1 112 7 1289 :=
  block_sound (by decide +kernel)
private theorem b12655_0_11 : Certified 12656 K12655 194573 1 112 7 1417 :=
  block_sound (by decide +kernel)
private theorem b12655_0_12 : Certified 12656 K12655 194573 1 112 7 1545 :=
  block_sound (by decide +kernel)
private theorem b12655_0_13 : Certified 12656 K12655 194573 1 112 7 1673 :=
  block_sound (by decide +kernel)
private theorem b12655_0_14 : Certified 12656 K12655 194573 1 112 7 1801 :=
  block_sound (by decide +kernel)
private theorem b12655_0_15 : Certified 12656 K12655 194573 1 112 7 1929 :=
  block_sound (by decide +kernel)
private theorem p12655_0 : checkProgression C12655 30030 1001 194573 1 112 = true :=
  progression_yes e12655 (branch (branch (branch (branch b12655_0_0 b12655_0_1) (branch b12655_0_2 b12655_0_3)) (branch (branch b12655_0_4 b12655_0_5) (branch b12655_0_6 b12655_0_7))) (branch (branch (branch b12655_0_8 b12655_0_9) (branch b12655_0_10 b12655_0_11)) (branch (branch b12655_0_12 b12655_0_13) (branch b12655_0_14 b12655_0_15))))
private theorem b12655_1_0 : Certified 12656 K12655 194573 111 112 7 8 :=
  block_sound (by decide +kernel)
private theorem b12655_1_1 : Certified 12656 K12655 194573 111 112 7 136 :=
  block_sound (by decide +kernel)
private theorem b12655_1_2 : Certified 12656 K12655 194573 111 112 7 264 :=
  block_sound (by decide +kernel)
private theorem b12655_1_3 : Certified 12656 K12655 194573 111 112 7 392 :=
  block_sound (by decide +kernel)
private theorem b12655_1_4 : Certified 12656 K12655 194573 111 112 7 520 :=
  block_sound (by decide +kernel)
private theorem b12655_1_5 : Certified 12656 K12655 194573 111 112 7 648 :=
  block_sound (by decide +kernel)
private theorem b12655_1_6 : Certified 12656 K12655 194573 111 112 7 776 :=
  block_sound (by decide +kernel)
private theorem b12655_1_7 : Certified 12656 K12655 194573 111 112 7 904 :=
  block_sound (by decide +kernel)
private theorem b12655_1_8 : Certified 12656 K12655 194573 111 112 7 1032 :=
  block_sound (by decide +kernel)
private theorem b12655_1_9 : Certified 12656 K12655 194573 111 112 7 1160 :=
  block_sound (by decide +kernel)
private theorem b12655_1_10 : Certified 12656 K12655 194573 111 112 7 1288 :=
  block_sound (by decide +kernel)
private theorem b12655_1_11 : Certified 12656 K12655 194573 111 112 7 1416 :=
  block_sound (by decide +kernel)
private theorem b12655_1_12 : Certified 12656 K12655 194573 111 112 7 1544 :=
  block_sound (by decide +kernel)
private theorem b12655_1_13 : Certified 12656 K12655 194573 111 112 7 1672 :=
  block_sound (by decide +kernel)
private theorem b12655_1_14 : Certified 12656 K12655 194573 111 112 7 1800 :=
  block_sound (by decide +kernel)
private theorem b12655_1_15 : Certified 12656 K12655 194573 111 112 7 1928 :=
  block_sound (by decide +kernel)
private theorem p12655_1 : checkProgression C12655 30030 1001 194573 111 112 = true :=
  progression_yes e12655 (branch (branch (branch (branch b12655_1_0 b12655_1_1) (branch b12655_1_2 b12655_1_3)) (branch (branch b12655_1_4 b12655_1_5) (branch b12655_1_6 b12655_1_7))) (branch (branch (branch b12655_1_8 b12655_1_9) (branch b12655_1_10 b12655_1_11)) (branch (branch b12655_1_12 b12655_1_13) (branch b12655_1_14 b12655_1_15))))
private theorem b12655_2_0 : Certified 12656 K12655 194573 1 226 7 5 :=
  block_sound (by decide +kernel)
private theorem b12655_2_1 : Certified 12656 K12655 194573 1 226 7 133 :=
  block_sound (by decide +kernel)
private theorem b12655_2_2 : Certified 12656 K12655 194573 1 226 7 261 :=
  block_sound (by decide +kernel)
private theorem b12655_2_3 : Certified 12656 K12655 194573 1 226 7 389 :=
  block_sound (by decide +kernel)
private theorem b12655_2_4 : Certified 12656 K12655 194573 1 226 7 517 :=
  block_sound (by decide +kernel)
private theorem b12655_2_5 : Certified 12656 K12655 194573 1 226 7 645 :=
  block_sound (by decide +kernel)
private theorem b12655_2_6 : Certified 12656 K12655 194573 1 226 7 773 :=
  block_sound (by decide +kernel)
private theorem b12655_2_7 : Certified 12656 K12655 194573 1 226 7 901 :=
  block_sound (by decide +kernel)
private theorem p12655_2 : checkProgression C12655 30030 1001 194573 1 226 = true :=
  progression_yes e12655 (branch (branch (branch b12655_2_0 b12655_2_1) (branch b12655_2_2 b12655_2_3)) (branch (branch b12655_2_4 b12655_2_5) (branch b12655_2_6 b12655_2_7)))
private theorem b12655_3_0 : Certified 12656 K12655 194573 225 226 7 4 :=
  block_sound (by decide +kernel)
private theorem b12655_3_1 : Certified 12656 K12655 194573 225 226 7 132 :=
  block_sound (by decide +kernel)
private theorem b12655_3_2 : Certified 12656 K12655 194573 225 226 7 260 :=
  block_sound (by decide +kernel)
private theorem b12655_3_3 : Certified 12656 K12655 194573 225 226 7 388 :=
  block_sound (by decide +kernel)
private theorem b12655_3_4 : Certified 12656 K12655 194573 225 226 7 516 :=
  block_sound (by decide +kernel)
private theorem b12655_3_5 : Certified 12656 K12655 194573 225 226 7 644 :=
  block_sound (by decide +kernel)
private theorem b12655_3_6 : Certified 12656 K12655 194573 225 226 7 772 :=
  block_sound (by decide +kernel)
private theorem b12655_3_7 : Certified 12656 K12655 194573 225 226 7 900 :=
  block_sound (by decide +kernel)
private theorem p12655_3 : checkProgression C12655 30030 1001 194573 225 226 = true :=
  progression_yes e12655 (branch (branch (branch b12655_3_0 b12655_3_1) (branch b12655_3_2 b12655_3_3)) (branch (branch b12655_3_4 b12655_3_5) (branch b12655_3_6 b12655_3_7)))
theorem sample12655 : WiderRankFastCutoff.checks 12656 64 1001 194573 30030 seen12655 = true := by
  change ((WiderRankFastCutoff.eligible 12656 64 seen12655).all (fun r =>
    checkProgression C12655 30030 1001 194573 1 (WiderRankPositiveAP.step 12656 r) &&
    checkProgression C12655 30030 1001 194573 (WiderRankPositiveAP.minusAnchor 12656 r)
      (WiderRankPositiveAP.step 12656 r))) = true
  rw [r12655]
  change ((checkProgression C12655 30030 1001 194573 1 112 && checkProgression C12655 30030 1001 194573 111 112) && ((checkProgression C12655 30030 1001 194573 1 226 && checkProgression C12655 30030 1001 194573 225 226) && true)) = true
  simp only [p12655_0,p12655_1,p12655_2,p12655_3,Bool.true_and]


end WiderFibModularChunkFixture

#print axioms WiderFibModularChunks.residue_eq
#print axioms WiderFibModularChunks.block_sound
#print axioms WiderFibModularChunks.branch
#print axioms WiderFibModularChunks.progression_yes
#print axioms WiderFibModularChunkFixture.sample9164
#print axioms WiderFibModularChunkFixture.sample12655
