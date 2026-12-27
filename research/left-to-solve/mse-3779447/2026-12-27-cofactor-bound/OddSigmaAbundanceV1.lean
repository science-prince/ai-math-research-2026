import Lean

/-!
An integer-only abundance certificate for lists split into blocks.
In the paper application the blocks are dyadic groups of distinct primes
q ≡ 1 modulo 2ℓ, where ℓ is the prime geometric-sum length 2a+1.
There may be a single exceptional prime ℓ. The Mathlib sigma extraction
and the prime-order number theory are not formalized in this module.
-/
namespace OddSigmaAbundanceV1

def num (L : List Nat) : Nat := (L.map (fun q => q-1)).prod
def den (L : List Nat) : Nat := L.prod

theorem num_le_den (L : List Nat) : num L ≤ den L := by
  induction L with
  | nil => decide
  | cons q L ih =>
    change (q-1)*num L ≤ q*den L
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- B bounds every individual reciprocal by 1/B. -/
theorem deficit (B : Nat) (L : List Nat) (hB : 0 < B)
    (hs : ∀ q ∈ L, B ≤ q) :
    B*den L ≤ B*num L + L.length*den L := by
  induction L with
  | nil => simp [den, num]
  | cons q L ih =>
    have hq : B ≤ q := hs q (by simp)
    have hi := ih (fun x hx => hs x (by simp [hx]))
    have hu := Nat.mul_le_mul_right (q-1) hi
    have hl := Nat.mul_le_mul_right (den L) hq
    have hg : L.length * den L * (q-1) ≤ L.length * (q * den L) := calc
      L.length * den L * (q-1) ≤ L.length * den L * q :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = L.length * (q * den L) := by grind
    change B*(q*den L) ≤ B*((q-1)*num L) + (L.length+1)*(q*den L)
    calc
      B*(q*den L) = B*den L*(q-1) + B*den L := by
        have he : q-1+1 = q := Nat.sub_add_cancel (by omega)
        calc
          B*(q*den L) = B*((q-1+1)*den L) := by rw [he]
          _ = B*den L*(q-1) + B*den L := by grind
      _ ≤ (B*num L+L.length*den L)*(q-1) + q*den L := Nat.add_le_add hu hl
      _ = B*((q-1)*num L) + (L.length*den L*(q-1) + q*den L) := by grind
      _ ≤ B*((q-1)*num L) + (L.length*(q*den L) + q*den L) :=
        Nat.add_le_add_left (Nat.add_le_add_right hg _) _
      _ = B*((q-1)*num L) + (L.length+1)*(q*den L) := by grind

/-- If at most w entries are each ≥Bw, the entire block costs at most 1/B. -/
theorem blockCap (B w : Nat) (L : List Nat) (hB : 0 < B) (hw : 0 < w)
    (hLen : L.length ≤ w) (hs : ∀ q ∈ L, B*w ≤ q) :
    B*den L ≤ B*num L + den L := by
  have h := deficit (B*w) L (Nat.mul_pos hB hw) hs
  have hu := Nat.mul_le_mul_right (den L) hLen
  have hh : w*(B*den L) ≤ w*(B*num L + den L) := calc
    w*(B*den L) = (B*w)*den L := by grind
    _ ≤ (B*w)*num L + L.length*den L := h
    _ ≤ (B*w)*num L + w*den L := Nat.add_le_add_left hu _
    _ = w*(B*num L + den L) := by grind
  exact Nat.le_of_mul_le_mul_left hh hw

def prodNum : List (List Nat) → Nat
  | [] => 1
  | B :: Bs => num B * prodNum Bs

def prodDen : List (List Nat) → Nat
  | [] => 1
  | B :: Bs => den B * prodDen Bs

/-- Composition does not assume equal block sizes or equally spaced entries. -/
theorem combine (L : List (List Nat)) (B : Nat) (hB : 0 < B)
    (h : ∀ xs ∈ L, ∃ w, 0 < w ∧ xs.length ≤ w ∧ ∀ q ∈ xs, B*w ≤ q) :
    B*prodDen L ≤ B*prodNum L + L.length*prodDen L := by
  induction L with
  | nil => simp [prodDen, prodNum]
  | cons xs L ih =>
    obtain ⟨w, hw, hlen, hxs⟩ := h xs (by simp)
    have h1 := blockCap B w xs hB hw hlen hxs
    have h2 := ih (fun ys hy => h ys (by simp [hy]))
    have h3 := num_le_den xs
    change B*(den xs*prodDen L) ≤ B*(num xs*prodNum L)+(L.length+1)*(den xs*prodDen L)
    calc
      B*(den xs*prodDen L) = (B*den xs)*prodDen L := by grind
      _ ≤ (B*num xs+den xs)*prodDen L := Nat.mul_le_mul_right _ h1
      _ = num xs*(B*prodDen L)+den xs*prodDen L := by grind
      _ ≤ num xs*(B*prodNum L+L.length*prodDen L)+den xs*prodDen L :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
      _ = B*(num xs*prodNum L)+L.length*prodDen L*num xs+den xs*prodDen L := by grind
      _ ≤ B*(num xs*prodNum L)+L.length*prodDen L*den xs+den xs*prodDen L :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _) _
      _ = B*(num xs*prodNum L)+(L.length+1)*(den xs*prodDen L) := by grind

theorem globalCap (a : Nat) (L : List (List Nat)) (ha : 1 ≤ a)
    (hlen : L.length ≤ a+1)
    (h : ∀ xs ∈ L, ∃ w, 0 < w ∧ xs.length ≤ w ∧ ∀ q ∈ xs, (4*a+2)*w ≤ q) :
    2 * prodDen L ≤ 3 * prodNum L := by
  let B := 4*a+2
  have hB : 0 < B := by dsimp [B]; omega
  have hB3 : 3*L.length ≤ B := by dsimp [B]; omega
  have h1 := combine L B hB h
  have h2 := Nat.mul_le_mul_left 3 h1
  have h3 := Nat.mul_le_mul_right (prodDen L) hB3
  have h4 : B*(2*prodDen L)+B*prodDen L ≤ B*(3*prodNum L)+B*prodDen L := calc
    B*(2*prodDen L)+B*prodDen L = 3*(B*prodDen L) := by grind
    _ ≤ 3*(B*prodNum L + L.length*prodDen L) := h2
    _ = B*(3*prodNum L)+(3*L.length)*prodDen L := by grind
    _ ≤ B*(3*prodNum L)+B*prodDen L := Nat.add_le_add_left h3 _
  exact Nat.le_of_mul_le_mul_left (show B*(2*prodDen L) ≤ B*(3*prodNum L) by omega) hB

/-- The only possible exceptional prime ℓ costs at most 5/4. -/
theorem withExceptional (P S ell : Nat) (h : 2*P ≤ 3*S) (hell : 5 ≤ ell) :
    8*(ell*P) ≤ 15*((ell-1)*S) := by
  have hell' : 4*ell ≤ 5*(ell-1) := by omega
  have hu := Nat.mul_le_mul hell' h
  calc
    8*(ell*P) = (4*ell)*(2*P) := by grind
    _ ≤ (5*(ell-1))*(3*S) := hu
    _ = 15*((ell-1)*S) := by grind

/-- The original equation, at Q=p^a with p≥3 and a≥2, demands abundance >15/8. -/
theorem primePowerTargetGap (p Q : Int) (hp : 3 ≤ p) (hQ : 9 ≤ Q) :
    15*(p*Q*Q-1) < 16*Q*(p*Q-1) := by
  have h1 : 27 ≤ p*Q := calc
    27 = 3*9 := by decide
    _ ≤ p*9 := Int.mul_le_mul_of_nonneg_right hp (by decide)
    _ ≤ p*Q := Int.mul_le_mul_of_nonneg_left hQ (by omega)
  have h2 : 0 ≤ Q*(p*Q-16) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 16*Q*(p*Q-1) = 15*(p*Q*Q-1) + Q*(p*Q-16)+15 := by grind
  omega

end OddSigmaAbundanceV1

#print axioms OddSigmaAbundanceV1.num_le_den
#print axioms OddSigmaAbundanceV1.deficit
#print axioms OddSigmaAbundanceV1.blockCap
#print axioms OddSigmaAbundanceV1.combine
#print axioms OddSigmaAbundanceV1.globalCap
#print axioms OddSigmaAbundanceV1.withExceptional
#print axioms OddSigmaAbundanceV1.primePowerTargetGap
