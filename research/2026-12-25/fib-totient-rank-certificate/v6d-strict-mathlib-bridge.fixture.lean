import Mathlib.Data.Nat.Totient
namespace V6IntegerMathlibBridge
open Finset
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def Info (B cap f : ℕ) (L : List ℕ) : Prop :=
  0 < f ∧ f < (B + 1) ^ (cap + 1) ∧ L.Nodup ∧ (∀ p ∈ L, 1 ≤ p) ∧
    f.primeFactors.filter (fun p => p ≤ B) = L.toFinset


private theorem tail_card_le {B cap f : ℕ} (hB : 0 < B) (hf : 0 < f)
    (hb : f < (B + 1) ^ (cap + 1)) :
    (f.primeFactors.filter (fun p => ¬ p ≤ B)).card ≤ cap := by
  set s := f.primeFactors.filter (fun p => ¬ p ≤ B)
  have h1 : (B + 1) ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id (B + 1) (fun p hp => Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hp).2))
  have h2 : ∏ p ∈ s, p ∣ f :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd f)
  have hs : (B + 1) ^ s.card < (B + 1) ^ (cap + 1) :=
    h1.trans_lt ((Nat.le_of_dvd hf h2).trans_lt hb)
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (Nat.succ_lt_succ hB)).mp hs)



private def numer (s : List Nat) : Nat := (s.map (fun p => p - 1)).prod

/-- Exact multiplication-only version of the Euler-factor / Bernoulli tail estimate. -/
private theorem naturalTail (b : Nat) (s : List Nat)
    (hs : ∀ p ∈ s, 0 < p ∧ b ≤ p) :
    b * s.prod ≤ b * numer s + s.length * s.prod := by
  induction s with
  | nil => simp [numer]
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    have hi := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    let D := s.prod
    let N := numer s
    let t := s.length
    change b * (a * D) ≤ b * ((a - 1) * N) + (t + 1) * (a * D)
    have le₀ : (a - 1) * (b * D) ≤ (a - 1) * (b * N + t * D) :=
      Nat.mul_le_mul_left _ hi
    have le₁ : (a - 1) * (t * D) + b * D ≤ (t + 1) * (a * D) := by
      calc
        _ ≤ a * (t * D) + a * D :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ ha.2)
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    calc
      b * (a * D) = (a - 1) * (b * D) + b * D := by
        calc
          _ = a * (b * D) := Nat.mul_left_comm b a D
          _ = ((a - 1) + 1) * (b * D) :=
            congrArg (fun c => c * (b * D)) (Nat.sub_add_cancel (Nat.one_le_of_lt ha.1)).symm
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (a - 1) * (b * N + t * D) + b * D := Nat.add_le_add_right le₀ _
      _ = b * ((a - 1) * N) + ((a - 1) * (t * D) + b * D) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ _ := Nat.add_le_add_left le₁ _

private theorem naturalTail_cap (b cap : Nat) (s : List Nat)
    (hs : ∀ p ∈ s, 0 < p ∧ b ≤ p) (hcap : s.length ≤ cap) :
    b * s.prod ≤ b * numer s + cap * s.prod :=
  Nat.le_trans (naturalTail b s hs) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcap) _)



/-- Given the cleared-denominator Euler identity, deleting factors bounded by 1 gives an upper bound. -/
private theorem eulerScaledUpper {A P T phiD : Nat} (hp : 0 < P)
    (he : phiD * P = A * T) (ht : T ≤ P) : phiD ≤ A :=
  Nat.le_of_mul_le_mul_right (he.symm ▸ Nat.mul_le_mul_left A ht) hp

/-- Cleared-denominator lower bound with the linear counting error. -/
private theorem eulerScaledLower {q cap A P T phiD : Nat} (hp : 0 < P)
    (he : phiD * P = A * T) (ht : q * P ≤ q * T + cap * P) :
    q * A ≤ q * phiD + cap * A := by
  apply Nat.le_of_mul_le_mul_right ?_ hp
  calc
    (q * A) * P = A * (q * P) := by ac_rfl
    _ ≤ A * (q * T + cap * P) := Nat.mul_le_mul_left _ ht
    _ = q * (A * T) + (cap * A) * P := by rw [Nat.mul_add]; ac_rfl
    _ = (q * phiD + cap * A) * P := by rw [← he, Nat.add_mul]; ac_rfl

/-- If real totients are equal, the strict test on cross-multiplied front Euler data is impossible. -/
private theorem linearContraNat {q cap A V Du Dv phiU phiV : Nat}
    (hu : phiU * Du ≤ A)
    (hv : q * V ≤ q * (phiV * Dv) + cap * V)
    (hf : q * (A * Dv) + cap * (V * Du) < q * (V * Du)) :
    phiU ≠ phiV := by
  intro he
  have bound : q * (V * Du) ≤ q * (A * Dv) + cap * (V * Du) := by
    calc
      q * (V * Du) = (q * V) * Du := (Nat.mul_assoc _ _ _).symm
      _ ≤ (q * (phiV * Dv) + cap * V) * Du := Nat.mul_le_mul_right _ hv
      _ = q * ((phiU * Du) * Dv) + cap * (V * Du) := by rw [Nat.add_mul, ← he]; ac_rfl
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left q (Nat.mul_le_mul_right Dv hu)) _
  exact (Nat.not_lt_of_ge bound) hf




private def TailProd (B f : ℕ) : ℕ :=
  ∏ p ∈ f.primeFactors.filter (fun p => ¬ p ≤ B), p

private def TailNumer (B f : ℕ) : ℕ :=
  ∏ p ∈ f.primeFactors.filter (fun p => ¬ p ≤ B), (p - 1)

private theorem tailProd_pos (B f : ℕ) : 0 < TailProd B f := by
  unfold TailProd
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)

private theorem tailNumer_le (B f : ℕ) : TailNumer B f ≤ TailProd B f := by
  unfold TailNumer TailProd
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)

private theorem integerEuler {B cap f : ℕ} {L : List ℕ} (h : Info B cap f L) :
    (f.totient * L.prod) * TailProd B f = (f * numer L) * TailNumer B f := by
  obtain ⟨_,_,hnd,_,hset⟩ := h
  let small := f.primeFactors.filter (fun p => p ≤ B)
  have hp : (∏ p ∈ small, p) = L.prod := by
    dsimp only [small]
    rw [hset, List.prod_toFinset _ hnd]; simp
  have hn : (∏ p ∈ small, (p - 1)) = numer L := by
    dsimp only [small,numer]
    rw [hset, List.prod_toFinset _ hnd]
  have hProd : L.prod * TailProd B f = ∏ p ∈ f.primeFactors, p := by
    rw [← hp]
    exact Finset.prod_filter_mul_prod_filter_not f.primeFactors (fun p => p ≤ B) id
  have hNumer : numer L * TailNumer B f = ∏ p ∈ f.primeFactors, (p - 1) := by
    rw [← hn]
    exact Finset.prod_filter_mul_prod_filter_not f.primeFactors (fun p => p ≤ B) (fun p => p - 1)
  calc
    (f.totient * L.prod) * TailProd B f = f.totient * (L.prod * TailProd B f) := Nat.mul_assoc _ _ _
    _ = f.totient * (∏ p ∈ f.primeFactors, p) := congrArg (fun t => f.totient * t) hProd
    _ = f * (∏ p ∈ f.primeFactors, (p - 1)) := Nat.totient_mul_prod_primeFactors _
    _ = f * (numer L * TailNumer B f) := congrArg (fun t => f * t) hNumer.symm
    _ = (f * numer L) * TailNumer B f := (Nat.mul_assoc _ _ _).symm

private theorem natThetaUpper {B cap f : ℕ} {L : List ℕ}
    (h : Info B cap f L) : f.totient * L.prod ≤ f * numer L :=
  eulerScaledUpper (tailProd_pos B f) (integerEuler h) (tailNumer_le B f)

private theorem natThetaLower {B cap f : ℕ} {L : List ℕ} (hB : 0 < B)
    (h : Info B cap f L) :
    (B + 1) * (f * numer L) ≤ (B + 1) * (f.totient * L.prod) + cap * (f * numer L) := by
  let s := f.primeFactors.filter (fun p => ¬ p ≤ B)
  have hLength : s.toList.length ≤ cap := by
    rw [Finset.length_toList]
    exact tail_card_le hB h.1 h.2.1
  have hs : ∀ p ∈ s.toList, 0 < p ∧ B + 1 ≤ p := by
    intro p hp
    have hmem := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    exact ⟨(Nat.prime_of_mem_primeFactors hmem.1).pos, Nat.succ_le_of_lt (lt_of_not_ge hmem.2)⟩
  have H := naturalTail_cap (B + 1) cap s.toList hs hLength
  have H' : (B + 1) * TailProd B f ≤ (B + 1) * TailNumer B f + cap * TailProd B f := by
    simpa only [numer, Finset.prod_toList, Finset.prod_map_toList, TailProd, TailNumer, s] using H
  exact eulerScaledLower (tailProd_pos B f) (integerEuler h) H'

private def linearGap (B cap fu fv : ℕ) (Lu Lv : List ℕ) : Bool :=
  let X := fu * (Lu.map (fun p => p - 1)).prod * Lv.prod
  let Y := fv * (Lv.map (fun p => p - 1)).prod * Lu.prod
  decide ((B + 1) * X + cap * Y < (B + 1) * Y)

private theorem linearGap_sound {B capU capV fu fv : ℕ} {Lu Lv : List ℕ} (hB : 0 < B)
    (hu : Info B capU fu Lu) (hv : Info B capV fv Lv)
    (ht : linearGap B capV fu fv Lu Lv = true) : fu.totient ≠ fv.totient := by
  have ht' : (B + 1) * ((fu * numer Lu) * Lv.prod) + capV * ((fv * numer Lv) * Lu.prod) <
      (B + 1) * ((fv * numer Lv) * Lu.prod) := of_decide_eq_true ht
  exact linearContraNat (natThetaUpper hu) (natThetaLower hB hv) ht'


#print axioms integerEuler
#print axioms natThetaUpper
#print axioms natThetaLower
#print axioms linearGap_sound
end V6IntegerMathlibBridge
