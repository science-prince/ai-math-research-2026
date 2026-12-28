import Lean
local notation "ℕ" => Nat
local notation "ℤ" => Int
-- Exact recursion from mathlib4/Mathlib/Data/Nat/Find.lean,
-- included here solely to replay the unmodified catalogue definitions with Lean core.
def Nat.findGreatest (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n + 1 => if P (n + 1) then n + 1 else Nat.findGreatest P n

private theorem fg_spec {P : Nat → Prop} [DecidablePred P] (h0 : P 0) :
    ∀ n, P (Nat.findGreatest P n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Nat.findGreatest]
    split
    · assumption
    · exact ih

private theorem fg_max {P : Nat → Prop} [DecidablePred P] :
    ∀ n m, m ≤ n → P m → m ≤ Nat.findGreatest P n := by
  intro n
  induction n with
  | zero => intro m hm _; simpa [Nat.findGreatest] using hm
  | succ n ih =>
    intro m hm h
    rw [Nat.findGreatest]
    split
    · exact hm
    · rename_i hn
      have hne : m ≠ n+1 := fun he => hn (he ▸ h)
      exact ih m (by omega) h

/-!
# A271082: existence of the `(3x + 1)`-polynomials

Source: https://oeis.org/A271082
Credit: @markbentzjr

A271082 is the triangle of coefficients of the `(3x + 1)`-polynomials. For an odd positive
integer `x`, one follows the accelerated Collatz trajectory in which every factor of `2` is
removed from `3 * x + 1` at each step. If the trajectory reaches `1`, the recorded division
exponents determine the coefficients displayed in the OEIS examples. The open content needed
for these polynomials to exist for every odd positive input is therefore the odd-input form of
the Collatz termination conjecture.

Conventions:
- `twoAdicExponent n` is the exact exponent of the largest power of `2` dividing `n` (with the
  totalized value `0` at `n = 0`; only positive arguments occur here).
- `compressedOddStep` is the fully accelerated odd Collatz step `(3 * x + 1) / 2 ^ e`, where
  `e` is that exact exponent. This is the iteration used in the OEIS examples, not the milder
  map dividing only one factor of `2`.
- An exponent trail ends immediately when `1` is first reached. Thus trailing spurious iterations
  of the fixed point `1` are not allowed.
- `coefficientsFromTrail` lists polynomial coefficients from the leading term downward. The
  input `x = 1` is the exceptional row `z - 3`, exactly as displayed on the OEIS page. For
  `x ≠ 1` and exponents `[e₁, ..., eₚ]`, the leading coefficient is `x`; for `1 ≤ j < p`, the
  coefficient in position `j` is `2 ^ (e₁ + ... + e_{j-1})` (with the empty sum `0` at `j = 1`);
  and the constant term is `2 ^ (e₁ + ... + e_{p-1}) - 2 ^ (e₁ + ... + eₚ)`.
  This is the ordering consistently shown by the OEIS examples and Maple program; the prose's
  compressed general-shape formula is ambiguous.
- The first conjunct of the main theorem is the Collatz termination content. The second conjunct
  is the displayed factor-at-`3` property of the resulting polynomial, written as evaluation at
  `3` rather than as a separate divisibility assertion.
-/

namespace OMA.S_oeis_a271082

/-- The exponent of the largest power of `2` dividing `n`, totalized to `0` at `n = 0`. -/
def twoAdicExponent (n : ℕ) : ℕ :=
  Nat.findGreatest (fun e => 2 ^ e ∣ n) n

/-- The fully accelerated Collatz step used to produce the odd trajectory. -/
def compressedOddStep (x : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ twoAdicExponent (3 * x + 1)

/-- `es` is the exact list of division exponents along the accelerated odd Collatz trajectory
of `x`, stopping at the first arrival at `1`. -/
def IsExponentTrail : ℕ → List ℕ → Prop
  | x, [] => x = 1
  | x, e :: es =>
      x ≠ 1 ∧ e = twoAdicExponent (3 * x + 1) ∧
        IsExponentTrail (compressedOddStep x) es

/-- The coefficients, from highest to lowest degree, of the `(3x + 1)`-polynomial determined
by an exponent trail. -/
def coefficientsFromTrail (x : ℕ) (es : List ℕ) : List ℤ :=
  if x = 1 then
    [1, -3]
  else
    let p := es.length
    (List.range (p + 1)).map fun j =>
      if j = 0 then
        (x : ℤ)
      else if j = p then
        (2 : ℤ) ^ (es.dropLast.sum) - (2 : ℤ) ^ (es.sum)
      else
        (2 : ℤ) ^ ((es.take (j - 1)).sum)

/-- Horner evaluation of a polynomial whose coefficients are listed from highest to lowest
degree. -/
def evalHighToLowAux (z : ℤ) : List ℤ → ℤ → ℤ
  | [], acc => acc
  | c :: cs, acc => evalHighToLowAux z cs (acc * z + c)

/-- Evaluate a high-to-low coefficient list at `z`. -/
def evalHighToLow (coeffs : List ℤ) (z : ℤ) : ℤ :=
  evalHighToLowAux z coeffs 0

end OMA.S_oeis_a271082
namespace A271082
open OMA.S_oeis_a271082

theorem twoAdic_pow_dvd (n : Nat) : 2 ^ twoAdicExponent n ∣ n := by
  unfold twoAdicExponent
  exact fg_spec (P := fun e => 2 ^ e ∣ n) (by simp) n

theorem product_step (x : Nat) :
    2 ^ twoAdicExponent (3*x+1) * compressedOddStep x = 3*x+1 :=
  Nat.mul_div_cancel' (twoAdic_pow_dvd (3*x+1))

theorem odd_step (x : Nat) : compressedOddStep x % 2 = 1 := by
  let e := twoAdicExponent (3*x+1)
  let y := compressedOddStep x
  have hmul : 2^e*y=3*x+1 := product_step x
  by_cases h : y%2=1
  · exact h
  · have hd : 2∣y := Nat.dvd_of_mod_eq_zero (Nat.mod_two_not_eq_one.mp h)
    obtain ⟨k,hk⟩ := hd
    have happ : 2^(e+1)∣3*x+1 := by
      refine ⟨k,?_⟩
      rw [←hmul,hk,Nat.pow_succ,Nat.mul_assoc]
    have hp : e+1 ≤ 3*x+1 :=
      Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_dvd (by omega) happ)
    have hm : e+1 ≤ e := fg_max (P := fun i => 2^i∣3*x+1) _ _ hp happ
    omega

def tailCoeffs (s : Nat) : List Nat → List Int
  | [] => []
  | [e] => [2^s - 2^(s+e)]
  | e::f::es => 2^s :: tailCoeffs (s+e) (f::es)

theorem tailCoeffs_eq (s : Nat) (es : List Nat) :
    tailCoeffs s es = (List.range es.length).map (fun j =>
      if j+1 = es.length
      then (2 : Int)^(s+es.dropLast.sum) - (2 : Int)^(s+es.sum)
      else (2 : Int) ^ (s+(es.take j).sum)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => simp [tailCoeffs,List.range_succ_eq_map]
    | cons f es =>
      rw [tailCoeffs,List.length_cons,List.range_succ_eq_map]
      simp only [List.map_cons, List.take_zero, List.sum_nil,
        Nat.add_zero, List.length_cons, Nat.succ.injEq,
        Nat.zero_ne_add_one, ↓reduceIte, List.map_map]
      congr 1
      rw [ih]
      apply List.map_congr_left
      intro j hj
      simp [List.take_succ_cons, List.dropLast, Nat.add_assoc]

theorem official_coeffs {x : Nat} {es : List Nat} (hx : x≠1) :
    coefficientsFromTrail x es = (x:Int) :: tailCoeffs 0 es := by
  rw [coefficientsFromTrail, if_neg hx]
  dsimp only
  rw [List.range_succ_eq_map]
  simp [tailCoeffs_eq,Function.comp_def]

private theorem eval_shift (z : Int) (cs : List Int) (a b : Int) :
    evalHighToLowAux z cs a =
      evalHighToLowAux z cs b + (a-b) * z^cs.length := by
  induction cs generalizing a b with
  | nil => simp [evalHighToLowAux]; omega
  | cons c cs ih =>
    simp only [evalHighToLowAux,List.length_cons,Int.pow_succ]
    rw [ih (a*z+c) (b*z+c)]
    grind

theorem factor_aux {x : Nat} {es : List Nat} (h : IsExponentTrail x es) (hne : es ≠ []) (s : Nat) :
    evalHighToLowAux 3 (tailCoeffs s es) ((2:Int)^s*(x:Int)) = 0 := by
  induction es generalizing x s with
  | nil => exact (hne rfl).elim
  | cons e es ih =>
    obtain ⟨_,he,ht⟩ := h
    have step : (2:Int)^(s+e)*(compressedOddStep x:Int) =
        (2:Int)^s*(x:Int)*3 + (2:Int)^s := by
      have hm : (2:Int)^e*(compressedOddStep x:Int) = 3*(x:Int)+1 := by
        rw [he]
        have k := congrArg Int.ofNat (product_step x)
        simpa using k
      rw [Int.pow_add, Int.mul_assoc, hm, Int.mul_add]
      grind
    cases es with
    | nil =>
      simp only [IsExponentTrail] at ht
      simp only [tailCoeffs,evalHighToLowAux]
      rw [ht, Int.natCast_one, Int.mul_one] at step
      omega
    | cons f es =>
      simp only [tailCoeffs,evalHighToLowAux]
      rw [←step]
      exact ih ht (by simp) (s+e)

theorem canonical_root {x : Nat} {es : List Nat} (ht : IsExponentTrail x es) :
    evalHighToLow (coefficientsFromTrail x es) 3 = 0 := by
  by_cases hx : x=1
  · simp [hx, coefficientsFromTrail, evalHighToLow, evalHighToLowAux]
  · have hne : es ≠ [] := by
      intro he
      subst es
      exact hx ht
    rw [official_coeffs hx]
    simpa [evalHighToLow,evalHighToLowAux] using factor_aux ht hne 0

end A271082
namespace A271082
open OMA.S_oeis_a271082

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => iterate f k (f x)

theorem iterate_add (f : Nat → Nat) (m n x : Nat) :
    iterate f (m+n) x = iterate f n (iterate f m x) := by
  induction m generalizing x with
  | zero => simp [iterate]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [iterate]
    exact ih (f x)

def ordinary (x : Nat) : Nat :=
  if x%2=0 then x/2 else 3*x+1

theorem halving_block (d e y : Nat) (hde : d≤e) :
    iterate ordinary d (2^e*y) = 2^(e-d)*y := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih =>
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have hp : 2^(e+1)*y=2*(2^e*y) := by rw [Nat.pow_succ]; ac_rfl
    have h : ordinary (2^(e+1)*y)=2^e*y := by
      rw [hp,ordinary, if_pos (by omega)]
      omega
    simpa [iterate,h,Nat.succ_sub_succ_eq_sub] using ih e (by omega)

theorem expand_odd_step {x : Nat} (hx : x%2=1) :
    iterate ordinary (twoAdicExponent (3*x+1)+1) x = compressedOddStep x := by
  let e := twoAdicExponent (3*x+1)
  let y := compressedOddStep x
  have h : ordinary x = 3*x+1 := if_neg (by omega)
  change iterate ordinary (e+1) x = y
  rw [iterate,h,←product_step x]
  simpa [e,y] using halving_block e e y Nat.le.refl

theorem trail_expands {x : Nat} {es : List Nat}
    (hx : x%2=1) (ht : IsExponentTrail x es) :
    ∃ k, iterate ordinary k x = 1 := by
  induction es generalizing x with
  | nil => exact ⟨0,ht⟩
  | cons e es ih =>
    obtain ⟨_,_,h⟩ := ht
    obtain ⟨k,hk⟩ := ih (odd_step x) h
    exact ⟨twoAdicExponent (3*x+1)+1+k, by
      rw [iterate_add, expand_odd_step hx, hk]⟩

theorem hit_has_trail (t : Nat) (x : Nat) (hx : x%2=1)
    (h : iterate ordinary t x = 1) : ∃ es, IsExponentTrail x es := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases hx1 : x=1
    · exact ⟨[],hx1⟩
    cases t with
    | zero => exact (hx1 h).elim
    | succ t =>
      let e := twoAdicExponent (3*x+1)
      let y := compressedOddStep x
      have hp : 2^e*y=3*x+1 := product_step x
      have ho : ordinary x = 3*x+1 := if_neg (by omega)
      rw [iterate,ho,←hp] at h
      have he : e≤t := by
        by_cases hte : e≤t
        · exact hte
        · have hes : t≤e := by omega
          have hz := halving_block t e y hes
          rw [h] at hz
          have hs : 1≤e-t := by omega
          have htwo := Nat.pow_le_pow_right (n:=2) (by decide) hs
          have hpos : 0<y := by
            have hy := odd_step x
            change y%2=1 at hy
            omega
          have hh := Nat.le_mul_of_pos_right (2^(e-t)) hpos
          omega
      have hsplit : t=e+(t-e) := by omega
      have hrem : iterate ordinary (t-e) y=1 := by
        calc
          iterate ordinary (t-e) y = iterate ordinary (t-e) (iterate ordinary e (2^e*y)) := by
            rw [halving_block e e y Nat.le.refl]
            simp
          _ = iterate ordinary t (2^e*y) := by rw [←iterate_add,←hsplit]
          _ = 1 := h
      obtain ⟨es,hs⟩ := ih (t-e) (by omega) y (odd_step x) hrem
      exact ⟨e::es,hx1,rfl,hs⟩

def CanonicalClaim : Prop :=
  ∀ x : Nat, 0 < x → x%2=1 → ∃ es : List Nat, IsExponentTrail x es ∧
    evalHighToLow (coefficientsFromTrail x es) 3 = 0

def StandardCollatz : Prop :=
  ∀ x : Nat, 0 < x → ∃ t : Nat, iterate ordinary t x = 1

theorem canon_to_standard (H : CanonicalClaim) : StandardCollatz := by
  intro x hx
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with ho|ho
    · have hl : x/2<x := Nat.div_lt_self hx (by decide)
      have hp : 0<x/2 := by omega
      obtain ⟨k,hk⟩ := ih (x/2) hl hp
      exact ⟨k+1,by simpa [iterate,ordinary,ho] using hk⟩
    · obtain ⟨es,ht,_⟩ := H x hx ho
      exact trail_expands ho ht

theorem standard_to_canon (H : StandardCollatz) : CanonicalClaim := by
  intro x hx ho
  obtain ⟨k,hk⟩ := H x hx
  obtain ⟨es,ht⟩ := hit_has_trail k x ho hk
  exact ⟨es,ht,canonical_root ht⟩

theorem exact_equivalence : CanonicalClaim ↔ StandardCollatz :=
  ⟨canon_to_standard, standard_to_canon⟩

#print axioms twoAdic_pow_dvd
#print axioms product_step
#print axioms odd_step
#print axioms tailCoeffs_eq
#print axioms official_coeffs
#print axioms canonical_root
#print axioms halving_block
#print axioms expand_odd_step
#print axioms trail_expands
#print axioms hit_has_trail
#print axioms exact_equivalence
end A271082
namespace A271082
open OMA.S_oeis_a271082
theorem oeis_row1 : IsExponentTrail 1 [] ∧ coefficientsFromTrail 1 [] = [1,-3] := by
  simp [IsExponentTrail, coefficientsFromTrail]
theorem oeis_row5 : IsExponentTrail 5 [4] ∧ coefficientsFromTrail 5 [4] = [5,-15] := by
  simp only [IsExponentTrail]
  decide
theorem oeis_row17 : IsExponentTrail 17 [2,3,4] ∧
    coefficientsFromTrail 17 [2,3,4] = [17,1,4,-480] := by
  simp only [IsExponentTrail]
  decide
theorem oeis_row21 : IsExponentTrail 21 [6] ∧ coefficientsFromTrail 21 [6] = [21,-63] := by
  simp only [IsExponentTrail]
  decide
#print axioms oeis_row1
#print axioms oeis_row17
end A271082

/-!
A271082: separate ordinary Collatz convergence from the integer coefficient identity.
Source: https://oeis.org/A271082 (Michel Lagneau's accelerated Collatz exponents).
The independent coefficient proof is not a proof of the convergence hypothesis.
-/

namespace OMA.R_oeis_a271082_R1
open OMA.S_oeis_a271082

/-- Odd-input convergence of the ordinary one-parity-step Collatz map. -/
def H1 : Prop := ∀ x : Nat, x % 2 = 1 →
  ∃ t : Nat, Nat.rec (motive := fun _ => Nat) x (fun _ y => if y % 2 = 0 then y / 2 else 3 * y + 1) t = 1

/-- Each genuine finite accelerated trail gives a polynomial vanishing at 3. -/
def H2 : Prop := ∀ x : Nat, ∀ es : List Nat, IsExponentTrail x es →
  evalHighToLow (coefficientsFromTrail x es) 3 = 0

private theorem nrec_succ_start (f : Nat → Nat) (n x : Nat) :
    Nat.rec (motive := fun _ => Nat) x (fun _ => f) (n+1) = Nat.rec (motive := fun _ => Nat) (f x) (fun _ => f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (Nat.rec (motive := fun _ => Nat) x (fun _ => f) (n+1)) = f (Nat.rec (motive := fun _ => Nat) (f x) (fun _ => f) n)
    rw [ih]

private theorem nrec_add (f : Nat → Nat) (m n x : Nat) :
    Nat.rec (motive := fun _ => Nat) x (fun _ => f) (m+n) = Nat.rec (motive := fun _ => Nat) (Nat.rec (motive := fun _ => Nat) x (fun _ => f) m) (fun _ => f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (Nat.rec (motive := fun _ => Nat) x (fun _ => f) (m+n)) =
      f (Nat.rec (motive := fun _ => Nat) (Nat.rec (motive := fun _ => Nat) x (fun _ => f) m) (fun _ => f) n)
    rw [ih]

private theorem halving_block (f : Nat → Nat) (hf : ∀ z, f (2*z)=z)
    (d e y : Nat) (hde : d≤e) :
    Nat.rec (motive := fun _ => Nat) (2^e*y) (fun _ => f) d = 2^(e-d)*y := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih =>
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have hp : 2^(e+1)*y=2*(2^e*y) := by rw [Nat.pow_succ]; ac_rfl
    rw [nrec_succ_start, hp, hf]
    simpa only [Nat.succ_sub_succ_eq_sub] using ih e (by omega)

private theorem twoAdic_pow_dvd (n : Nat) : 2 ^ twoAdicExponent n ∣ n := by
  unfold twoAdicExponent
  exact fg_spec (P := fun e => 2 ^ e ∣ n) (by simp) n

private theorem product_step (x : Nat) :
    2 ^ twoAdicExponent (3*x+1) * compressedOddStep x = 3*x+1 :=
  Nat.mul_div_cancel' (twoAdic_pow_dvd (3*x+1))

private theorem odd_step (x : Nat) : compressedOddStep x % 2 = 1 := by
  let e := twoAdicExponent (3*x+1)
  let y := compressedOddStep x
  have hmul : 2^e*y=3*x+1 := product_step x
  by_cases h : y%2=1
  · exact h
  · have hd : 2∣y := Nat.dvd_of_mod_eq_zero (Nat.mod_two_not_eq_one.mp h)
    obtain ⟨k,hk⟩ := hd
    have happ : 2^(e+1)∣3*x+1 := by
      refine ⟨k,?_⟩
      rw [←hmul,hk,Nat.pow_succ,Nat.mul_assoc]
    have hp : e+1 ≤ 3*x+1 :=
      Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_dvd (by omega) happ)
    have hm : e+1 ≤ e := fg_max (P := fun i => 2^i∣3*x+1) _ _ hp happ
    omega

private theorem hit_has_trail (t x : Nat) (hx : x%2=1)
    (h : Nat.rec (motive := fun _ => Nat) x (fun _ y => if y % 2 = 0 then y / 2 else 3 * y + 1) t = 1) :
    ∃ es, IsExponentTrail x es := by
  let f : Nat → Nat := fun y => if y % 2 = 0 then y / 2 else 3 * y + 1
  change Nat.rec (motive := fun _ => Nat) x (fun _ => f) t = 1 at h
  have hf (z : Nat) : f (2*z)=z := by
    change (if (2*z)%2=0 then (2*z)/2 else 3*(2*z)+1)=z
    rw [if_pos (by omega)]
    omega
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases hx1 : x=1
    · exact ⟨[],hx1⟩
    cases t with
    | zero => exact (hx1 h).elim
    | succ t =>
      let e := twoAdicExponent (3*x+1)
      let y := compressedOddStep x
      have hp : 2^e*y=3*x+1 := product_step x
      have ho : f x = 3*x+1 := if_neg (by omega)
      rw [nrec_succ_start f t x,ho,←hp] at h
      have he : e≤t := by
        by_cases hte : e≤t
        · exact hte
        · have hz := halving_block f hf t e y (by omega)
          rw [h] at hz
          have hs : 1≤e-t := by omega
          have htwo := Nat.pow_le_pow_right (n:=2) (by decide) hs
          have hpos : 0<y := by
            have hy := odd_step x
            change y%2=1 at hy
            omega
          have hh := Nat.le_mul_of_pos_right (2^(e-t)) hpos
          omega
      have hsplit : t=e+(t-e) := by omega
      have hrem : Nat.rec (motive := fun _ => Nat) y (fun _ => f) (t-e)=1 := by
        calc
          Nat.rec (motive := fun _ => Nat) y (fun _ => f) (t-e) =
              Nat.rec (motive := fun _ => Nat) (Nat.rec (motive := fun _ => Nat) (2^e*y) (fun _ => f) e) (fun _ => f) (t-e) := by
            rw [halving_block f hf e e y Nat.le.refl]
            simp
          _ = Nat.rec (motive := fun _ => Nat) (2^e*y) (fun _ => f) t := by rw [←nrec_add,←hsplit]
          _ = 1 := h
      obtain ⟨es,hs⟩ := ih (t-e) (by omega) y (odd_step x) hrem
      exact ⟨e::es,hx1,rfl,hs⟩

theorem main : H1 → H2 → A271082.CanonicalClaim := by
  intro h1 h2 x _ hodd
  obtain ⟨t,ht⟩ := h1 x hodd
  obtain ⟨es,he⟩ := hit_has_trail t x hodd ht
  exact ⟨es,he,h2 x es he⟩

end OMA.R_oeis_a271082_R1

#print axioms OMA.R_oeis_a271082_R1.main

-- Source: https://oeis.org/A271082. Exact conditionally terminating trail coefficient identity.
namespace A271082Coeff
open OMA.S_oeis_a271082

theorem twoAdic_pow_dvd (n : Nat) : 2 ^ twoAdicExponent n ∣ n := by
  unfold twoAdicExponent
  exact fg_spec (P := fun e => 2 ^ e ∣ n) (by simp) n

theorem product_step (x : Nat) :
    2 ^ twoAdicExponent (3*x+1) * compressedOddStep x = 3*x+1 :=
  Nat.mul_div_cancel' (twoAdic_pow_dvd (3*x+1))

def tailCoeffs (s : Nat) : List Nat → List Int
  | [] => []
  | [e] => [2^s - 2^(s+e)]
  | e::f::es => 2^s :: tailCoeffs (s+e) (f::es)

theorem tailCoeffs_eq (s : Nat) (es : List Nat) :
    tailCoeffs s es = (List.range es.length).map (fun j =>
      if j+1 = es.length
      then (2 : Int)^(s+es.dropLast.sum) - (2 : Int)^(s+es.sum)
      else (2 : Int) ^ (s+(es.take j).sum)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => simp [tailCoeffs,List.range_succ_eq_map]
    | cons f es =>
      rw [tailCoeffs,List.length_cons,List.range_succ_eq_map]
      simp only [List.map_cons, List.take_zero, List.sum_nil,
        Nat.add_zero, List.length_cons, Nat.succ.injEq,
        Nat.zero_ne_add_one, ↓reduceIte, List.map_map]
      congr 1
      rw [ih]
      apply List.map_congr_left
      intro j hj
      simp [List.take_succ_cons, List.dropLast, Nat.add_assoc]

theorem official_coeffs {x : Nat} {es : List Nat} (hx : x≠1) :
    coefficientsFromTrail x es = (x:Int) :: tailCoeffs 0 es := by
  rw [coefficientsFromTrail, if_neg hx]
  dsimp only
  rw [List.range_succ_eq_map]
  simp [tailCoeffs_eq,Function.comp_def]

theorem factor_aux {x : Nat} {es : List Nat} (h : IsExponentTrail x es) (hne : es ≠ []) (s : Nat) :
    evalHighToLowAux 3 (tailCoeffs s es) ((2:Int)^s*(x:Int)) = 0 := by
  induction es generalizing x s with
  | nil => exact (hne rfl).elim
  | cons e es ih =>
    obtain ⟨_,he,ht⟩ := h
    have step : (2:Int)^(s+e)*(compressedOddStep x:Int) =
        (2:Int)^s*(x:Int)*3 + (2:Int)^s := by
      have hm : (2:Int)^e*(compressedOddStep x:Int) = 3*(x:Int)+1 := by
        rw [he]
        have k := congrArg Int.ofNat (product_step x)
        simpa using k
      rw [Int.pow_add, Int.mul_assoc, hm, Int.mul_add]
      grind
    cases es with
    | nil =>
      simp only [IsExponentTrail] at ht
      simp only [tailCoeffs,evalHighToLowAux]
      rw [ht, Int.natCast_one, Int.mul_one] at step
      omega
    | cons f es =>
      simp only [tailCoeffs,evalHighToLowAux]
      rw [←step]
      exact ih ht (by simp) (s+e)

theorem canonical_root {x : Nat} {es : List Nat} (ht : IsExponentTrail x es) :
    evalHighToLow (coefficientsFromTrail x es) 3 = 0 := by
  by_cases hx : x=1
  · simp [hx, coefficientsFromTrail, evalHighToLow, evalHighToLowAux]
  · have hne : es ≠ [] := by
      intro he
      subst es
      exact hx ht
    rw [official_coeffs hx]
    simpa [evalHighToLow,evalHighToLowAux] using factor_aux ht hne 0

end A271082Coeff

theorem OMA.solution : OMA.R_oeis_a271082_R1.H2 := by
  intro x es h
  exact A271082Coeff.canonical_root h

#print axioms OMA.solution
