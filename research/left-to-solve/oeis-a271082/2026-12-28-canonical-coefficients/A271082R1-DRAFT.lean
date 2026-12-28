import OMAStatements.S_oeis_a271082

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
  exact Nat.findGreatest_spec (m:=0) (Nat.zero_le n) (by simp)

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
    have hm : e+1 ≤ e := Nat.le_findGreatest hp happ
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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271082.main := by
  intro h1 h2 x _ hodd
  obtain ⟨t,ht⟩ := h1 x hodd
  obtain ⟨es,he⟩ := hit_has_trail t x hodd ht
  exact ⟨es,he,h2 x es he⟩

end OMA.R_oeis_a271082_R1
