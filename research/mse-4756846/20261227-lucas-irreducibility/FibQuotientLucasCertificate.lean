import Init

namespace FibonacciQuotientLucasCertificate

def lucasPair : Nat → Nat × Nat
  | 0 => (2, 1)
  | n + 1 =>
    let z := lucasPair n
    (z.2, z.1 + z.2)

def lucas (n : Nat) : Nat := (lucasPair n).1

def modPow (N a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % N
  | k + 1, e =>
    let u := modPow N a k (e / 2)
    let v := (u * u) % N
    if e % 2 = 0 then v else (a * v) % N

theorem modPow_correct (N a k e : Nat) (he : e < 2 ^ k) :
    modPow N a k e = a ^ e % N := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ k ih =>
    have hhalf : e / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at he
      omega
    have hs : (a ^ (e / 2) % N * (a ^ (e / 2) % N)) % N =
        a ^ (e / 2 + e / 2) % N := by
      rw [Nat.pow_add, ← Nat.mul_mod]
    unfold modPow
    dsimp only
    rw [ih (e / 2) hhalf, hs]
    by_cases h : e % 2 = 0
    · rw [if_pos h]
      have hd : e / 2 + e / 2 = e := by omega
      rw [hd]
    · rw [if_neg h]
      have ho : e % 2 = 1 := Nat.mod_two_not_eq_zero.mp h
      have hd : e / 2 + e / 2 + 1 = e := by omega
      have hp : a ^ (e / 2 + e / 2 + 1) = a ^ e := congrArg (fun j => a ^ j) hd
      rw [Nat.pow_succ, Nat.mul_comm (a ^ (e / 2 + e / 2)) a] at hp
      calc
        _ = (a * a ^ (e / 2 + e / 2)) % N :=
          (Nat.mul_mod a (a ^ (e / 2 + e / 2) % N) N).trans
            (by rw [Nat.mod_mod, ← Nat.mul_mod])
        _ = _ := congrArg (fun j => j % N) hp

/-- Trial through 235; only used for listed factors at most 54833. -/
def smallPrimeTest (r : Nat) : Bool :=
  decide (2 ≤ r ∧ r ≤ 54833) &&
    (List.range 236).all (fun d => decide (d < 2 ∨ r ≤ d ∨ r % d ≠ 0))


theorem normRow53 :
    lucas 53 = 119218851371 ∧
    119218851371 ∣ lucas 53 ∧ ¬ (119218851371 : Nat)^2 ∣ lucas 53 ∧
    (119218851371 : Nat) % 53 = 1 ∧ (119218851371 : Nat) % 5 ≠ 0 ∧
    ((36840651124 : Nat)^2 - 36840651124 - 1) % 119218851371 = 0 ∧
    modPow 119218851371 36840651124 7 53 = 1 ∧ (36840651124 : Nat) % 119218851371 ≠ 1 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · apply Nat.dvd_of_mod_eq_zero
    decide
  · rw [Nat.dvd_iff_mod_eq_zero]
    decide

set_option maxRecDepth 4096 in
theorem prattData53 :
    ([2,5,17,53,109,233,521] : List Nat).foldl (fun a b => a * b) 1 = 119218851371 - 1 ∧
    ([2,5,17,53,109,233,521] : List Nat).all smallPrimeTest = true ∧
    modPow 119218851371 6 80 (119218851371 - 1) = 1 ∧
    ([2,5,17,53,109,233,521] : List Nat).all
      (fun r => modPow 119218851371 6 80 ((119218851371 - 1) / r) != 1) = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩


theorem normRow73 :
    lucas 73 = 1803423556807921 ∧
    151549 ∣ lucas 73 ∧ ¬ (151549 : Nat)^2 ∣ lucas 73 ∧
    (151549 : Nat) % 73 = 1 ∧ (151549 : Nat) % 5 ≠ 0 ∧
    ((68610 : Nat)^2 - 68610 - 1) % 151549 = 0 ∧
    modPow 151549 68610 7 73 = 1 ∧ (68610 : Nat) % 151549 ≠ 1 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · apply Nat.dvd_of_mod_eq_zero
    decide
  · rw [Nat.dvd_iff_mod_eq_zero]
    decide

set_option maxRecDepth 4096 in
theorem prattData73 :
    ([2,2,3,73,173] : List Nat).foldl (fun a b => a * b) 1 = 151549 - 1 ∧
    ([2,2,3,73,173] : List Nat).all smallPrimeTest = true ∧
    modPow 151549 2 80 (151549 - 1) = 1 ∧
    ([2,2,3,73,173] : List Nat).all
      (fun r => modPow 151549 2 80 ((151549 - 1) / r) != 1) = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩


theorem normRow107 :
    lucas 107 = 22997334743627409910279 ∧
    47927441 ∣ lucas 107 ∧ ¬ (47927441 : Nat)^2 ∣ lucas 107 ∧
    (47927441 : Nat) % 107 = 1 ∧ (47927441 : Nat) % 5 ≠ 0 ∧
    ((40458140 : Nat)^2 - 40458140 - 1) % 47927441 = 0 ∧
    modPow 47927441 40458140 7 107 = 1 ∧ (40458140 : Nat) % 47927441 ≠ 1 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · apply Nat.dvd_of_mod_eq_zero
    decide
  · rw [Nat.dvd_iff_mod_eq_zero]
    decide

set_option maxRecDepth 4096 in
theorem prattData107 :
    ([2,2,2,2,5,11,107,509] : List Nat).foldl (fun a b => a * b) 1 = 47927441 - 1 ∧
    ([2,2,2,2,5,11,107,509] : List Nat).all smallPrimeTest = true ∧
    modPow 47927441 3 80 (47927441 - 1) = 1 ∧
    ([2,2,2,2,5,11,107,509] : List Nat).all
      (fun r => modPow 47927441 3 80 ((47927441 - 1) / r) != 1) = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩


theorem normRow113 :
    lucas 113 = 412670427844921037470771 ∧
    412670427844921037470771 ∣ lucas 113 ∧ ¬ (412670427844921037470771 : Nat)^2 ∣ lucas 113 ∧
    (412670427844921037470771 : Nat) % 113 = 1 ∧ (412670427844921037470771 : Nat) % 5 ≠ 0 ∧
    ((127522175280061111090224 : Nat)^2 - 127522175280061111090224 - 1) % 412670427844921037470771 = 0 ∧
    modPow 412670427844921037470771 127522175280061111090224 7 113 = 1 ∧ (127522175280061111090224 : Nat) % 412670427844921037470771 ≠ 1 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · apply Nat.dvd_of_mod_eq_zero
    decide
  · rw [Nat.dvd_iff_mod_eq_zero]
    decide

set_option maxRecDepth 4096 in
theorem prattData113 :
    ([2,3,5,7,7,13,29,37,113,281,797,14503,54833] : List Nat).foldl (fun a b => a * b) 1 = 412670427844921037470771 - 1 ∧
    ([2,3,5,7,7,13,29,37,113,281,797,14503,54833] : List Nat).all smallPrimeTest = true ∧
    modPow 412670427844921037470771 2 80 (412670427844921037470771 - 1) = 1 ∧
    ([2,3,5,7,7,13,29,37,113,281,797,14503,54833] : List Nat).all
      (fun r => modPow 412670427844921037470771 2 80 ((412670427844921037470771 - 1) / r) != 1) = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩

end FibonacciQuotientLucasCertificate

#print axioms FibonacciQuotientLucasCertificate.modPow_correct
#print axioms FibonacciQuotientLucasCertificate.normRow53
#print axioms FibonacciQuotientLucasCertificate.prattData53
#print axioms FibonacciQuotientLucasCertificate.normRow73
#print axioms FibonacciQuotientLucasCertificate.prattData73
#print axioms FibonacciQuotientLucasCertificate.normRow107
#print axioms FibonacciQuotientLucasCertificate.prattData107
#print axioms FibonacciQuotientLucasCertificate.normRow113
#print axioms FibonacciQuotientLucasCertificate.prattData113
