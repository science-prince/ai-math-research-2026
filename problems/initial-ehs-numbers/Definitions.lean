/-
Copyright 2025 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
Definition transcribed from the pinned FormalConjectures/ErdosProblems/1074.lean.
-/
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace Erdos1074

open scoped Nat
open Nat

/-- An EHS number admits a prime divisor of `m! + 1` not congruent to 1 modulo `m`. -/
abbrev EHSNumbers : Set ℕ :=
  {m | 1 ≤ m ∧ ∃ p, p.Prime ∧ ¬p ≡ 1 [MOD m] ∧ p ∣ m ! + 1}

end Erdos1074
