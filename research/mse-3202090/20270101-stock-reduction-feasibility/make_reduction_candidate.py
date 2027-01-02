#!/usr/bin/env python3
"""Build a research draft of the two natural subgoals, without custom imports."""
from pathlib import Path
from hashlib import sha256
S=Path('../h1-interface/ExactCubicH1.lean').read_text()
N='OMA.R_mse_3202090_R1_H2_R3_H1_R1'
start=S.index('namespace DeeperCubicKnown\n'); end=S.index('\nnamespace DeeperExactCubicH1',start)
helpers=S[start:end].replace('DeeperCubicKnown','CubicSupport')
start=S.index('theorem exp_odd_excluded '); end=S.index('\ntheorem no_cubic_of_finite',start)
reductions=S[start:end]
start=S.index('theorem no_cubic_of_finite '); end=S.index('\n#print axioms exp_odd_excluded',start)
bridge=S[start:end]
bridge=bridge.replace('theorem no_cubic_of_finite (finite : FiniteGridClosed)',
    'theorem no_cubic_of_two_steps (analytic : H1) (finite : H2)')
bridge=bridge.replace('Cubic590FullAnalytic.q_upper_even_590 p q m hp hq oq qp hm ev eqn',
    'analytic p q m hp hq oq qp hm ev eqn')
bridge=bridge.replace('theorem exactH1_of_finite (finite : FiniteGridClosed) : H1 := by\n  intro q m',
    'theorem main : H1 → H2 → OMA.R_mse_3202090_R1_H2_R3.H1 := by\n  intro analytic finite q m')
bridge=bridge.replace('(local_test pq qp','(OMA.R_mse_3202090_R1_H2_R3.local_test pq qp')
bridge=bridge.replace('exact no_cubic_of_finite finite', 'exact no_cubic_of_two_steps analytic finite')
assert all(k not in bridge for k in ('Cubic590FullAnalytic','FiniteGridClosed','DeeperExactCubicH1'))
hypotheses='''/-- An analytic upper bound on the smaller prime of a hypothetical even-exponent solution. -/
def H1 : Prop :=
  ∀ p q m : ℕ, p.Prime → q.Prime → Odd q → q < p → 14 ≤ m → m % 2 = 0 →
    p ^ 3 = q ^ m + (p - q) → q < 205379000

/-- A finite grid of possible smaller primes, with two infinite exponent congruence classes. -/
def H2 : Prop :=
  ∀ j p m : ℕ, j < 8557458 → (25 + 24 * j).Prime → (m % 6 = 2 ∨ m % 6 = 4) →
    p ^ 3 + (25 + 24 * j) ≠ (25 + 24 * j) ^ m + p
'''
start='''import OMAReductions.R_mse_3202090_R1_H2_R3
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
Split the remaining cubic obstruction into a uniform analytic bound for the
smaller prime and an exact finite prime-grid exclusion. The older odd-exponent
and parity/grid arguments are kept in the reduction, so the two hypotheses
are the analytic and finite obligations rather than an arbitrary division of
one proposition. Auxiliary material from the credited public R2/R3 reductions:
90911ccf1ea6ca3b6e274ce5bb3db5267db3344e,
f95665cffb41a1df7339fb7e8b39c790b3473124 (Apache-2.0).
-/

'''
text='\n'.join([start+f'namespace {N}',helpers,'open CubicSupport','',hypotheses,reductions,bridge,f'end {N}',''])
pp=Path('oma/reductions/mse-3202090.R1.H2.R3.H1.R1.lean')
assert not pp.exists(),'draft not overwritten'
pp.write_text(text)
print(f'{pp.name}: {len(text.encode())} bytes, sha256={sha256(text.encode()).hexdigest()}')
