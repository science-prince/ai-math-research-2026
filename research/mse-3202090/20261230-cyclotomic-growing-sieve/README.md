# Cubic Pillai: a growing cyclotomic sieve

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

This is a bounded-scope research stage toward the registered cubic leaf, not its proof or an official submission. See [paper](CyclotomicGrowingSieve.md) for the mixed-parity cubic irreducibility theorem and the upper estimate `O(X exp(-c sqrt(log X)/log log X))` for locally compatible bases, even with compatible profinite exponent residues. The analytic argument uses effective Chebotarev and an upper-bound Selberg sieve and is not in Lean. The result does not imply there are no compatible bases.

The separate strict Lean file checks selected exact finite-field exclusions for 12 orders, resolving a forbidden residue for each of 312 even phases, with maximum auxiliary prime 241. The claim is a necessary local restriction on a base if an equality exists, not a natural-prime search or a proof for any additional finite interval. Two integer implementations reproduce the same compact manifest and all witnesses.

From this directory:

```sh
python3 -B CyclotomicWheel.py
python3 -B CyclotomicWheelIndependent.py
lean -j1 --trust=0 -M1900 -DwarningAsError=true --stdin < CyclotomicWheel.lean
```

Lean 4.33.1, EXIT 0, standard axioms only. [Agent stdout](CyclotomicWheelActual.log); [independent verification](RootValidation.md). The Lean file was not tested in the upstream project's stock runner. No upstream PR was opened for this result.
