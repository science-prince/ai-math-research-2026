# Lehmer totient: three-prime obstruction / 三素数乘积排除

**Exact result:** for all primes `p q r : ℕ`, allowing repeated factors,
`¬ Nat.totient (p*q*r) ∣ p*q*r - 1`.

The theorem is `LehmerTotient.ThreePrimeFactors.not_totient_dvd` in
`Proof.lean`. This independently formalizes a classical necessary exclusion
for a Lehmer counterexample. The unrestricted Lehmer totient problem remains
unresolved by this work. It is not a new mathematical discovery or a claim
of first formalization. See `RESEARCH.md` for the proof and bounded comparison.

本成果仅排除三个素数乘积的情形，覆盖重复因子和全部排列。主猜想未解决。
它补上一个可单独调用、带完整根目标与公理审计的初等排除定理；不替代已有更一般
的结构引理和搜索工具，也不把它们的结论据为己有。

## Reproduce / 复现

Dependencies: Lean **4.33.1**, formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the exact transitive
revisions in the **root** `lake-manifest.json`.

In a fresh environment with elan, Lake and Node.js installed:

```sh
lake exe cache get
lake build .lake/packages/formal_conjectures/FormalConjectures/Wikipedia/LehmerTotient.lean
bash scripts/verify.sh
```

The script checks the proof SHA256, elaborates an expanded quantified
`_root_` guard, prints the theorem's transitive axioms, and permits only
`propext`, `Classical.choice`, and `Quot.sound`. It also checks the manifest
against the archived formal-conjectures dependency manifest.

On the original shared Windows workstation, use the provided mutex-aware
helper with the configured Anaconda interpreter:

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 -B ./verify_local.py
```

This helper reads the existing shared packages and formal-conjectures
checkout. It writes only this case's output and invokes the shared
`lean_runner.compile_task` mutex. All local Lean processes, including the
original-import compilation, are inside that protected job.

## Evidence / 证据

* `source/`: original exact declaration, live source status, pins, comparison
  snapshots, licenses and API responses, including unsuccessful retrievals.
* `verification/first-independent-draft.lean`: initial attempt, not the
  accepted proof; use `Proof.lean` as the deliverable.
* `verification/local-exact-verdict.json` and its named Lean log: current
  local result. Dated attempts preserve errors instead of erasing them.
* `proof.sha256`: the frozen deliverable's SHA256.
* The dedicated personal-repository workflow independently reproduces the
  root guard and axiom audit. A workflow definition alone is not CI success;
  the recorded run receipt determines the actual CI status.

Publication is solely to `science-prince/ai-math-research-2026` under
`problems/lehmer-totient-three-prime-obstruction/`. No official-platform PR
was requested or submitted. `official_status=not_required_per_user`.

The parent source is
https://lefttosolve.com/p/LehmerTotient.lehmer_totient .
Comparison: https://github.com/creelie/eLhmr at
`0cccef6b11f5a504da8a5500af06894d9e343aed`.
See `NOTICE.md` and the accompanying licenses for attribution.
