# Complete strict Init-only kernel certificate for 128 q-grid slots

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30.

The exact checked theorem is `CubicInitPhaseBlock.first128`. For every
`j<128` and `q=25+24*j` satisfying the explicit `NoFactors q` prime-like
condition, there is no cubic equation solution for **any** natural
`p,m` with `m%6=2` or `m%6=4`. This is not a bound on m and does not
replace the registered leaf's separate hypotheses or analytic proof.

- 128 grid slots total, last q=3073; the first64 were already checked by
  the earlier hybrid certificate. This stage adds 64 slots and 25 prime
  bases, for 48 primes and 80 composites in the full 128-slot slice.
- The kernel verifies all 339 transposed phase rows and 621 local
  witnesses, sound factor checks, and **all five** residual shared-g
  packets. It does not assume the generator's claim that no packet was
  left over.
- The independent scalar breadth-first replay checks the same 48 primes,
  with zero survivors; its largest first-empty stage is 7 (zero-based).
- The original successful Lean process ended EXIT0 in 26.636 seconds.
  Its 32 actual axiom audits list only standard axioms or none. The
  two `#time` lines time tactic overhead, not the full kernel process.
  Only `import Init` is needed, on the pinned original Lean 4.33.1
  runtime, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

Reproduce:
```sh
lean --stdin < CubicInitPhaseBlock128.lean
node CubicInitPhaseBlockIndependentBFS.js
node CubicInitPhaseBlockGenerator.js | python3 -c 'import json,sys; d=json.load(sys.stdin)[1]; assert d["w"]==128 and d["lean"] in open("CubicInitPhaseBlock128.lean").read()'
```

The diagnostics directory contains a separate earlier Grind-import timeout
and a failed first version with an ambiguous field binder. Neither is
proof evidence. In particular, the failing compiler's recovery output
is not part of the successful axiom audit.

This is a complete **small finite slice only**, not the entire interval
up to 307546875, not a full mathematical-results replay, not a Mathlib
analytic integration, and not an official stock check or submission.
