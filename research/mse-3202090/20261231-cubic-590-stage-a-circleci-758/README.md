# One actual bounded CircleCI Stage A run (#758)

This records a **failed** Stage A real-scalar integration and the exact
individual module outcomes. It neither updates the verified analytic
cutoff (645^3) nor extends the proved 576-slot finite prefix.
No Stage B/C, no official action, no paid plan, no persistent
custom cache, no manually initiated jobs or retries.

The only approved fast-forward was `6566484ff6dacf8245984461419ebf6014713b69` from
`ab3d872f3b7cd544334dac17505f263f185b9afa` on the existing public
`ci/deeper-mathlib-20261230`. The CircleCI job terminal state was
**Failed**, job 2m17s, main 2m12s (under the 180 s/60-credit limits).
Actual organization dashboard Free, usage 5760 → 5806 after the run,
46-credit org delta, 24,194/30,000 remaining. The UI billing counter
is the organizational reading rather than a per-step price quote.

- The five exact 645 prerequisites all rebuilt/passed; their audits
  and identities are not newly discovered results.
- `Cubic590Numeric` passed as a true imported standalone module,
  Lean EXIT0 in 2.169794 s and 8 named standard audits. It repeats
  the same earlier standalone numeric mathematics, not a separate
  mathematical stage.
- `Cubic590RealScalars` was the seventh and **last** module,
  Lean EXIT1 in 4.375605 s. Its first ten named statements,
  including the 63 true real-log node bounds and the (q^{1/3})
  threshold, printed only standard axioms, but no complete
  independent module was accepted. The one remaining width-log
  component hit ambiguous old/new `wNum,wDen` identifiers followed
  by a recursion-depth error; only its audit contains `sorryAx`.
  These partial audits are not counted as a complete new stage.
- Full real context used the pinned 4.33.1 Lean toolchain, exact
  formal-conjectures and Mathlib commits. Mathlib cache was
  downloaded read-only into the disposable worker.

The exact text captures matched the SHA-256 computed on each
actual artifact's rendered raw text before publication. No signed
artifact URLs are included. See `SHA256.actual.json` and
`actual/module-status.json` for the complete ledger.
