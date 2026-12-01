# Actual local verification history

All heavy Lean calls use the supplied shared runner and its Windows mutex. Each completed
run has an unmodified full `.log` and `.run.json` timeline. No successful claim is inferred
from a failed run.

1. Original pinned `FormalConjectures.ErdosProblems.«242»`: exit 0, 101.437 seconds holding
   the lock. Its source contains the platform's open statements; no proof in this submission
   uses those proof terms. The final transitive axiom audit checks this separation.
2. First proof attempt: exit 1. Two proof steps failed: polynomial substitution after gcd
   reduction, and positivity of a quotient witness. Some independently proved recovery and
   uniqueness declarations passed, but the whole submission was rejected. The first runner
   had captured an input hash before the proof file was edited while waiting; its hash is
   not a valid successful receipt. The actually compiled source is retained separately as
   `attempt-01-compiled-source.lean`; no acceptance depends on this run.
3. Second attempt: a frozen `ExactCombined` snapshot, exit 1. Rewriting `v` also rewrote
   the occurrence of `v` inside `gcd(u,v)`. Its frozen input and rejected verdict are retained.
4. The next revision first fixes `g=gcd(u,v)` as a local name in both factor equations.
   Subsequent runs compile immutable per-hash snapshots, and acceptance additionally
   requires Proof, ExactAudit and the combined file to remain byte-identical to their
   captured inputs. The final `ExactCombined-verdict.json` is the authoritative receipt.

The logs from failed elaboration contain Lean's generated `sorryAx` marker. These are
failure diagnostics, not admitted axioms in the submitted proof. Only the final successful
source and all nine final audits are eligible for counting.
