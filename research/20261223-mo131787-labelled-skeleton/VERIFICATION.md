# Verification boundary

The local runs used Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,
and Python 3.12.16. The cloud filesystem in this worker was read-only.
The saved sources were fed directly and unmodified to the installed programs
over stdin. No Codex product, CLI, or Work was used.

Lean invocation: lean --stdin --threads=1 --trust=0 -DwarningAsError=true
with Core.lean as stdin. LEAN.log records the complete version line and
all 23 #print axioms reports from the zero-exit run. Eighteen are general
finite symbolic charge lemmas, and five are axiom-free kernel-reduced
profile checks for up to four labels. The only axioms in the other reports
are Lean's standard propext, Quot.sound and Classical.choice. There is no
unproved placeholder, user axiom, or native_decide. The Lean result does
not certify the full probabilistic theorem, the analytic transfer, or a
Left to Solve repository statement.

Python invocation: python3 -I -B - with replay.py as stdin. Without
floating-point arithmetic or randomness, it compares 129 rational EGF
coefficients, exhaustively projects 574,705 literal marked-tree choices,
checks 147,664 distinct positive decorated profiles, and compares 350
rational Gamma/Dirichlet identities (tracking powers of sqrt(pi)
symbolically). The literal enumeration builds trees from label-set
partitions; the second method builds formal EGFs by exact recurrences.
REPLAY.log records the complete version and output from the zero-exit
run. The Python replay is independent corroboration, not a kernel proof.
There was no official CI run.

To reproduce after materialization, set LEAN to the pinned Lean executable
if it is not on PATH, then run bash replay.sh. That script checks the
manifest, repeats both invocations and diffs complete logs. The two
documented stdin invocations were actually run; no wrapper execution is
claimed in the read-only worker.
