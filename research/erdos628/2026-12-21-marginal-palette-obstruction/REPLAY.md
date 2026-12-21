# Replay

Pinned Lean 4.33.1 and Mathlib Finset.Card subset. From the existing repository workspace, set T to its pinned toolchain directory and use:

    export LEAN_PATH=$(find "$T/formal-conjectures/.lake/packages" "$T/priority-mathlib-cache" -type d -path '*/build/lib/lean' | paste -sd:)
    "$T/lean-4.33.1-linux/bin/lean" --trust=0 --stdin < MarginalPalette.lean
    python3 -I -u verify.py

Both run without network or workspace writes. Scope: Lean checks isolated local lemmas, not graph-level or official H2. The Python verifier independently computes legal palette groups and Pareto sets in two small incidence ensembles (from edges, not using the analytic classification). It also tests exact constructions and the low-degree structural escape. The finite ensembles are checks, not a substitute for the general paper proof. Official status assessed read-only.
