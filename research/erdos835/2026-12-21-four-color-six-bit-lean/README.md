# Companion Lean check for the six-bit Johnson table

This checks the small derangement table used in the adjacent four-color partial-equality stage. Three Std-only Lean 4.33.1 declarations check rows and columns, complement disjointness, and single-bit flip agreement. It does not formalize the full J(32,16) partial coloring or H1. Replay: lean EqualityNear.lean.
