# Replay from this source archive

Run `LEAN_BIN=/path/to/lean bash replay-public.sh` with Lean 4.33.1, Python 3 and a C++20 compiler. The script rebuilds the three named checked declarations, regenerates the full 8-vertex witness table, checks its published SHA-256, then independently validates the generated catalogue. The large generated table is intentionally not tracked here; the original frozen manifest still records its hash. `replay-full.sh` is the equivalent original bundle command for users who already have that table. No toolchain build cache is tracked.
