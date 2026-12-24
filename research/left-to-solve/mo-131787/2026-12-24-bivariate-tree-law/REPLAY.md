# Independent replay

Keep these six files byte-for-byte as listed by SHA256SUMS. Run from their directory with stock Lean 4.33.1 and Python 3.12 (standard library only).

    sha256sum -c SHA256SUMS
    lean --version
    lean --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true Support.lean
    python3 -I -B verify.py

Do not run Python with -O; assertions are part of the replay. The two receipt files reproduce the observed version strings and stdout from single-threaded strict Lean and ordinary Python respectively. A successful Lean run prints 16 axiom lines; they contain no extra axioms. The 141,083 canonical unordered shapes through size 15 and two coefficient recurrences are ordinary Python integer computations, not proof terms. The interval program uses exact integer endpoint arithmetic and explicit series-tail bounds. The analytic theorem in PROOF.md is a paper proof only. No stock official Lean file was compiled, no live GitHub checks were made during the hold, and no submission or priority claim is present.
