# Verification

Lean 4.33.1 (release, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Python 3 standard library. No network or paid compute used for verification.

```sh
sha256sum -c SHA256SUMS
lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > fresh-lean.log
python3 -I -B replay.py > fresh-replay.log
cmp LEAN.log fresh-lean.log
cmp REPLAY.log fresh-replay.log
```

Both commands exited 0. All 20 Lean audits print only propext, Classical.choice, Quot.sound. The Lean core checks algebraic and ordered-rational certificate statements. It does not check the functional analysis, conditional limit measure classification, the external Hilbert theorem, or the OMA target. The Python replay is independent exact finite consistency testing, not a test of the analytic limits.
