# Replaying the checks

Run in this directory:

```sh
python3 -I -B verify.py
lean --version
python3 -I -B kernel_replay.py --lean lean
```

Use Lean 4.33.1 (checked release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The replayer runs `lean --threads=1 --trust=0 --stdin` with no network access, no dependencies beyond the standard library, no extra axioms, no `sorry` and no `native_decide`. It checks a manifest equality in Lean, then each named finite certificate with `decide +kernel` in memory-isolated shards. To lower memory use further, pass `--chunk-group 7`.

The Python replay uses `Fraction`, literal Hall subset-size inequalities and independent proof formulas. There are 2,763 board profiles, 10,666 thin-rank modes (1,090 impossible), 21,451 matching-size branches and exactly 10 exceptional low-deficit branches. The lowest ordinary strict margin is `79819/1379675`; the largest loss permitted by the exceptional replay is `27187021/2759350`.

The fixed packet construction, Hall-to-matching deductions and switching graph are proved in `PROOF.md`. Neither replay is the official H2 verifier; no official proof PR exists from this work. The exact source is pinned to the matched H2 declaration. A repeat read of the live root was available as a cached snapshot. The tool could not reopen the deep canonical page, so no assertion about an up-to-the-minute official H2 verdict or absence of parallel submissions is made.
