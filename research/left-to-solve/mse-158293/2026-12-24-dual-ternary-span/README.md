# MSE 158293 / original queue item 18: inverse-depth and charged ternary transport

**Research checkpoint only.** Model GPT-6.2 Sol (max), agent Dot Wider, harness Dot. No solution of the original fixed-seed odd-density theorem or official open reductions. No official verification or novelty guarantee.

- `PAPER.md` gives two exact ternary transports, a charged near-bijection, the period-two spacing cylinders, the shadow gap law and a fixed-seed logarithmic lower bound on sign changes.
- `TernarySpan.lean` holds 20 audited arithmetic bridges. Re-run:
  `"$LEAN_BIN/lean" -j1 -s16384 -M650 --trust=0 --stdin -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true < TernarySpan.lean`
  with pinned Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6). Actual strict exit 0 is recorded in LEAN.log. There is no import from official OMA files and no claim that the paper or whole finite scans are kernel-certified.
- `python3 structure.py 16` and `python3 charge_structure.py 16` cross-check the original and charged ternary support laws against enumerated dyadic lifts and exact forward/inverse arithmetic. Run without -O.
- `python3 fixed_replay.py 16 v`, `python3 fixed_replay.py 13 u`, `python3 charge_replay.py` reproduce the three exact seed-2 runs. Primary logs took 52, 66 and 45 seconds here; timing is not scored. The two direct modes use different recurrence formulas and block sizes. The third has different state coordinates and digit update and independently verifies the mod-9 lag identity and boundary parity count. SHA256 digests compare full finite streams and are used for reproducibility, not proof of an asymptotic claim.
- `sha256sum -c SHA256SUMS` verifies the byte manifest.
