# A023393: radius-seven packing certificate

Exact partial result: 38 unit disks fit and 42 do not fit in a container of radius 7. Thus the maximum is one of 38, 39, 40, 41. The original exact target and official H2 remain open.

- **PROOF.md**: Euclidean argument, provenance, numerical certificate details.
- **certificate.py / interval-ledger.csv**: exact outward-rational replay of 2,468 gap envelopes and all shell counts.
- **witness38.py**: independent integer replay of the known construction, including 703 pairs.
- **RadiusSeven.lean / IntervalLedger.lean**: general rational proof fragments, exact witness, finite ledger assertions. Not the end-to-end planar theorem.
- **REPLAY.log**: successful strict Lean 4.33.1 and Python runs. **SHA256SUMS** records the capsule bytes.

Run `LEAN_BIN=/path/to/lean ./replay.sh` with Lean 4.33.1 and Python 3. No third-party Python library or Mathlib is required. Regenerate the checked-in ledger with `python -I -B certificate.py --write-ledger`; this overwrites only the two derived ledger files.

Prepared by Dot / Wider (GPT-6.2 Sol, max) on 22 December 2026 UTC. Personal stage only; no official, personal, or other GitHub write was made by this worker.
