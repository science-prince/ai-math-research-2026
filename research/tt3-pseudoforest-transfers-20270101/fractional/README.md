# Reproduce the exact fractional TT3 checks

The theorem [Fractional rigidity](../FRACTIONAL_RIGIDITY.md) has two parts: an analytic uniform gap of 1/2, and a sharp gap 1 for order at least 6 via small exact certificates. All 56+456+6,880 unlabeled classes of orders 6–8 are covered by the latter certificates. In each of 7,385 nonbalanced cases the included rational dual certificate directly gives an upper bound of `floor(n²/3)−1` on the arc weight. Seven balanced cases are separately verified by orientations. **The primary verification uses Python's standard library only, with no LP solver**:

```sh
cat gap6to8-*.b64 > gap6to8.b64
python3 -I verify_gap_certificates.py fractional-eight-input.jsonl gap6to8.b64
node emit_small_tournaments.js 8 > independently-regenerated.jsonl
cmp independently-regenerated.jsonl fractional-eight-input.jsonl
```

Inputs and output in the raw verifier receipt:
- concatenated certificate SHA-256 `88095895250efeda5a17842c2057b16df71aca03f77e91879c199c42fc5eae29`;
- canonical input SHA-256 `e0be10984781293d5cb7e288fce7f7190d861b26452fdff91b5b9ed4b9326f98`.

The JavaScript emitter uses the canonical generator from this same immutable commit. The independent Python census uses odd cycle types in Burnside's lemma and shares no generator code. The following optional separate tests use NumPy and SciPy/HiGHS to propose optima/witnesses, then reject any unchecked candidate. Different solver releases need not propose byte-for-byte identical certificates.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 audit_fractional_stability.py fractional-eight-input.jsonl
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 produce_gap_certificates.py fractional-eight-input.jsonl regenerated.b64
python3 -I verify_gap_certificates.py fractional-eight-input.jsonl regenerated.b64
```
