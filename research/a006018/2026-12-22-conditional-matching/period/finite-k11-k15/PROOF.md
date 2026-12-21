# FINAL consolidated exact finite certificate: A006018, k=11 through 15
**One checkpoint; supersedes all earlier k=11, k=12–13, and k=14 scratch/partial replay notes.** No official submission or universal solution. Source is the center-2 [OEIS A006018](https://oeis.org/A006018) completion array from [Hennessey's paper](https://arxiv.org/html/2401.07943v1). Open official row-period step [R1.H1](https://lefttosolve.com/p/oeis-a006018.R1.H1) now has exact individual checks at each listed k; the whole original displayed formula holds at all five individual k (the disjunction follows from its second alternative, which does not require p(8k+3)). The official problem for all k remains unfinished, and these computational results are not themselves Lean proofs. Separate Lean files contain genuine general conditional theorems and the arithmetic branch equivalence; those are not a substitute for the full target.

| k | Onset of exact permanently filled strip | Strip width | Aggregate input phases checked (or symbolic pair) | p(8k−1) | p(8k) and p(8k+1) | Larger tested divisor |
|---:|---:|---:|---|---:|---|---:|
| 11 | 43,944 | 87 | 127,428 base columns × 42 label phases | 88 | 3,960 and 3,960 | 3,960 |
| 12 | 196,635 | 95 | 174,240 columns | 96 | 4,704 and 4,704 | 4,704 |
| 13 | 104,752 | 103 | 4,704 columns | 104 | 5,512 and 5,512 | 5,512 |
| 14 | 385,092 | 111 | 281,112 columns | 112 | 112 and 114 | 6,384 |
| 15 | 868,587 | 119 | 6,612 columns | 120 | 120 and 122 | 7,320 |

k=14 also satisfies the first alternative individually because p114=p115=6,612. k=15 has p122=7,564; p123 not investigated or claimed. Supplemental exact periods p84,85,86 = 127,428; 5,351,976; 5,351,976, p90=174,240, p98=4,704, p106=281,112. No p for unlabeled rows is claimed. Every p here is a least eventual additive period, independently of how long a piece of prefix repeats: single rows verify exact recurrence state, same periodic input phase, and divisor word mismatch; the symbolic pair verifies all state orientations and excludes every cycle length divided by a prime.

## Why the four-row aggregate is a certificate
The previously certified periodic vertical input leaves precisely four unused positions in each candidate strip. Among the four new rows, the numbers that have already used these positions, in order, are (3,2,1,0) at every column of the certified loop. If a position numbered j was not filled, all its j+1 still-eligible rows would have had to take one of only j preceding positions: choosing anything larger would violate greedy mex, and output entries are distinct in a column. Every position is thus filled independent of the precise row identities; the occupancy counts increase by one at those four positions, shift, and return to the prescribed starting vector after one exact input loop. The concrete prefix checks that all positions below the tracked strip are already used and none above it are used at the anchor. The discarded slot is full in every abstract step and none above the strip is chosen, so these invariants persist. The onset in the table is shifted back through the actual concrete prefix. This proves the strip forever, not merely for a long sampled prefix.

## Locked baseline and replay
- Workspace root has `Left-to-Solve-A006018-31-exact-periods.zip`, SHA-256 `ac22cb8615a97ad1b64fca5c84a25d7445c451825fba1620815ec1eda2325664`. Its `Period83.py` matches the existing loose archive source at `lts-research/work/oeis-a006018/winding/Period83.py`, SHA-256 `f004bc5889e50ce826c498cf779cad38432cad326b363c52942f735d617307c3`. The script asserts both hashes before replaying.
- Save the Python block as a .py file beside the baseline archive. Run `python3 -B filename.py` without `-O`, or pass the exact block on stdin, in that directory. No network, accounts, installs, or writes are required. Exit zero and `CERTIFICATION_FINISHED` was observed on the Dot Cloud Computer with the checks enabled.
- Exact Python block SHA256: `d18b5fc344dfa6e28f26d89a4c330ee6dac94f6968b82c3fd44dbb49cffc86c7`. This is the single consolidated replay artifact to keep; no cumulative double counting of previous checkpoints.


The exact historical baseline archive is included as Base64 text for reproducibility. In this folder:
```sh
base64 -d Left-to-Solve-A006018-31-exact-periods.zip.b64 > Left-to-Solve-A006018-31-exact-periods.zip
python3 -I -B FiniteK11K15.py
```
The verifier checks both the archive digest and the extracted Period83.py digest before replaying.
