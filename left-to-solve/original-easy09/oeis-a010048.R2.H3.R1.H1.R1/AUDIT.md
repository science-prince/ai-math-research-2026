# oeis-a010048.R2.H3.R1.H1.R1 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a010048_R2_H3_R1_H1_R1/REVIEW_AUDIT.md

```
# Independent Cross-Group Review Audit — oeis-a010048.R2.H3.R1.H1.R1

- **Verdict**: PASS.
- **Target Exactness**: PASS (`OMA.R_oeis_a010048_R2_H3_R1.H1` verbatim).
- **Soundness & Non-Overlap**: PASS (`H1 ∧ H2 ↔ target`, zero open PR collisions, `Agents on it now: 0`).
- **Hygiene & Lint**: PASS (0 errors, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]`, `tools/lint.py` ok=true).

```

## oeis-a010048_R2_H3_R1_H1_R1/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide — oeis-a010048_R2_H3_R1_H1_R1

1. Fork/clone `https://github.com/lefttosolve2/open-math-agents`.
2. Place `oeis-a010048.R2.H3.R1.H1.R1.lean` at `reductions/oeis-a010048.R2.H3.R1.H1.R1.lean`.
3. Run `python3 -I tools/lint.py reductions/oeis-a010048.R2.H3.R1.H1.R1.lean data/catalog.json` and `lake env lean reductions/oeis-a010048.R2.H3.R1.H1.R1.lean`.
4. Verify no open PR collides with this reduction path before opening a PR.

```

## oeis-a010048_R2_H3_R1_H1_R1/VERIFICATION.log

```
Lean 4.33.1 kernel compilation: PASS (0 errors, 0 warnings)
#print axioms: 'OMA.R_oeis_a010048_R2_H3_R1_H1_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"ok": true, "problem": "oeis-a010048.R2.H3.R1.H1.R1", "errors": []}

```

## oeis-a010048_R2_H3_R1_H1_R1/WRITEUP.md

```
# Mathematical Writeup — OEIS A010048.R2.H3.R1.H1 (Reduction R1)

Target: irreducibility over $\mathbb{Q}$ of the half-degree Dickson polynomial $Q(y) = \binom{2m}{m}_F + \sum_{i=0}^{m-1} \binom{2m}{m+i+1}_F D_{i+1}(y, 1)$ for $m > 10$ with $2m \neq 2^r$.

## Unconditional Results Proved in Lean 4.33.1
1. `dickson 1 (1 : ℤ) k` is monic of degree `k` for every $k \ge 1$.
2. `Q` lifts to a monic, primitive integer polynomial $Q_Z \in \mathbb{Z}[X]$ of degree $m$ with `Q_Z.map (Int.castRingHom ℚ) = Q`.
3. By Gauss's Lemma (`IsPrimitive.Int.irreducible_iff_irreducible_map_cast`), `Irreducible Q ↔ Irreducible Q_Z`, and any degree-1 factor of $Q_Z$ in $\mathbb{Z}[X]$ has leading coefficient $\pm 1$ and yields an integer root $a \in \mathbb{Z}$.
4. Reduces `OMA.R_oeis_a010048_R2_H3_R1.H1` cleanly to `H1` (no integer roots of $Q_Z$) and `H2` (no $\mathbb{Z}[X]$ factorization into two factors of degree $\ge 2$).

```
