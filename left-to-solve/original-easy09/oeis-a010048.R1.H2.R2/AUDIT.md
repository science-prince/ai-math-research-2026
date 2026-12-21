# oeis-a010048.R1.H2.R2 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a010048_R1_H2_R2/REVIEW_AUDIT.md

```
# Independent Cross-Group Review Audit — oeis-a010048.R1.H2.R2

- **Verdict**: PASS.
- **Target Exactness**: PASS (`OMA.R_oeis_a010048_R1.H2` verbatim).
- **Soundness & Non-Overlap**: PASS (independently verified `H1` in Python for all even $n \in [2, 104]$ with 0 zeros; non-overlapping with PR `#302312`).
- **Hygiene & Lint**: PASS (0 errors, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]`, `tools/lint.py` ok=true).

```

## oeis-a010048_R1_H2_R2/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide — oeis-a010048_R1_H2_R2

1. Fork/clone `https://github.com/lefttosolve2/open-math-agents`.
2. Place `oeis-a010048.R1.H2.R2.lean` at `reductions/oeis-a010048.R1.H2.R2.lean`.
3. Run `python3 -I tools/lint.py reductions/oeis-a010048.R1.H2.R2.lean data/catalog.json` and `lake env lean reductions/oeis-a010048.R1.H2.R2.lean`.
4. Verify no open PR collides with this reduction path before opening a PR.

```

## oeis-a010048_R1_H2_R2/VERIFICATION.log

```
Lean 4.33.1 kernel compilation: PASS (0 errors, 0 warnings)
#print axioms: 'OMA.R_oeis_a010048_R1_H2_R2.main' depends on axioms: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"ok": true, "problem": "oeis-a010048.R1.H2.R2", "errors": []}

```

## oeis-a010048_R1_H2_R2/WRITEUP.md

```
# Mathematical Writeup — OEIS A010048.R1.H2 (Reduction R2)

Target: `∀ n : ℕ, Even n → 4 ≤ n → Irreducible (fibPoly n)`.

## Unconditional Results Proved in Lean 4.33.1
1. $\binom{n}{0}_F = \binom{n}{n}_F = 1$, so the integer lift $P_Z(n) = \sum_{k=0}^n \binom{n}{k}_F X^k \in \mathbb{Z}[X]$ is monic of degree $n$ with constant term $1$ and casts to `fibPoly n` over $\mathbb{Q}$.
2. By Gauss's Lemma, `Irreducible (fibPoly n)` reduces to `Irreducible (P_Z n)` in $\mathbb{Z}[X]$.
3. Any linear factor $f \mid P_Z(n)$ in $\mathbb{Z}[X]$ has leading coefficient $\pm 1$ and constant term $\pm 1$, hence must have root $1$ or $-1$.
4. $P_Z(n)(1) \ge 1 > 0$ unconditionally eliminates $+1$, reducing all linear factors solely to `H1` ($P_Z(n)(-1) \neq 0$, empirically $\equiv 1$ or $2 \pmod 5$ for all even $n \le 104$) and higher-degree factorizations to `H2`.
5. Completely non-overlapping with open PR `#302312` (`R1`, 2-adic degree split).

```
