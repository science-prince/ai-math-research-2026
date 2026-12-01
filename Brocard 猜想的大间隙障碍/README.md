# Brocard 猜想的大间隙障碍 / Brocard gap obstructions

**部分结果；Brocard 猜想仍未解决。解析定理与 Big-O 推导未在 Lean 中形式化。**
**Partial results only. Brocard remains open; the analytic theorem and Big-O
deductions are not formalized in Lean.** No mathematical novelty is claimed.

## 已形式化结果 / Formalized results

Write `p_n = Nat.nth Nat.Prime n` (zero-based, `p_0 = 2`). A failure means
`n ≥ 1` and fewer than four primes in the **open** interval `(p_n²,p_(n+1)²)`.
These are natural-number statements and finite sums.

1. **单个失例障碍 / Individual obstruction.** For `p ≥ 3`, `q ≥ p+2`,
   fewer than four primes in `(p²,q²)` force consecutive primes `r < s` with
   `r < (p+2)²`, `s-r ≥ p+2` and `r < (s-r)²`. The adaptive version takes
   `L = ⌊(q²-p²)/4⌋ ≥ p+1` and proves
   `r ≤ p²+3L`, `s-r ≥ L+1`, `r < (s-r)²`.
   [PrimeGapFromBrocardFailure](PrimeGapFromBrocardFailure.lean),
   [AdaptiveBlock](AdaptiveBlock.lean) and
   [NthPrimeConsequence](NthPrimeConsequence.lean).
2. **有限加权计数 / Finite weighted charging.** Distinct failed square blocks
   are disjoint. Several failures may charge to the same prime gap, counted once:
   `∑_(failed p) (p+1) ≤ ∑_((r,s) in G) (s-r-1)`.
   [FiniteCharging](FiniteCharging.lean) and
   [IndexedCharging](IndexedCharging.lean). No injective assignment is assumed.
3. **无遗漏的指标计数 / Complete index count.** Let
   `d(r) = nextPrimeAbove(r)-r` and
   `S(X,D) = ∑_(r prime ≤ X, d(r) ≥ D, r < d(r)²) (d(r)-1)`.
   Let `B(P,U)` count all failed indices with `n ≥ 1` and `P ≤ p_n ≤ U`. Then

   ```text
   ∑_(n in brocardFailureIndices P U) (p_n+1) ≤ S((U+2)²,P+2),
   (P+1) B(P,U) ≤ S((U+2)²,P+2),
   S((U+2)²,P+2) < P+1  ⇒  every such n satisfies Brocard.
   ```

   [CanonicalGapSum](CanonicalGapSum.lean) and
   [BrocardFailureCount](BrocardFailureCount.lean).
4. **条件性的尾部准则 / Conditional tail criterion.**
   [SquareRootGapCriterion](SquareRootGapCriterion.lean) proves the explicit
   finite cover `2 ≤ r < 1000 ⇒ ∃ t prime, r < t ≤ r+43`, and

   ```text
   (every consecutive prime pair r < s with r ≥ 1000 has (s-r)² ≤ r)
       ⇒ Brocard holds for every zero-based index n ≥ 40.
   ```

   **间隙条件是尚未证明的显式假设，不是公理；这里也未证明所有 n≥1 的结论。**
   The gap bound is an **unproved explicit hypothesis**, not an axiom. The
   conditional theorem does not establish Brocard for all `n ≥ 1`.

The ten result modules, including [NthPrimeBridge](NthPrimeBridge.lean), are
integrated by [AllResults](AllResults.lean). Every local result import is bundled;
the only external imports are Mathlib and Lean. No conjecture placeholder,
external proof source, or superseded experiment is included.

## 复现 / Reproduce

Requires elan, Git, Bash and standard GNU tools (`awk`, `sha256sum`, `tee`);
there is **no Python runtime dependency**. Run from this directory:

```bash
# No Lean execution: verify bytes and preserved local axiom output.
bash scripts/verify.sh --recorded-only

# Resolve the committed lock and fetch the optional Mathlib binary cache.
lake exe cache get
lake build AllResults

# Independently collect and check transitive axioms in Lean.
bash scripts/verify.sh --audit-only
```

`bash scripts/verify.sh` builds `AllResults` and then runs the same audit.
`--hashes-only` checks the source and package SHA-256 lists without Lean.
[Audit.lean](scripts/Audit.lean) uses `Lean.collectAxioms` on an explicit list
of every local theorem and definition and throws an elaboration error for any
axiom outside `propext`, `Classical.choice`, `Quot.sound`, including `sorryAx`.
The shell parser also rejects missing/duplicate declarations and malformed or
unexpected axiom output. Fresh logs go to ignored `verification/current-*`
files; historical logs remain unchanged.

Lean is pinned to **4.33.1**, and Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`. The committed
[dependency lock](lake-manifest.json) was constructed from that revision's
clean local Mathlib manifest, adding an explicit top-level Mathlib Git entry
and marking all eight transitive dependencies inherited. Exact revisions are
locked even when upstream `inputRev` records a branch name.

## 核验范围与来源 / Evidence and provenance

- [Source hashes](verification/sources.sha256) and
  [provenance metadata](verification/provenance.json) identify the exact ten
  source files copied byte-for-byte from the checked topic11 work.
- [Preserved local logs](verification/local/) and the current
  [ten-module manifest](verification/local/verification-manifest.json) record
  the parent checks; all ten source hashes match that manifest.
- **46 项原生公理审计已通过 / Native audit of all 46 declarations passed**,
  exit code 0. The [audit log](verification/local/native-axioms.log) and
  [portable receipt](verification/local/native-audit-receipt.json) preserve the
  parent's run of `scripts/Audit.lean`. It imported byte-identical, previously
  compiled parent objects; it was not a fresh standalone Lake build. Every
  collected axiom is in the three-name allowlist above.
- The original packaging-only check covered source bytes, import closure,
  lock structure, recorded axiom output and parser rejection cases; see the
  historical [packaging check record](verification/package-check.json).
  The publisher subsequently completed a clean Linux dependency setup, rebuilt
  all ten modules and freshly audited all 46 declarations in successful
  [hosted CI run 46583465955](https://github.com/science-prince/ai-math-research-2026/actions/runs/46583465955)
  at commit `a453318bb40d84ebd0b4e45b11db5deece7a1e89`. The workflow reruns
  these checks for later changes.
- The [CI workflow](../.github/workflows/brocard-gap-obstructions.yml) pins the
  existing repository's checkout and lean-action commits, enables the Mathlib
  cache, builds `AllResults`, then independently audits all local declarations.
  Cache availability for the pinned revision is an external CI assumption.
- The [analytic audit](ANALYTIC_BOUND_AUDIT.md) explains the paper-level
  deduction `#failures with p_n ≤ Y = O_ε(Y^(7/50+ε))` using an identified
  external theorem. **这不是 Lean 定理，也不排除无限多个失例。**
  It is not a Lean theorem and still permits infinitely many failures.

## 许可 / License

Original implementation and reproduction materials: [MIT](LICENSE).
Dependencies retain their own licenses; Mathlib is Apache-2.0. See
[NOTICE](NOTICE) and the verbatim [Mathlib license](third_party/Mathlib-LICENSE).
