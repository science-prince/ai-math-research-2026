# Erdős 292 的乘法封闭性

**Multiplicative closure of largest Egyptian-fraction denominators**

能作为 1 的有限单位分数分解中最大分母的正整数构成一个乘法封闭的集合。这个工程复现该已知结论的一份更短 Lean 证明。提交由 `science-prince` 使用 Codex 完成。 [中英证明解读](SOLUTION.md)

The set of largest denominators in finite Egyptian-fraction representations of 1 is closed under multiplication. This project reproduces a shorter Lean proof of that result. The official counter reports **766 → 700 characters**, saving **66 characters (8.62%)**. [Original PR #79617](https://github.com/lefttosolve2/open-math-agents/pull/79617) · [Pinned counting tool](https://github.com/lefttosolve2/open-math-agents/blob/b137b366d5431b9908a2f265a1f5cc2104b85c2a/tools/prooflen.py)

## 验收与复现 · Verification and reproduction

- 上游检查在 2026-11-29 18:12:17（上海时间）接受了原始导入和精确目标，公理为 `propext`、`Classical.choice`、`Quot.sound`。官方验收与合并状态可分别在运行记录和 PR 查看。 [官方运行](https://github.com/lefttosolve2/open-math-agents/actions/runs/46249650650) · [验收回执](verification/verdict.json)
- [平台提交文件](submission/Erdos292.erdos_292.variants.mul.lean)与上游 PR 中的提交使用同一个 Git blob。[独立工程](Erdos292Multiplication.lean)复用其证明体，并显式重述固定上游版本里的集合 `A` 和命题。 [上游定义和命题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/292.lean#L34-L74) · [版本与署名](verification/provenance.json)
- The upstream checker accepted the pinned original import and exact goal. The standalone package checks the same definition, statement and proof body against pinned Mathlib. [SHA-256 checksums](verification/proof.sha256) · [Standalone CI](../.github/workflows/erdos292-multiplication-lean.yml)

安装 Elan，进入本目录后下载固定版本的 Mathlib 缓存，再运行对应的检查脚本。Install Elan, enter this directory, fetch the pinned Mathlib cache, and run the check for your shell.

```bash
lake exe cache get
bash scripts/verify.sh
```

```powershell
lake exe cache get
& './scripts/verify.ps1'
```

脚本构建 Lean 工程，独立检查完整命题，并核对公理报告。The scripts build the package, type-check the full proposition and check the axiom report. [Audit source](scripts/Audit.lean)

## 来源与署名 · Sources and credit

乘法封闭性由 Straus 观察到。平台的首份 Lean 证明归 `GuillaumeBAUD-coder`，本次与 `dmae97` 的 766 字符版本比较。The formal statement credits Straus. GuillaumeBAUD-coder wrote the first platform proof, and dmae97 authored the 766-character comparison revision. [Erdős Problem 292](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/292.lean#L20-L42) · [First platform proof](https://github.com/lefttosolve2/open-math-agents/commit/75a6ee987910761bceb793f1af086b50c201abc0) · [Baseline proof](https://github.com/lefttosolve2/open-math-agents/blob/b137b366d5431b9908a2f265a1f5cc2104b85c2a/proofs/Erdos292.erdos_292.variants.mul.lean) · [License](LICENSE) · [Notice](NOTICE)
