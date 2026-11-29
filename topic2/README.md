# Topic 2 · Erdős 292 的单位分数倍增性质

本目录保存 **已知结果的更短 Lean 证明**。题目选自 Left to Solve 的 Known results / Easiest first，ID 为 `Erdos292.erdos_292.variants.two_mul`，难度 30/100。

平台提交：[PR #78893](https://github.com/lefttosolve2/open-math-agents/pull/78893)。[官方检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/46248708072)于 2026-11-29 17:58:06（Asia/Shanghai）完成，`verdict = accepted`，原始声明及公理审计均通过。

证明按官方去注释、去空白计数从 **398 缩短至 368 字符**，减少 30 字符，约 **7.54%**，满足 SHORTER PROOFS 的门槛。首次证明信用保留给原贡献者；本次短证明贡献者为 `science-prince`，工具为 Codex。

## 数学内容

定义

\[
A=\left\{n\in\mathbb N:\exists S\subseteq\{1,\ldots,n\},\ n\in S,
\ \sum_{m\in S}\frac1m=1\right\}.
\]

要证明：若 \(n\in A\) 且 \(n>1\)，则 \(2n\in A\)。

取对应的有限集合 \(S\)。若 \(1\in S\)，因为 \(n\in S\)、\(n>1\)，项 \(1\) 与正项 \(1/n\) 就使总和大于 1，产生矛盾。因此 \(1\notin S\)。构造

\[
T=\{2\}\cup\{2m:m\in S\}.
\]

倍增映射在自然数上单射，且新加入的分母 2 不在倍增后的集合中。由 \(S\subseteq\{1,\ldots,n\}\) 和 \(n\in S\)，得到 \(T\subseteq\{1,\ldots,2n\}\)、\(2n\in T\)，并且

\[
\sum_{t\in T}\frac1t=\frac12+\sum_{m\in S}\frac1{2m}
=\frac12+\frac12\sum_{m\in S}\frac1m=1.
\]

例如，\(\{2,3,6\}\) 产生 \(\{2,4,6,12\}\)，两组倒数之和均为 1。条件 \(n>1\) 保留在原始声明和独立工程中。

## 文件与复现

- [Erdos292Doubling.lean](Erdos292Doubling.lean)：直接使用 Mathlib 的独立工程，完整保留集合定义、量词和构造性证明。
- [submission](submission/Erdos292.erdos_292.variants.two_mul.lean)：平台原始单文件提交，保留原 FC import 与 `type_of%` 精确目标，字节与被验收版本相同。
- [verification](verification/metadata.json)：官方验收 JSON、PR 编号、来源、版本及 SHA-256 校验文件。
- [Audit.lean](scripts/Audit.lean)：重新检查目标类型并打印证明依赖的公理。

Lean 固定为 **4.33.1**；Mathlib 固定为 `0df444a360eaa60ab8c11dca51a86af692955474`，全部依赖由 `lake-manifest.json` 锁定。平台原始声明来自 FC commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。

安装匹配的 Lean/Elan 后，在本目录运行：

```sh
lake exe cache get
LEAN_NUM_THREADS=1 bash scripts/verify.sh
```

PowerShell：

```powershell
lake exe cache get
./scripts/verify.ps1
```

第一次准备 Mathlib 需要下载其编译缓存。验证脚本构建独立工程，再检查完整量词与公理报告。当前被核验的证明只使用 `propext`、`Classical.choice`、`Quot.sound`。共享仓库中独立的 [topic2 CI](../.github/workflows/topic2-lean.yml) 会重复这些检查。

## 来源与贡献

原文：[Erdős Problem 292](https://www.erdosproblems.com/292)，其中倍增观察署名 van Doorn。首次 Lean 证明归 `GuillaumeBAUD-coder`；398 字符基线为 `sprajs` 的 [修订](https://github.com/lefttosolve2/open-math-agents/commit/2ff4ee0f43a4508a6c581876d118bad5424892cc)。本目录的代码许可为 Apache-2.0，见 [LICENSE](LICENSE) 与 [NOTICE](NOTICE)。
