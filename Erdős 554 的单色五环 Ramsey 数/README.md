# 单色五环 Ramsey 数 / The one-colour Ramsey number of the five-cycle

`Erdos554.multicolourGraphRamsey_one_cycleGraph_five` · $R_1(C_5)=5$

## 证明 / Proof

这是既有结果的 Lean 短证明。按 Left to Solve 的脚本去除注释和空白后，原稿 **329** 字符，本稿 **308** 字符，减少 **21** 字符（**6.38%**）。 [原稿 / Baseline](https://github.com/lefttosolve2/open-math-agents/blob/99307cffc1eedb680f4b95d2fda628c730a2bbca/proofs/Erdos554.multicolourGraphRamsey_one_cycleGraph_five.lean) · [计数脚本 / Counter](https://github.com/lefttosolve2/open-math-agents/blob/99307cffc1eedb680f4b95d2fda628c730a2bbca/tools/prooflen.py)

展开定义，Ramsey 数是使每种边染色都出现单色 $C_5$ 的顶点数集合的下确界。在 $K_5$ 上，所有边的颜色都是 `Fin 1` 中的 0，恒等顶点映射把 $C_5$ 的每条边送入颜色 0 的图，因此 5 属于该集合。若 $n$ 属于该集合，对 $K_n$ 使用常值 0 染色，所得副本给出从 `Fin 5` 到 `Fin n` 的单射。本稿用 `Fin.le_of_injective` 直接得到 $5 ≤ n$，再用 `IsLeast.csInf_eq` 识别下确界。 [原命题 / Statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/554.lean#L67-L72) · [Ramsey 数定义 / Definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean#L125-L136)

This is a shorter Lean proof of an existing result. The linked counter measures 329 characters for the baseline and 308 for this version, a reduction of 21 characters (6.38%). The definition takes the infimum of the vertex counts that force a monochromatic $C_5$ in every edge colouring. Every edge of a one-coloured $K_5$ has colour 0, so the identity map gives a copy of $C_5$ in the colour-0 graph. For any qualifying $n$, apply the defining property to the constant-0 colouring of $K_n$. The resulting copy gives an injection from `Fin 5` to `Fin n`. Applying `Fin.le_of_injective` directly gives $5 ≤ n$. Now `IsLeast.csInf_eq` identifies the infimum.

## 上游状态 / Upstream status

本稿在个人研究库保留原始证明和本地核验记录。Left to Solve 同题已有 @MMexicann 的 **283** 字符稿在审。按同一固定版本复核，该稿也通过了原导入、精确目标和公理检查。 [在审 PR #105591](https://github.com/lefttosolve2/open-math-agents/pull/105591) · [版本与字符数对照](verification/upstream-comparison.json)

This repository preserves the 308-character proof and its local verification. An existing upstream pull request by @MMexicann contains a 283-character proof that also passed the same local check with the pinned versions. [Upstream PR #105591](https://github.com/lefttosolve2/open-math-agents/pull/105591)

## 复现 / Reproduction

使用 Git、Elan 和 Bash，从本包目录运行。固定 Lean **4.33.1**、Formal Conjectures **`9097e2f90e66d2f6244209cb1c07f7120d17ec53`** 与 Mathlib **`0df444a360eaa60ab8c11dca51a86af692955474`**。其余依赖由固定版本的 `lake-manifest.json` 指定。 [Lean 工具链 / Toolchain](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain) · [依赖锁文件 / Manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json)

Run the following from this package directory with Git, Elan and Bash. The verification file uses the original import and checks the root-qualified target type against the copied proof.

```bash
set -e
package_root="$(pwd -P)"
scratch="$(mktemp -d)"
git clone https://github.com/google-deepmind/formal-conjectures.git "$scratch/formal-conjectures"
cd "$scratch/formal-conjectures"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
lake exe cache get
lake build 'FormalConjectures.ErdosProblems.«554»'
cp "$package_root/verification/OriginalImport.lean" OriginalImport.lean
lake env lean OriginalImport.lean
```

本地精确核验的退出码为 `0`，公理为 `propext`、`Classical.choice`、`Quot.sound`。归档日志保留原模块文档字符串警告，只把本机文件路径换成包内相对路径。 [核验源码](verification/OriginalImport.lean) · [结果](verification/result.json) · [日志](verification/original-import.log) · [Lint](verification/lint.json)

The recorded exact check exited with code `0` and listed `propext`, `Classical.choice` and `Quot.sound`. The archived log retains the module-docstring warning and uses a package-relative path. [Verification file](verification/OriginalImport.lean) · [Result](verification/result.json) · [Log](verification/original-import.log)

## 署名与版权 / Attribution and licence

原稿署名保留给 @eitanteperman（首个五环证明）及 @VestigeClub、@katiem08（前序短证明）。本包的短证明基于该原稿。原稿受 Apache License 2.0 许可，版权所有者为 Guillaume Baud 和 Left to Solve contributors（2026）。原形式命题同样受 Apache License 2.0 许可，版权所有者为 The Formal Conjectures Authors（2026）。 [署名来源 / Source credits](https://github.com/lefttosolve2/open-math-agents/blob/99307cffc1eedb680f4b95d2fda628c730a2bbca/proofs/Erdos554.multicolourGraphRamsey_one_cycleGraph_five.lean#L3-L4) · [原题 / Problem](https://www.erdosproblems.com/554) · [原命题版权 / Statement copyright](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/554.lean#L1-L15)

The baseline credits @eitanteperman for the original five-cycle proof and @VestigeClub and @katiem08 for earlier shorter proofs. This package contains a shortened version of the baseline. The baseline and the imported formal statement are licensed under Apache License 2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors for the baseline, and Copyright 2026 The Formal Conjectures Authors for the statement. [LICENSE](LICENSE) · [NOTICE](NOTICE)
