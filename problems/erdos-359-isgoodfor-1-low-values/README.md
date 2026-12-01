# Erdős 359 — isGoodFor 1 low values

## English

This is an exact Lean 4.33.1 re-verification of Erdos359.erdos_359.variants.isGoodFor_1_low_values. Proof.lean preserves the original import FormalConjectures.ErdosProblems.«359» and the exact theorem target. verification/guarded.lean checks the exact root type type_of% @_root_.Erdos359.erdos_359.variants.isGoodFor_1_low_values and runs #print axioms OMA.solution. The public mutex runner returned exit code 0; Lean reported only propext, Classical.choice, and Quot.sound. The proof contains no sorry, native_decide, or custom axiom. Its SHA256 is a14f8efc1a527f0679fb952fb1c47f058478e4733da63a1bfe7d9797cab51e28.

The project proof-length tool counts this candidate at 1257 characters and the locally cached prior proof at 1233, so this candidate is 24 characters longer and is not a strict improvement. Main (1126) and open PR #163432 (1044) figures are reported in that PR description; their full source files were not independently fetched in this run. This is a reproducibility record only, not a new mathematical result or shorter proof. Credit remains with carl2sheriff and Riccardo Trezzi.

The PR diff scope is recorded in verification/pr-diff-scope.json and contains only files under problems/erdos-359-isgoodfor-1-low-values/. Other problem directories in the clone are pre-existing remote-main files and are not part of this PR.

## 中文

本目录对 Erdos359.erdos_359.variants.isGoodFor_1_low_values 做 Lean 4.33.1 精确重核验。Proof.lean 保留原始导入 FormalConjectures.ErdosProblems.«359» 和精确定理目标。verification/guarded.lean 检查精确 root 类型 type_of% @_root_.Erdos359.erdos_359.variants.isGoodFor_1_low_values，并执行 #print axioms OMA.solution。公共 mutex runner exit code 为 0；Lean 仅报告 propext、Classical.choice、Quot.sound。证明不含 sorry、native_decide 或自定义公理。SHA256 为 a14f8efc1a527f0679fb952fb1c47f058478e4733da63a1bfe7d9797cab51e28。

项目 proof-length 工具计数本候选为 1257 字符，本地缓存的既有证明为 1233 字符，因此本稿多 24 字符，不构成严格改进。主线 1126 与开放 PR #163432 的 1044 是该 PR 描述中的报告数值；本轮未能独立获取其完整源码。本提交只记录可复现核验，不是新数学结果或短证；保留 carl2sheriff 和 Riccardo Trezzi 的原有署名。

verification/pr-diff-scope.json 记录 PR 变更范围，仅含 problems/erdos-359-isgoodfor-1-low-values/ 下的文件。克隆仓库其他题目目录是远端 main 的既有文件，不属于本 PR。
