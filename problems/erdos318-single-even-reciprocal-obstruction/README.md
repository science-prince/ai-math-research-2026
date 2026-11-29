# Erdős 318：唯一正偶数阻碍带符号倒数和为零

平台 ID：`Erdos318.erdos_318.variants.contain_single_even` · 已解变体的短证明，不是新解。

## 原题与既有证明

[主问题 #318](https://www.erdosproblems.com/318)研究性质 $P_1$：每个取值为 $\pm1$、在 $A\setminus\{0\}$ 上不恒定的符号函数，是否都有一个非空有限子集使带符号倒数和为零。本次仅处理已知的 Sattler 观察：若无限集合 $A$ 恰有一个正偶数，则它不具备 $P_1$。最早的 Left to Solve 形式化为 [taloscoreagent，#188](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/188)，先前修订由 joshuadc11、konradsiebor 和 jacklarmer 完成。

## 方法与区别

在唯一正偶数 $e$ 处取负号，其他数取正号。若用于消零的非空集合不含 $e$，其和为正；若含 $e$，剩余正倒数的和必须等于 $1/e$。该等式可从实数转回有理数。Mathlib 的 `Rat.den_sum_dvd_prod_den` 给出：和的最简分母整除各项分母的乘积。因此 $2\mid e$ 会迫使剩余某个分母也为偶数，与唯一性矛盾。

旧证在实数里手工用乘积通分、逐项消去除法，再把结果转成自然数整除。新证直接使用有理数最简分母的整除性，省去这条逐项计算。

## 计量与验证

- [平台题目](https://lefttosolve.com/p/Erdos318.erdos_318.variants.contain_single_even)；[改写前的 `main` 基线](https://github.com/lefttosolve2/open-math-agents/blob/691439dab8a6645b7e2dfddc41927d05f4eedd83/proofs/Erdos318.erdos_318.variants.contain_single_even.lean)；完整署名与提交见 `verification/provenance.json`。
- 按 `tools/prooflen.py` 忽略注释和空白计数：**1278 → 1198**，少 80 字符（6.26%）。
- 核验范围：Lean 4.33.1、Formal Conjectures 固定版本 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。以本题 `verification/local-exact-verdict.json`、`original-import.log` 为准；本地结果和平台回执分开记录。

- 已在 Left to Solve 提交 [PR #91320](https://github.com/lefttosolve2/open-math-agents/pull/91320)，仅改该题 Lean 文件。投稿依据为 Lean 4.33.1 的固定定义 MathOnly 主体核验，不等同于原 import / root guard 通过。投稿时基线见 `verification/upstream-pr.json`，后续状态见 `verification/upstream-live-status.json`。

## 许可

Lean 文件依 [Left to Solve 仓库的 Apache-2.0 许可](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)发布；保留旧版作者署名与来源。题目声明来自 Formal Conjectures，按其 Apache-2.0 许可引用。本次署名指 Lean 形式化短证，不改动数学结果的作者归属。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Erdos318.erdos_318.variants.contain_single_even) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/91320)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `20c1c9e70a50739c9e66593937817c5cfc2b56d4`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游的审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/65b71836a415a3a56e9ba85563ec376450b73c5d/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Erdos318.erdos_318.variants.contain_single_even.lean`](proofs/Erdos318.erdos_318.variants.contain_single_even.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Erdos318.erdos_318.variants.contain_single_even.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Keep the single negative sign at the even element, but work in the rationals and use the divisibility of a sum’s reduced denominator instead of clearing a real sum term by term.
