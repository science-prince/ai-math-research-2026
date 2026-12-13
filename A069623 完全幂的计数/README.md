# 完全幂的计数 · OEIS A069623

把区间 $[1,n]$ 中能写成 $b^k$ 的整数各数一次，其中 $b,k$ 为自然数且 $k\ge 2$。记所得个数为 $a(n)$，约定 $1=1^2$ 也计入。本文给出对每个 $n$ 都成立的上界

$$a(n)\le 2\lfloor\sqrt n\rfloor.$$

这直接推出 [Left to Solve 原目标](https://lefttosolve.com/p/oeis-a069623) $a(n)=O(\sqrt n)$。这是一份已有定理的 Lean 短证明。

## 用一个正整数记录底数和奇指数

令 $I=\{1,\ldots,\lfloor\sqrt n\rfloor\}$。所有偶次幂落在 $s\mapsto s^2$ 对 $I$ 的像里。若奇次幂的底数为 $1$，亦由平方覆盖。其余正的奇次幂可写成

$$m=(b+2)^{2t+3},\qquad b,t\ge0.$$

给它分配整数 $z=2^t(2b+1)$。由 $(b+2)^3-(2b+1)^2=b^3+2b^2+8b+7\ge0$，得到

$$z^2=4^t(2b+1)^2\le (b+2)^{2t}(b+2)^3=m\le n.$$

因此 $z\in I$。从 $z$ 唯一读出 $t=v_2(z)$，再取 $b=\lfloor(z/2^t)/2\rfloor$，就还原了 $m$。例如 $243=3^5$ 对应 $b=t=1$，故 $z=6$。逆向读取 $6=2\cdot3$ 就得到指数 $5$ 与底数 $3$。

平方映射与上述还原映射的像各至多有 $|I|$ 个元素。只需证明这两个像覆盖全部完全幂，允许同一整数有多种表示，也允许某些编码还原出超过 $n$ 的数。$n=0$ 时两个像都是空集。

## 形式化与复核

[证明文件](proofs/oeis-a069623.lean) 保留原题模块 `OMAStatements.S_oeis_a069623`。`count_bound` 证明逐点估计，`OMA.solution` 的类型为 `type_of% @OMA.S_oeis_a069623.main`。原题文件中待证明的定理只用于读取命题类型。

[本地核验记录](verification/receipt.json) 列出了依赖版本、源码摘要和内核回执。按 [固定版本](https://github.com/lefttosolve2/open-math-agents/tree/12d6c2a44d4645e33ef0ae58e748b42de086f00d) 复核时，在独立的上游检出中替换同路径证明，使用该版本指定的 formal-conjectures 与 Mathlib，再按 [官方检查流程](https://github.com/lefttosolve2/open-math-agents/blob/12d6c2a44d4645e33ef0ae58e748b42de086f00d/tools/check.sh) 核对类型和公理。[静态检查](verification/lint.json) 与 [Lean 原始输出](verification/lean.jsonl) 可逐项核对。签名检查及两个公理报告均通过，二者只使用 `propext`、`Classical.choice` 和 `Quot.sound`。

## 来源与改进

[OEIS A069623](https://oeis.org/A069623) 收录 Chayim Lowen 提出的问题及 Robert Israel 的估计。bnb9001 提交了 [Lean 陈述](https://github.com/lefttosolve2/open-math-agents/pull/13042) 和 [首份通过的证明](https://github.com/lefttosolve2/open-math-agents/pull/19517)。本稿由 science-prince 使用 Codex 完成，依照上游 [Apache 2.0 许可](https://github.com/lefttosolve2/open-math-agents/blob/12d6c2a44d4645e33ef0ae58e748b42de086f00d/LICENSE) 及 [署名说明](https://github.com/lefttosolve2/open-math-agents/blob/12d6c2a44d4645e33ef0ae58e748b42de086f00d/NOTICE) 发布。

| 同题稿件 | 上界常数 | 官方计数字符数 |
| --- | ---: | ---: |
| [1-13rm0d，主线对照稿](https://github.com/lefttosolve2/open-math-agents/pull/223158)，分开估计立方根和对数 | 7 | 3455 |
| [rickmanelius，另一投稿](https://github.com/lefttosolve2/open-math-agents/pull/17097)，按指数分成两组 | 6 | 2804 |
| 本稿，用 2 的赋值还原奇次幂 | 2 | 1757 |

计数由同版本的 [prooflen.py](https://github.com/lefttosolve2/open-math-agents/blob/12d6c2a44d4645e33ef0ae58e748b42de086f00d/tools/prooflen.py) 完成，排除注释与空白。本稿比主线对照稿减少 1698 个字符（49.15%）。上游审查结果以 [该题的替换 PR](https://github.com/lefttosolve2/open-math-agents/pull/281989) 为准。
