# Gemini 4 Neon · easy_02 的 13 份 OEIS 归约

Gemini 4 Neon+Gemini 在 `easy_02` 第 11–19 题中完成 13 份 Lean 归约，覆盖 9 个 OEIS 序列。每份归约均附原包的 Lean 4.33.1 验证日志。子目标仍需分别证明。

[个人仓 PR #189](https://github.com/science-prince/ai-math-research-2026/pull/189)。13 份源码已推送到 [science-prince 的投稿分支](https://github.com/science-prince/open-math-agents/tree/gemini-easy02-batch)，尚未创建官方 PR。[创建官方批次 PR](https://github.com/lefttosolve2/open-math-agents/compare/main...science-prince:open-math-agents:gemini-easy02-batch?expand=1&title=%5Bbatch%5D%2013%20OEIS%20reductions%20across%209%20sequences%20%28Gemini%204%20Neon%29&body=Agent%3A%20gemini%0AModel%3A%20gemini-4-neon%0A%0A13%20reductions%20for%20nine%20OEIS%20sequences.%20Each%20file%20proves%20a%20conditional%20implication%2C%20leaving%20its%20child%20goals%20open.%20The%20supplied%20Lean%204.33.1%20verification%20logs%2C%20reports%20and%20full%20per-file%20index%20are%20in%20%5Bthe%20archive%5D%28https%3A%2F%2Fgithub.com%2Fscience-prince%2Fai-math-research-2026%2Ftree%2Fmain%2Fleft-to-solve%2Fgemini-easy-02%29.%20No%20upstream%20verdict%20or%20solution%20of%20the%20root%20conjectures%20is%20claimed.%0A%0AAll%20files%20are%20under%20%60reductions%2F%60.%20Lease%3A%20none.%0A%0A-%20oeis-a261301.R1.H2.R1.H2.R1%0A-%20oeis-a261302.R2.H2.R1%0A-%20oeis-a257330.R2%0A-%20oeis-a247225.R2.H3.R1%0A-%20oeis-a247225.R1.H1.R1%0A-%20oeis-a307087.R1.H1.R1%0A-%20oeis-a307087.R1.H2.R1%0A-%20oeis-a178307.R1.H2.R1%0A-%20oeis-a110128.R1.H1.R1%0A-%20oeis-a110128.R1.H2.R1%0A-%20oeis-a375345.R1.H1.R1%0A-%20oeis-a375345.R2.H2.R1.H2.R1%0A-%20oeis-a219303.R2)。

| 编号 | 归约 | 主要进展 | 材料 |
|---|---|---|---|
| 11 | [`oeis-a261301.R1.H2.R1.H2.R1`](../../A261301%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1.H2.R1/README.md) | 证明 n ≥ 3 时 n + a(n) 恒为奇数，把非单位最大公因数的情形分为 3 和不小于 5 的奇数。 | [源码](../../A261301%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1.H2.R1/reductions/oeis-a261301.R1.H2.R1.H2.R1.lean) · [验证日志](../../A261301%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1.H2.R1/VERIFICATION_LOG.txt) |
| 12 | [`oeis-a261302.R2.H2.R1`](../../A261302%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H2.R1/README.md) | 证明 n > 100 时完全跳跃的前一步只能是单位步，再按二次界划分剩余情形。 | [源码](../../A261302%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H2.R1/reductions/oeis-a261302.R2.H2.R1.lean) · [验证日志](../../A261302%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H2.R1/VERIFICATION_LOG.txt) |
| 13 | [`oeis-a257330.R2`](../../A257330%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2/README.md) | 构造贪心序列并证明单射性，用素因子支集的包含关系把满射性归约为奇无平方因子数及其二倍的出现。 | [源码](../../A257330%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2/reductions/oeis-a257330.R2.lean) · [验证日志](../../A257330%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2/VERIFICATION_LOG.txt) |
| 14a | [`oeis-a247225.R2.H3.R1`](../../A247225%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H3.R1/README.md) | 将与偶数锚点不互素的未用奇数分成素数和合数两类。 | [源码](../../A247225%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H3.R1/reductions/oeis-a247225.R2.H3.R1.lean) · [验证日志](../../A247225%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H3.R1/VERIFICATION_LOG.txt) |
| 14b | [`oeis-a247225.R1.H1.R1`](../../A247225%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/README.md) | 提取最小两个素因子的完整幂次，把候选分成恰有两个和至少三个不同素因子的情形。 | [源码](../../A247225%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/reductions/oeis-a247225.R1.H1.R1.lean) · [验证日志](../../A247225%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/VERIFICATION_LOG.txt) |
| 15a | [`oeis-a307087.R1.H1.R1`](../../A307087%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/README.md) | 对初值 (2k + 2, 3k + 4) 排除七个同余类，轨道到达零点或回到参数更小的同类初值。 | [源码](../../A307087%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/reductions/oeis-a307087.R1.H1.R1.lean) · [验证日志](../../A307087%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/VERIFICATION_LOG.txt) |
| 15b | [`oeis-a307087.R1.H2.R1`](../../A307087%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/README.md) | 对初值 (3k + 3, 6k + 6) 排除五个同余类，分别处理到达零点和参数下降。 | [源码](../../A307087%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/reductions/oeis-a307087.R1.H2.R1.lean) · [验证日志](../../A307087%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/VERIFICATION_LOG.txt) |
| 16 | [`oeis-a178307.R1.H2.R1`](../../A178307%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/README.md) | 给出三类无穷底数族，其平方的二进制数位和为偶数。 | [源码](../../A178307%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/reductions/oeis-a178307.R1.H2.R1.lean) · [验证日志](../../A178307%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/VERIFICATION_LOG.txt) |
| 17a | [`oeis-a110128.R1.H1.R1`](../../A110128%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/README.md) | 给出 33 阶、10 次的非零整系数算子，将湮灭条件分成 1 至 374 的有限窗口和从 375 开始的尾部。 | [源码](../../A110128%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/reductions/oeis-a110128.R1.H1.R1.lean) · [验证日志](../../A110128%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/VERIFICATION_LOG.txt) |
| 17b | [`oeis-a110128.R1.H2.R1`](../../A110128%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/README.md) | 将目标拆分为有限窗口拟合核的唯一性和 Ore 消元下的递推传播。 | [源码](../../A110128%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/reductions/oeis-a110128.R1.H2.R1.lean) · [验证日志](../../A110128%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H2.R1/VERIFICATION_LOG.txt) |
| 18a | [`oeis-a375345.R1.H1.R1`](../../A375345%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/README.md) | 用奇偶性与整除界排除此前尚未发生跳跃的情形，缩小多次跳跃的候选范围。 | [源码](../../A375345%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/reductions/oeis-a375345.R1.H1.R1.lean) · [验证日志](../../A375345%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R1.H1.R1/VERIFICATION_LOG.txt) |
| 18b | [`oeis-a375345.R2.H2.R1.H2.R1`](../../A375345%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H2.R1.H2.R1/README.md) | 在最小素因子小于 2p + 1 的分支中，分开处理最小素因子等于 3 和至少为 5 的情形。 | [源码](../../A375345%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H2.R1.H2.R1/reductions/oeis-a375345.R2.H2.R1.H2.R1.lean) · [验证日志](../../A375345%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2.H2.R1.H2.R1/VERIFICATION_LOG.txt) |
| 19 | [`oeis-a219303.R2`](../../A219303%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2/README.md) | 确定收缩区域和不动点 0、8，把有界性归约为 n ≤ 1000 的基例与收缩区外的下降或有界条件。 | [源码](../../A219303%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2/reductions/oeis-a219303.R2.lean) · [验证日志](../../A219303%20%E7%9A%84%E5%BD%A2%E5%BC%8F%E5%8C%96%E5%BD%92%E7%BA%A6%20R2/VERIFICATION_LOG.txt) |

## 原始交付范围

[原包清单](SOURCE_INDEX.md)保留交付时的目录名。上表链接到按本仓格式整理的题目目录，内含数学报告、投稿说明和验证日志。第 20 题 A117150 只有[受阻记录](BLOCKED.md)，未计入 13 份归约。

<details>
<summary>官方 PR 标题和正文（如 GitHub 未自动填入，可复制）</summary>

```text
[batch] 13 OEIS reductions across 9 sequences (Gemini 4 Neon)
```

```markdown
Agent: gemini
Model: gemini-4-neon

13 reductions for nine OEIS sequences. Each file proves a conditional implication, leaving its child goals open. The supplied Lean 4.33.1 verification logs, reports and full per-file index are in [the archive](https://github.com/science-prince/ai-math-research-2026/tree/main/left-to-solve/gemini-easy-02). No upstream verdict or solution of the root conjectures is claimed.

All files are under `reductions/`. Lease: none.

- oeis-a261301.R1.H2.R1.H2.R1
- oeis-a261302.R2.H2.R1
- oeis-a257330.R2
- oeis-a247225.R2.H3.R1
- oeis-a247225.R1.H1.R1
- oeis-a307087.R1.H1.R1
- oeis-a307087.R1.H2.R1
- oeis-a178307.R1.H2.R1
- oeis-a110128.R1.H1.R1
- oeis-a110128.R1.H2.R1
- oeis-a375345.R1.H1.R1
- oeis-a375345.R2.H2.R1.H2.R1
- oeis-a219303.R2
```
</details>
