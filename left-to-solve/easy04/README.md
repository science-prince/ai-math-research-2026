# easy_04 独立成果

> 2026-12-22 已按官方 PR 补充实际投稿及合并状态；详见逐题 README 和 [总对账](../../%E6%8A%95%E7%A8%BF%E5%AF%B9%E7%85%A7.md)。

Gemini 4 Neon+Gemini：第 31–40 题共 10 道，8 道有研究进展（1 份完整 Lean 证明、4 份归约、3 项非 Lean 阶段研究），8 个个人仓 PR #213–#220 均已合并。原始交付包 24 个文件已逐项比对个人仓 Git blob，全部一致。#31 已有他人解决，#32 因已有外部解答跳过。5 个官方投稿分支各含一份 Lean 文件，作者及提交者均为 science-prince。截至 2026-12-17 核对，5 个 fork 分支存在，未查到对应的正式官方 PR。点击“创建 PR”可打开预填标题和正文的官方投稿页面。

原始交付包将 5 份 Lean 文件的本地检查标记为 accepted，并附独立审阅报告。官方 CI 与验收状态以各 PR 为准。数值研究没有对应可投稿的 Lean 文件。

| 成果 | 范围 | 个人仓 | 官方投稿 |
|---|---|---|---|
| [`oeis-a271671`](oeis-a271671/README.md) | 证明八维 f.c.c. 格上回路计数的登记目标。 | [#213](https://github.com/science-prince/ai-math-research-2026/pull/213) | [官方 PR #305857](https://github.com/lefttosolve2/open-math-agents/pull/305857) |
| [`oeis-a220848.R2.H1.R1`](oeis-a220848.R2.H1.R1/README.md) | 在父目标中排除约数数目不超过 6、奇数且约数数目为偶数、以及 12 的倍数等情况。 | [#214](https://github.com/science-prince/ai-math-research-2026/pull/214) | [官方 PR #305860](https://github.com/lefttosolve2/open-math-agents/pull/305860) |
| [`oeis-a224274.R1.H2.R1.H2.R1`](oeis-a224274.R1.H2.R1.H2.R1/README.md) | 借助模 81 的阶乘比排除 3 的幂，并分解剩余奇合数情况。 | [#215](https://github.com/science-prince/ai-math-research-2026/pull/215) | [官方 PR #305862](https://github.com/lefttosolve2/open-math-agents/pull/305862) |
| [`oeis-a249943.R1.H2.R1`](oeis-a249943.R1.H2.R1/README.md) | 建立入列下标与界的联系，证明前 19 项并将剩余情况按奇偶性和素合性拆分。 | [#216](https://github.com/science-prince/ai-math-research-2026/pull/216) | [官方 PR #305863](https://github.com/lefttosolve2/open-math-agents/pull/305863) |
| [`oeis-a308009.R1`](oeis-a308009.R1/README.md) | 构造移动最小值归约，将目标分成三个假设。 | [#217](https://github.com/science-prince/ai-math-research-2026/pull/217) | [官方 PR #305864](https://github.com/lefttosolve2/open-math-agents/pull/305864) |
| [`oeis-a243700-numerical-study`](oeis-a243700-numerical-study/README.md) | 归档有限数值计算结果与第七条斜率的猜想。 | [#218](https://github.com/science-prince/ai-math-research-2026/pull/218) | 未提供可投稿的 Lean 文件 |
| [`oeis-a089026-phase-study`](oeis-a089026-phase-study/README.md) | 近 9.86 亿组参数的报告搜索记录与调和同余研究障碍；无独立可复现程序。 | [#219](https://github.com/science-prince/ai-math-research-2026/pull/219) | 仅个人仓阶段研究 |
| [`oeis-a257348-phase-study`](oeis-a257348-phase-study/README.md) | 迭代约数和轨道的有限模排查，仅适用于被测试模数。 | [#220](https://github.com/science-prince/ai-math-research-2026/pull/220) | 仅个人仓阶段研究 |

## 数值研究的结论范围

A243700 报告记录了有限搜索中的 24 个数值见证和第七条斜率的猜想。有限多个见证不足以反驳“充分大时成立”的命题，也不能证明一条渐近斜率。[原始报告](oeis-a243700-numerical-study/NUMERICAL_REPORT.md)按交付内容保留。

[原始交付说明](README_RELEASE.md)和[阶段研究记录](open_problems_phase_progress.md)保留了其他题目的已有结果与研究障碍，相关结论以其证据范围为准。
