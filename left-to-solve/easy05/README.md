# Easy 05 的 14 项独立归档

> 2026-12-22 已按官方 PR 补充实际投稿及合并状态；详见逐题 README 和 [总对账](../../%E6%8A%95%E7%A8%BF%E5%AF%B9%E7%85%A7.md)。

原包包含 9 份归约、4 份子目标证明和 1 份独立子目标反证，涉及 10 道题。每份均通过独立个人仓 PR 归档。原包汇总记录称 Lean 4.33.1 严格编译、lint 和独立审阅通过；本次沿用这些记录，官方验收以实际投稿结果为准。

13 个 Lean 投稿分支各只包含一份文件，提交作者及提交者为 science-prince。对于本包内的 4 份子目标证明，请先提交对应父归约，待其进入官方 main 并确认子目标一致后再提交证明，避免被判为提交过早。第 49 题子目标反证的官方开关尚未启用，暂未建立普通官方 PR。

| 成果 | 类型 | 个人仓 | 官方投稿 | 依赖 |
|---|---|---|---|---|
| [`oeis-a006018.R1.H1.R1`](oeis-a006018.R1.H1.R1/README.md) | 归约 | [#247](https://github.com/science-prince/ai-math-research-2026/pull/247) | [#308315](https://github.com/lefttosolve2/open-math-agents/pull/308315) · 已合并 | 原包称验证通过 |
| [`oeis-a082991.R1.H2.R1`](oeis-a082991.R1.H2.R1/README.md) | 归约 | [#248](https://github.com/science-prince/ai-math-research-2026/pull/248) | [#308316](https://github.com/lefttosolve2/open-math-agents/pull/308316) · 已合并 | 原包称验证通过 |
| [`oeis-a082991.R1.H2.R1.H1`](oeis-a082991.R1.H2.R1.H1/README.md) | 子目标证明 | [#243](https://github.com/science-prince/ai-math-research-2026/pull/243) | [#326248](https://github.com/lefttosolve2/open-math-agents/pull/326248) · open（未合并） | 已投稿；原依赖说明保留在单题归档 |
| [`oeis-a205510.R3`](oeis-a205510.R3/README.md) | 归约 | [#249](https://github.com/science-prince/ai-math-research-2026/pull/249) | [#308321](https://github.com/lefttosolve2/open-math-agents/pull/308321) · 已合并 | 原包称验证通过 |
| [`oeis-a205510.R3.H2`](oeis-a205510.R3.H2/README.md) | 子目标证明 | [#244](https://github.com/science-prince/ai-math-research-2026/pull/244) | [#326360](https://github.com/lefttosolve2/open-math-agents/pull/326360) · open（未合并） | 已投稿；原依赖说明保留在单题归档 |
| [`oeis-a249565.R1`](oeis-a249565.R1/README.md) | 归约 | [#250](https://github.com/science-prince/ai-math-research-2026/pull/250) | [#308323](https://github.com/lefttosolve2/open-math-agents/pull/308323) · 已合并 | 原包称验证通过 |
| [`oeis-a249565.R1.H1`](oeis-a249565.R1.H1/README.md) | 子目标证明 | [#245](https://github.com/science-prince/ai-math-research-2026/pull/245) | [#326362](https://github.com/lefttosolve2/open-math-agents/pull/326362) · open（未合并） | 已投稿；原依赖说明保留在单题归档 |
| [`oeis-a345257.R1.H3.R1`](oeis-a345257.R1.H3.R1/README.md) | 归约 | [#251](https://github.com/science-prince/ai-math-research-2026/pull/251) | [#308324](https://github.com/lefttosolve2/open-math-agents/pull/308324) · 已合并 | 原包称验证通过 |
| [`oeis-a363381.R2.H2.R1`](oeis-a363381.R2.H2.R1/README.md) | 归约 | [#252](https://github.com/science-prince/ai-math-research-2026/pull/252) | [#308326](https://github.com/lefttosolve2/open-math-agents/pull/308326) · 已合并 | 原包称验证通过 |
| [`oeis-a394752.R1.H2.R1`](oeis-a394752.R1.H2.R1/README.md) | 归约 | [#253](https://github.com/science-prince/ai-math-research-2026/pull/253) | [#308328](https://github.com/lefttosolve2/open-math-agents/pull/308328) · 已合并 | 原包称验证通过 |
| [`oeis-a400000.R1.H2.R1`](oeis-a400000.R1.H2.R1/README.md) | 归约 | [#254](https://github.com/science-prince/ai-math-research-2026/pull/254) | [#308329](https://github.com/lefttosolve2/open-math-agents/pull/308329) · 已合并 | 原包称验证通过 |
| [`oeis-a401145.R1.H2.R1`](oeis-a401145.R1.H2.R1/README.md) | 归约 | [#255](https://github.com/science-prince/ai-math-research-2026/pull/255) | [#308330](https://github.com/lefttosolve2/open-math-agents/pull/308330) · 已合并 | 原包称验证通过 |
| [`oeis-a401145.R1.H2.R1.H1`](oeis-a401145.R1.H2.R1.H1/README.md) | 子目标证明 | [#246](https://github.com/science-prince/ai-math-research-2026/pull/246) | [#326364](https://github.com/lefttosolve2/open-math-agents/pull/326364) · open（未合并） | 已投稿；原依赖说明保留在单题归档 |
| [`OeisA93818.conjecture.R1.H2.disproof`](OeisA93818.conjecture.R1.H2.disproof/README.md) | 子目标反证 | [#256](https://github.com/science-prince/ai-math-research-2026/pull/256) | 官方子目标反证开关未启用 | 反证子目标，不是原题 |


[原始交付清单](README_RELEASE.md)、[验证及审阅汇总](AUDIT_REPORTS.md)与[研究资料](RESEARCH_DOSSIER.md)按原样保存。原包没有逐项独立的官方验收回执，汇总中的检查描述不代表已提交官方 PR。
