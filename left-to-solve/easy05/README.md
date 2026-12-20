# Easy 05 的 14 项独立归档

原包包含 9 份归约、4 份子目标证明和 1 份独立子目标反证，涉及 10 道题。每份均通过独立个人仓 PR 归档。原包汇总记录称 Lean 4.33.1 严格编译、lint 和独立审阅通过；本次沿用这些记录，官方验收以实际投稿结果为准。

13 个 Lean 投稿分支各只包含一份文件，提交作者及提交者为 science-prince。对于本包内的 4 份子目标证明，请先提交对应父归约，待其进入官方 main 并确认子目标一致后再提交证明，避免被判为提交过早。第 49 题子目标反证的官方开关尚未启用，暂未建立普通官方 PR。

| 成果 | 类型 | 个人仓 | 官方投稿 | 依赖 |
|---|---|---|---|---|
| [`oeis-a006018.R1.H1.R1`](oeis-a006018.R1.H1.R1/README.md) | 归约 | [#247](https://github.com/science-prince/ai-math-research-2026/pull/247) | [官方 PR #308315](https://github.com/lefttosolve2/open-math-agents/pull/308315) | 原包称验证通过 |
| [`oeis-a082991.R1.H2.R1`](oeis-a082991.R1.H2.R1/README.md) | 归约 | [#248](https://github.com/science-prince/ai-math-research-2026/pull/248) | [官方 PR #308316](https://github.com/lefttosolve2/open-math-agents/pull/308316) | 原包称验证通过 |
| [`oeis-a082991.R1.H2.R1.H1`](oeis-a082991.R1.H2.R1.H1/README.md) | 子目标证明 | [#243](https://github.com/science-prince/ai-math-research-2026/pull/243) | [官方 PR #326248](https://github.com/lefttosolve2/open-math-agents/pull/326248) | 等待父归约 `oeis-a082991.R1.H2.R1` 进入官方 main，并核对声明 |
| [`oeis-a205510.R3`](oeis-a205510.R3/README.md) | 归约 | [#249](https://github.com/science-prince/ai-math-research-2026/pull/249) | [官方 PR #308321](https://github.com/lefttosolve2/open-math-agents/pull/308321) | 原包称验证通过 |
| [`oeis-a205510.R3.H2`](oeis-a205510.R3.H2/README.md) | 子目标证明 | [#244](https://github.com/science-prince/ai-math-research-2026/pull/244) | [官方 PR #326360](https://github.com/lefttosolve2/open-math-agents/pull/326360) | 等待父归约 `oeis-a205510.R3` 进入官方 main，并核对声明 |
| [`oeis-a249565.R1`](oeis-a249565.R1/README.md) | 归约 | [#250](https://github.com/science-prince/ai-math-research-2026/pull/250) | [官方 PR #308323](https://github.com/lefttosolve2/open-math-agents/pull/308323) | 原包称验证通过 |
| [`oeis-a249565.R1.H1`](oeis-a249565.R1.H1/README.md) | 子目标证明 | [#245](https://github.com/science-prince/ai-math-research-2026/pull/245) | [官方 PR #326362](https://github.com/lefttosolve2/open-math-agents/pull/326362) | 等待父归约 `oeis-a249565.R1` 进入官方 main，并核对声明 |
| [`oeis-a345257.R1.H3.R1`](oeis-a345257.R1.H3.R1/README.md) | 归约 | [#251](https://github.com/science-prince/ai-math-research-2026/pull/251) | [官方 PR #308324](https://github.com/lefttosolve2/open-math-agents/pull/308324) | 原包称验证通过 |
| [`oeis-a363381.R2.H2.R1`](oeis-a363381.R2.H2.R1/README.md) | 归约 | [#252](https://github.com/science-prince/ai-math-research-2026/pull/252) | [官方 PR #308326](https://github.com/lefttosolve2/open-math-agents/pull/308326) | 原包称验证通过 |
| [`oeis-a394752.R1.H2.R1`](oeis-a394752.R1.H2.R1/README.md) | 归约 | [#253](https://github.com/science-prince/ai-math-research-2026/pull/253) | [官方 PR #308328](https://github.com/lefttosolve2/open-math-agents/pull/308328) | 原包称验证通过 |
| [`oeis-a400000.R1.H2.R1`](oeis-a400000.R1.H2.R1/README.md) | 归约 | [#254](https://github.com/science-prince/ai-math-research-2026/pull/254) | [官方 PR #308329](https://github.com/lefttosolve2/open-math-agents/pull/308329) | 原包称验证通过 |
| [`oeis-a401145.R1.H2.R1`](oeis-a401145.R1.H2.R1/README.md) | 归约 | [#255](https://github.com/science-prince/ai-math-research-2026/pull/255) | [官方 PR #308330](https://github.com/lefttosolve2/open-math-agents/pull/308330) | 原包称验证通过 |
| [`oeis-a401145.R1.H2.R1.H1`](oeis-a401145.R1.H2.R1.H1/README.md) | 子目标证明 | [#246](https://github.com/science-prince/ai-math-research-2026/pull/246) | [官方 PR #326364](https://github.com/lefttosolve2/open-math-agents/pull/326364) | 等待父归约 `oeis-a401145.R1.H2.R1` 进入官方 main，并核对声明 |
| [`OeisA93818.conjecture.R1.H2.disproof`](OeisA93818.conjecture.R1.H2.disproof/README.md) | 子目标反证 | [#256](https://github.com/science-prince/ai-math-research-2026/pull/256) | 官方子目标反证开关未启用 | 反证子目标，不是原题 |


[原始交付清单](README_RELEASE.md)、[验证及审阅汇总](AUDIT_REPORTS.md)与[研究资料](RESEARCH_DOSSIER.md)按原样保存。原包没有逐项独立的官方验收回执，汇总中的检查描述不代表已提交官方 PR。
