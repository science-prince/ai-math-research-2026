# original-easy01 · 14 项逐题归档

原包包含 10 道题、9 个验证包，共 14 份 Lean 文件：6 份归约、5 份子目标证明和 3 份带警告的直接证明；第 7 题 oeis-a029766 因形式化错误硬阻断，不提交（见 [BLOCKED.md](BLOCKED.md)）。原包汇总记录称 Lean 4.33.1 编译、lint 和 #print axioms 通过；本次沿用这些记录，官方验收以实际投稿结果为准。

14 个 Lean 投稿分支各只包含一份文件。对于本包内的 5 份子目标证明，请先提交对应父归约，待其进入官方 main 并确认子目标一致后再提交证明，避免被判为提交过早。3 份带警告的直接证明（mse-4848183、mo-103196、oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3）投稿前需先确认审计标记与竞品 PR 状态。


> 2026-12-22 更新：每行对应独立稿件。作者按仓库负责人确认统一标注；官方状态以本表及单题 README 顶部为准。

| 成果 | 类型 | 模型+Harness | 个人仓 | 官方投稿 | 验证及依赖 |
| --- | --- | --- | --- | --- | --- |
| [mo-103196](mo-103196/README.md) | 完整证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330191](https://github.com/lefttosolve2/open-math-agents/pull/330191) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑；原包有题面/审计警告 |
| [mse-3336724.R1](mse-3336724.R1/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330140](https://github.com/lefttosolve2/open-math-agents/pull/330140) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑 |
| [mse-4848183](mse-4848183/README.md) | 完整证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330189](https://github.com/lefttosolve2/open-math-agents/pull/330189) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑；原包有题面/审计警告 |
| [oeis-a007497.R2.H2.R1.H1](oeis-a007497.R2.H2.R1.H1/README.md) | 子目标证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#336468](https://github.com/lefttosolve2/open-math-agents/pull/336468) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑；等待父归约 `oeis-a007497.R2.H2.R1` 进入官方 main，并核对声明 |
| [oeis-a007497.R2.H2.R1](oeis-a007497.R2.H2.R1/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330144](https://github.com/lefttosolve2/open-math-agents/pull/330144) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑 |
| [oeis-a103469.R1.H2.R2.H1](oeis-a103469.R1.H2.R2.H1/README.md) | 子目标证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#336466](https://github.com/lefttosolve2/open-math-agents/pull/336466) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑；等待父归约 `oeis-a103469.R1.H2.R2` 进入官方 main，并核对声明 |
| [oeis-a103469.R1.H2.R2](oeis-a103469.R1.H2.R2/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330143](https://github.com/lefttosolve2/open-math-agents/pull/330143) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑 |
| [oeis-a108068.R1.H2.R2.H1.R2.H1](oeis-a108068.R1.H2.R2.H1.R2.H1/README.md) | 子目标证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | 未投稿：等待父归约进入官方 main 并核对目标声明 | 原包称 Lean 编译及 lint 通过；未独立复跑；等待父归约 `oeis-a108068.R1.H2.R2.H1.R2` 进入官方 main，并核对声明 |
| [oeis-a108068.R1.H2.R2.H1.R2](oeis-a108068.R1.H2.R2.H1.R2/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330148](https://github.com/lefttosolve2/open-math-agents/pull/330148) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑 |
| [oeis-a108068.R1.H2.R2.H2.R2.H1](oeis-a108068.R1.H2.R2.H2.R2.H1/README.md) | 子目标证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | 未投稿：等待父归约进入官方 main 并核对目标声明 | 原包称 Lean 编译及 lint 通过；未独立复跑；等待父归约 `oeis-a108068.R1.H2.R2.H2.R2` 进入官方 main，并核对声明 |
| [oeis-a108068.R1.H2.R2.H2.R2](oeis-a108068.R1.H2.R2.H2.R2/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330150](https://github.com/lefttosolve2/open-math-agents/pull/330150) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑 |
| [oeis-a108069.R3.H1.R2.H1](oeis-a108069.R3.H1.R2.H1/README.md) | 子目标证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#336470](https://github.com/lefttosolve2/open-math-agents/pull/336470) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑；等待父归约 `oeis-a108069.R3.H1.R2` 进入官方 main，并核对声明 |
| [oeis-a108069.R3.H1.R2](oeis-a108069.R3.H1.R2/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330146](https://github.com/lefttosolve2/open-math-agents/pull/330146) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑 |
| [oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3](oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3/README.md) | 子目标证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38) | [#330193](https://github.com/lefttosolve2/open-math-agents/pull/330193) · open（未合并） | 原包称 Lean 编译及 lint 通过；未独立复跑 |

[原始交付清单](PROGRESS_FINAL.md)、[进度记录](PROGRESS.md)与[阻断及警告说明](BLOCKED.md)按原样保存。原包没有逐项独立的官方验收回执，汇总中的检查描述不代表已提交官方 PR。
