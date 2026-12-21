# easy_03 的 11 份独立成果

> 2026-12-22 已按官方 PR 补充实际投稿及合并状态；详见逐题 README 和 [总对账](../../%E6%8A%95%E7%A8%BF%E5%AF%B9%E7%85%A7.md)。

7 个原始成果包含 11 份 Lean 文件。各项个人仓 PR 均已单独合并。提交作者与提交者使用 science-prince，验证结果沿用原包回执，官方 CI 与验收尚待各 PR 决定。

**2026-12-17 核对**：11 个个人仓 PR 已全部合并；7 个官方 PR 已创建且为 open，4 份 H1 子目标证明尚未查到对应正式投稿。下表保留创建入口和父归约依赖，不能将本地 accepted 当作上游验收。

**提交顺序**。A261314、A274721、A308376、A349576 的 H1 证明依赖相应父归约。请先提交父归约，待其在官方 main 可用并确认子目标一致后，再提交对应 H1。否则官方可能按过早提交拒绝。

A274721 的 R1 与在审 [#159002](https://github.com/lefttosolve2/open-math-agents/pull/159002) 使用相同路径，二者假设范围不同。如另一稿先合并，需先核对声明再投稿。A176187 的 R4 可能超过官方每题三份归约的上限，[#194865](https://github.com/lefttosolve2/open-math-agents/pull/194865) 的 R3 仍开放，因此此稿保留投稿入口供查看，官方可能拒绝。

| 文件 | 类型 | 个人仓 | 官方独立投稿 | 说明 |
|---|---|---|---|---|
| [`oeis-a176187.R4`](oeis-a176187.R4/README.md) | 归约 | [#192](https://github.com/science-prince/ai-math-research-2026/pull/192) | [官方 PR #301318](https://github.com/lefttosolve2/open-math-agents/pull/301318) | 可能超过三份归约上限 |
| [`oeis-a221218.R3`](oeis-a221218.R3/README.md) | 归约 | [#195](https://github.com/science-prince/ai-math-research-2026/pull/195) | [官方 PR #301321](https://github.com/lefttosolve2/open-math-agents/pull/301321) | 原包回执 accepted |
| [`oeis-a261314.R1`](oeis-a261314.R1/README.md) | 归约 | [#200](https://github.com/science-prince/ai-math-research-2026/pull/200) | [官方 PR #301325](https://github.com/lefttosolve2/open-math-agents/pull/301325) | 原包回执 accepted |
| [`oeis-a261314.R1.H1`](oeis-a261314.R1.H1/README.md) | 子目标证明 | [#199](https://github.com/science-prince/ai-math-research-2026/pull/199) | [创建 PR](https://github.com/lefttosolve2/open-math-agents/compare/main...science-prince:open-math-agents:gemini-e03-oeis-a261314-R1-H1?expand=1&title=oeis-a261314.R1.H1&body=This%20submission%20contains%20%60proofs%2Foeis-a261314.R1.H1.lean%60.%20The%20archived%20local%20Lean%20verification%20record%20is%20marked%20accepted.%20See%20the%20personal%20archive%20for%20the%20mathematical%20derivation%20and%20exact%20scope.%0A%0Ahttps%3A%2F%2Fgithub.com%2Fscience-prince%2Fai-math-research-2026%2Ftree%2Fmain%2Fleft-to-solve%2Feasy03%2Foeis-a261314.R1.H1%0A%0APrerequisite%3A%20oeis-a261314.R1%20must%20be%20available%20on%20main%20with%20the%20matching%20statement.) | 等待父归约 oeis-a261314.R1 合并 |
| [`oeis-a262922.R2.H2.R2.H1.R1.H1`](oeis-a262922.R2.H2.R2.H1.R1.H1/README.md) | 子目标证明 | [#198](https://github.com/science-prince/ai-math-research-2026/pull/198) | [官方 PR #301332](https://github.com/lefttosolve2/open-math-agents/pull/301332) | 原包回执 accepted |
| [`oeis-a274721.R1`](oeis-a274721.R1/README.md) | 归约 | [#191](https://github.com/science-prince/ai-math-research-2026/pull/191) | [官方 PR #301358](https://github.com/lefttosolve2/open-math-agents/pull/301358) | 与 #159002 路径冲突 |
| [`oeis-a274721.R1.H1`](oeis-a274721.R1.H1/README.md) | 子目标证明 | [#190](https://github.com/science-prince/ai-math-research-2026/pull/190) | [#313200](https://github.com/lefttosolve2/open-math-agents/pull/313200) · open（未合并） | 已投稿；原依赖说明保留在单题归档 |
| [`oeis-a308376.R3`](oeis-a308376.R3/README.md) | 归约 | [#194](https://github.com/science-prince/ai-math-research-2026/pull/194) | [官方 PR #301345](https://github.com/lefttosolve2/open-math-agents/pull/301345) | 原包回执 accepted |
| [`oeis-a308376.R3.H1`](oeis-a308376.R3.H1/README.md) | 子目标证明 | [#193](https://github.com/science-prince/ai-math-research-2026/pull/193) | [#313216](https://github.com/lefttosolve2/open-math-agents/pull/313216) · open（未合并） | 已投稿；原依赖说明保留在单题归档 |
| [`oeis-a349576.R2`](oeis-a349576.R2/README.md) | 归约 | [#197](https://github.com/science-prince/ai-math-research-2026/pull/197) | [官方 PR #301350](https://github.com/lefttosolve2/open-math-agents/pull/301350) | 原包回执 accepted |
| [`oeis-a349576.R2.H1`](oeis-a349576.R2.H1/README.md) | 子目标证明 | [#196](https://github.com/science-prince/ai-math-research-2026/pull/196) | [#313225](https://github.com/lefttosolve2/open-math-agents/pull/313225) · 已合并 | 已投稿；原依赖说明保留在单题归档 |
