# original-easy04 · 10 项逐题归档

原包 8 个验证包、10 份 Lean 文件：8 份归约与 2 份子目标证明。原包称官方 lint.py 通过、独立审计 APPROVED，但 live Lean 编译未执行；本次沿用这些记录并如实披露，官方验收以实际投稿结果为准。

10 个 Lean 投稿分支各只包含一份文件，基点为官方 main。2 份子目标证明等对应父归约合并后提交。oeis-a186253.R1.H1.R1 有竞品 batch PR #253599（open，未合并）。


> 2026-12-22 更新：每行对应独立稿件。作者按仓库负责人确认统一标注；官方状态以本表及单题 README 顶部为准。2026-12-22 已逐题回同步本批 3 份官方修订版本，主源码与官方 blob 一致，旧稿单独保留。

| 成果 | 类型 | 模型+Harness | 个人仓 | 官方投稿 | 验证及依赖 |
| --- | --- | --- | --- | --- | --- |
| [mse-5049175.R2.H1.R1.H1](mse-5049175.R2.H1.R1.H1/README.md) | 子目标证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#336563](https://github.com/lefttosolve2/open-math-agents/pull/336563) · open（未合并） | 原包 lint / 审计；未执行 live Lean；等待父归约 `mse-5049175.R2.H1.R1` 进入官方 main |
| [mse-5049175.R2.H1.R1](mse-5049175.R2.H1.R1/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#330729](https://github.com/lefttosolve2/open-math-agents/pull/330729) · open（未合并） | 原包 lint / 审计；未执行 live Lean |
| [oeis-a161460.R2](oeis-a161460.R2/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#330731](https://github.com/lefttosolve2/open-math-agents/pull/330731) · open（未合并） | 原包 lint / 审计；未执行 live Lean；[修订版主源码](oeis-a161460.R2/reductions/oeis-a161460.R2.lean)，旧验证仅属原稿 |
| [oeis-a186253.R1.H1.R1](oeis-a186253.R1.H1.R1/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#330733](https://github.com/lefttosolve2/open-math-agents/pull/330733) · open（未合并） | 原包 lint / 审计；未执行 live Lean；[修订版主源码](oeis-a186253.R1.H1.R1/reductions/oeis-a186253.R1.H1.R1.lean)，旧验证仅属原稿 |
| [oeis-a186253.R1.H2.R1](oeis-a186253.R1.H2.R1/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#330735](https://github.com/lefttosolve2/open-math-agents/pull/330735) · open（未合并） | 原包 lint / 审计；未执行 live Lean |
| [oeis-a230107.R1.H2.R1.H1](oeis-a230107.R1.H2.R1.H1/README.md) | 子目标证明 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#336564](https://github.com/lefttosolve2/open-math-agents/pull/336564) · open（未合并） | 原包 lint / 审计；未执行 live Lean；等待父归约 `oeis-a230107.R1.H2.R1` 进入官方 main |
| [oeis-a230107.R1.H2.R1](oeis-a230107.R1.H2.R1/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#330736](https://github.com/lefttosolve2/open-math-agents/pull/330736) · open（未合并） | 原包 lint / 审计；未执行 live Lean |
| [oeis-a252984.R1.H2.R1](oeis-a252984.R1.H2.R1/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#330739](https://github.com/lefttosolve2/open-math-agents/pull/330739) · open（未合并） | 原包 lint / 审计；未执行 live Lean |
| [oeis-a259782.R1.H2.R1](oeis-a259782.R1.H2.R1/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#330741](https://github.com/lefttosolve2/open-math-agents/pull/330741) · open（未合并） | 原包 lint / 审计；未执行 live Lean；[修订版主源码](oeis-a259782.R1.H2.R1/reductions/oeis-a259782.R1.H2.R1.lean)，旧验证仅属原稿 |
| [oeis-a337136.R1.H1.R2](oeis-a337136.R1.H1.R2/README.md) | 归约 | Gemini 4 Neon+Gemini | [归档](https://github.com/science-prince/ai-math-research-2026/commit/5e6770f783afd8387e26b243191c418452b758ec) | [#330742](https://github.com/lefttosolve2/open-math-agents/pull/330742) · open（未合并） | 原包 lint / 审计；未执行 live Lean |


