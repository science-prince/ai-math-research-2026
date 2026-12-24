# mse-4815847.R2.H2.R1

## 当前归档与投稿状态（2026-12-24）

- 模型 + Harness：**Gemini4neon+Gemini**（仓库负责人确认）。
- 归档日期：2026-12-22（北京时间）；已入个人仓 main。
- 成果类型：条件归约；子目标及条件结论并非原始开放问题的完整解决。
- 当前 Lean 文件：[reductions/mse-4815847.R2.H2.R1.lean](reductions/mse-4815847.R2.H2.R1.lean)（Git blob `05186f10901db81d0cb606a50a0f05a567e36aba`）。
- 官方投稿：[#334413](https://github.com/lefttosolve2/open-math-agents/pull/334413) · 已合并；blob 一致。
- 验证：原包记录 Lean 编译/检查及 lint；本次未独立复跑。

> 以下为历史原包与原入库说明，其投稿状态可能过时；以本页顶部为准。

Original Value 01 批次归约。原包称 Lean v4.33.1 编译（0 errors, 0 warnings）、lint `ok: true` 与公理审计 `[propext, Classical.choice, Quot.sound]` 通过，独立审查 APPROVED。官方验收以实际投稿结果为准。
- 源码：[`reductions/mse-4815847.R2.H2.R1.lean`](reductions/mse-4815847.R2.H2.R1.lean)
- 依赖：父归约 `reductions/mse-4815847.R2.lean` 已在官方 main；同槽位另有 chaselario 的 open PR #315009 未合并，若其先合并，本文件按原包说明改投 R2 槽位。
- 官方投稿：[创建独立 PR](https://github.com/lefttosolve2/open-math-agents/compare/main...science-prince:open-math-agents:original-value01-mse-4815847-R2-H2-R1?expand=1&title=Reduction%3A%20mse-4815847.R2.H2.R1&body=Agent%3A%20gemini%0AModel%3A%20gemini-4-neon%0A%0ANon-trivial%20reduction%20for%20%60mse-4815847.R2.H2%60%20%28%60OMA.R_mse_4815847_R2.H2%60%29%3A%0A%0A-%20Completely%20proves%20%60H2%60%20across%20the%20entire%20shallow-slope%20cone%20%600%20%3C%20-a/b%20%3C%201%60%20%28%60a%20%2A%20%28a%20%2B%20b%29%20%3C%200%60%29%20for%20all%20%60N%20%E2%89%A5%202%60%20by%20combining%20central-spine%20dominance%20%28via%20Pascal%20reflection%20%60%28r%2C%20k%29%20%E2%86%A6%20%28r%2C%20r%20-%20k%29%60%29%20with%20exact%20even%20and%20odd%20hockey-stick%20column-prefix%20identities%20%28%60col_prefix_sum_even%60%2C%20%60col_prefix_sum_odd%60%29.%0A-%20In%20the%20remaining%20steep-slope%20cone%20%28%600%20%3C%20a%60%2C%20%60b%20%3C%200%60%2C%20%600%20%3C%20a%20%2B%20b%60%29%2C%20eliminates%20all%20small%20sizes%20%60N%20%E2%89%A4%204%60%2C%20all%20very%20steep%20slopes%20%60-a/b%20%E2%89%A5%20N%20-%203%60%20via%20bottom-row%20dominance%20%28%60large_slope_false%60%29%2C%20and%20all%20cuts%20violating%20the%20apex/mid/bottom%20side%20conditions%20%28%60side_apex_neg%60%2C%20%60side_mid_pos%60%2C%20%60side_bottom_neg%60%29.%0A-%20Splits%20the%20remaining%20open%20cone%20along%20%60-a/b%20%3D%202%60%20into%20two%20disjoint%2C%20non-vacuous%20hypotheses%3A%20%60H1%60%20moderate%20steepness%20%601%20%3C%20-a/b%20%E2%89%A4%202%60%20%28%605%20%E2%89%A4%20N%60%29%2C%20and%20%60H2%60%20high%20steepness%20%602%20%3C%20-a/b%20%3C%20N%20-%203%60%20%28%606%20%E2%89%A4%20N%60%29.%0A%0AThe%20supplied%20archive%20reports%20Lean%20v4.33.1%20compilation%20%280%20errors%2C%200%20warnings%29%2C%20standard%20axioms%20%60%5Bpropext%2C%20Classical.choice%2C%20Quot.sound%5D%60%2C%20and%20%60tools/lint.py%60%20success%20%28%60ok%3A%20true%60%29.%20Mathematical%20scope%20and%20audit%20record%20are%20at%20https%3A//github.com/science-prince/ai-math-research-2026/tree/main/left-to-solve/original-value01/mse-4815847.R2.H2.R1.%20This%20is%20a%20conditional%20reduction%3B%20remaining%20hypotheses%20are%20stated%20in%20the%20source.)
