# oeis-a236397.R1

## 当前归档与投稿状态（2026-12-24）

- 模型 + Harness：**Gemini4neon+Gemini**（仓库负责人确认）。
- 归档日期：2026-12-22（北京时间）；已入个人仓 main。
- 成果类型：条件归约；子目标及条件结论并非原始开放问题的完整解决。
- 当前 Lean 文件：[reductions/oeis-a236397.R1.lean](reductions/oeis-a236397.R1.lean)（Git blob `d4dfdc9fdc77f1672f6d95638c3fa9ebdc9fd1cc`）。
- 官方投稿：[#334820](https://github.com/lefttosolve2/open-math-agents/pull/334820) · 开放（未合并）；blob 一致。
- 验证：原包记录 Lean 编译/检查及 lint；本次未独立复跑。

> 以下为历史原包与原入库说明，其投稿状态可能过时；以本页顶部为准。

归约（一般提升/加倍界与 n=0,2 代数基例）。原包称 Lean v4.33.1 内核真编译通过（exit 0，0 errors，0 warnings）、官方 lint `ok: true`、公理 `[propext, Classical.choice, Quot.sound]`、独立审查 APPROVED；Muse 未独立重跑编译。依赖：声明 `oeis-a236397` 已在官方 main；同槽位 batch PR #257618 未合并（2026-12-11 后无更新）。

- 投稿文件：`reductions/oeis-a236397.R1.lean`
- 原包说明：[SUBMISSION_README.md](SUBMISSION_README.md)
- 审计记录：[AUDIT.md](AUDIT.md)
