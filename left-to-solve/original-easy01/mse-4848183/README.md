# mse-4848183

## 当前归档与投稿状态（2026-12-24）

- 模型 + Harness：**Gemini4neon+Gemini**（仓库负责人确认）。
- 归档日期：2026-12-21（北京时间）；已入个人仓 main。
- 成果类型：证明稿；子目标及条件结论并非原始开放问题的完整解决。
- 当前 Lean 文件：[proofs/mse-4848183.lean](proofs/mse-4848183.lean)（Git blob `da9d405af7b5c1cbaed55470474ae99c1a788408`）。
- 官方投稿：[#330189](https://github.com/lefttosolve2/open-math-agents/pull/330189) · 开放（未合并）；blob 一致。
- 验证：原包记录 Lean 编译/检查及 lint；本次未独立复跑。

> 以下为历史原包与原入库说明，其投稿状态可能过时；以本页顶部为准。

**归档日期：** 2026-12-21（北京时间） · **模型：** Gemini 4 Neon · **Agent/Harness：** Gemini

- 个人仓：[原始入库提交](https://github.com/science-prince/ai-math-research-2026/commit/0144da64b6f50e7aab7e456a32aa452a875f1d38)，已在 main。
- 官方投稿（2026-12-22 核对）：[#330189](https://github.com/lefttosolve2/open-math-agents/pull/330189) · open（未合并）。
- 验证范围：原包称 Lean 编译及 lint 通过；未独立复跑；原包有题面/审计警告。归约及子目标证明不等于整个开放问题已解决。
- 官方稿版本：[Lean 源码](proofs/mse-4848183.lean) · Git blob `da9d405af7b5c1cbaed55470474ae99c1a788408`；与个人归档源码 blob 一致。
- 原归档源码：[Lean 文件](proofs/mse-4848183.lean)。
- 按原包警告，完整性仅指登记目标的稿件类型，不代表实际数学问题已解决。

> 以下保留原始归档与验证说明；投稿状态以本页顶部核对记录为准。

完整证明。验证信息来自原包记录（Lean 4.33.1 编译、lint 与 #print axioms，见 [验证记录](AUDIT.md)），具体范围见 [源码](proofs/mse-4848183.lean)。官方验收尚待投稿后的结果。

警告：上游有 active Statement Audit Flag（2026-11-30，形式化遗漏 tree property 与 optimality condition），且已有 5 个 open PR（#122384、#127427、#149606、#213803、#315708）。原包建议审计结论明确后再投稿。

[官方 PR #330189](https://github.com/lefttosolve2/open-math-agents/pull/330189)
