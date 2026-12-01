# Agoh–Giuga 猜想两种表述的完整等价性

上游 PR [#90043](https://github.com/lefttosolve2/open-math-agents/pull/90043) 已合并。下方验证回执保留检查时的状态和精确源码。


**已提交并通过 Left to Solve 官方验收。**

| 项目 | 已核对结果 |
|---|---|
| 精确题目 | `AgohGiuga.agoh_giuga.variants.equivalence` |
| 选题入口 | `sort=easiest`，平台难度 30 |
| 贡献类型 | 已有完整结果的短证明，保留原署名 `@ZenimXD` |
| 投稿人 | 个人账号 `science-prince`，显示名 WZMStudio，ID 94740898 |
| 上游 PR | #90043 |
| 官方工作流 | `check-proof`，run 46263182601，SUCCESS |
| 官方原始 verdict | `accepted` |
| 允许公理 | `propext`、`Classical.choice`、`Quot.sound` |
| 官方字符计数 | 7296 → 6716，减少 580（7.95%） |
| 提交 SHA | `af34359b9f7fe29a19e251fee8e2fb52ac6f4214` |
| 核验时的合并状态 | OPEN，尚未合并；不声称积分已入账 |

完成的是两种判据对每个自然数 n ≥ 2 的等价性，进而得到两个猜想等价。**没有证明 Agoh–Giuga 猜想本身成立。**

## 数学内容与改进

[中文数学解答](数学解答.md) 给出完整证明，包含 n = 2、偶数 n > 2 的排除，以及奇数情形的 Faulhaber 与分母互素论证。

原有证明的完整分母转换链保持不变。本次用整数平移不改变分母的引理简化平方自由分母论证，直接整理 Faulhaber 的 Bernoulli 主项，并用标准区间反射求和引理替代手工构造双射。

## 可审计文件

- [最终 Lean 证明](proofs/AgohGiuga.agoh_giuga.variants.equivalence.lean)：平台唯一修改的文件，原 import 和原目标保持一致。
- [最终验收汇总](verification/final-verification.json)：题目、身份、PR、提交 SHA、原始 artifact 哈希与远端字节一致性。
- [官方原始 verdict](verification/official/verdict/verdict.json) 与 [官方 PR 编号](verification/official/verdict/pr.txt)。
- [官方工作流元数据](verification/official-run.json) 与 [投稿回执](verification/upstream-pr.json)。
- [原证明](verification/baseline.lean) 与 [来源记录](verification/source-provenance.json)。
- [三个改动引理的本机核验](verification/changed-lemmas-verdict.json)。
- [有限范围精确数值检查](verification/numeric-sanity.json)：n = 2…120，共 119 例；只作辅助，不代替证明。

完整命题的正式验收来自官方 CI。本机成功编译原题依赖模块，并通过三个改动引理的窄范围检查；本机完整检查因共享内存和编译队列受限没有完成。早期 `local-exact-verdict.json` 的退出码 75 是资源门槛阻止启动的记录，不能当作数学反例或官方拒绝。

## 固定版本与许可

- Lean：`leanprover/lean4:v4.33.1`。
- Formal Conjectures：`9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
- Mathlib：`0df444a360eaa60ab8c11dca51a86af692955474`。
- 本机 Python：`D:/Anaconda3/envs/selfcontrol/python.exe`。
- Apache-2.0；见 [LICENSE](LICENSE) 和 [上游 NOTICE](NOTICE.upstream)。

外部复现应使用官方 `open-math-agents` 检查脚本和上述固定版本，检查本目录 proofs 下的原始 Lean 文件；不能直接调用上游带 sorry 的目标定理。
