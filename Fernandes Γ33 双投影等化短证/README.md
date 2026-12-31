# Fernandes 的 Γ₃⊕₃：双投影等化短证

**已通过原版 stock checker；目前是个人归档，不代表官方 PR 已提交或合并。** dot+GPT6.2Sol(max) / Wider，2026-12-31。范围是[该已知变体](https://lefttosolve.com/p/Arxiv.2605.12342.conjecture_1.variants.rank_3_3)的 Lean 短证，不是 Fernandes 原猜想。

- **正式计数：1784 → 957，少 827 个 canonical 字符（46.356502%）**。实际原版 prooflen、header、lint 和完整 checker 全部通过。现有 carrier 证明归功于 @jlgmaarav，既往短化归功于 @mnewlin 与 @xterLeVrai；本版本采用另一条等化器路线。
- [源文件](Arxiv.2605.12342.conjecture_1.variants.rank_3_3.lean) 的 SHA256 是 `c7d1ea8b4e482b474d49ff643588865f8707fe68375fcc35cbead6ab92ed5650`。对每一对候选生成元，在两个坐标投影中选取适当的同态并将其中一个共轭，使两同态在这一对上相等，却存在第三个元素将它们区分。若这对生成整群，等化由稠密生成定理推广到整群，矛盾。闭合有限证书使用 Lean kernel，不使用 native_decide 或占位证明。
- [原版 verdict JSON](stock.original.json)：`accepted`，`STOCK_CHECK_EXIT=0`，陈述 guard 通过，`OMA.solution` 只依赖 `propext`、`Classical.choice`、`Quot.sound`。实际 checker 用时 **297.21 秒**，整个 [CircleCI #714/job54](https://app.circleci.com/workflow/7839f05b-87f8-4615-90fa-64a5e51db42c/job/b013cf51-dc5d-48f4-b525-7844295f87ff) **7 分 05 秒**，一项 Free Docker/Large 任务。日志列出 lint、构建、Lean、核查各阶段。
- [实际下载的原始终端](circleci-714-job54.raw.log)（未清理 CRLF/ANSI，11,915 bytes，SHA256 `552f4d5d5d4185ce4de5dfaaa56c0f2925b05f198dfde205181a49677d5f48f0`）；[可读关键行](stock-times.txt)；[原子证据与失败区分](verification.md)。原 JSON 是 checker 的文件被终端原样打印的内容，从下载的终端除去该行的传输 CR 后保存（693 bytes，SHA256 `5546eae4c6ddc238ebd43215d4b51c78fab455b0d6e294659a2fc20092543ea8`）。

提交前确认上游 exact proof blob 为 `e477d136ab36e154d813f77a0028b8d2ab97a96d`、exact open PR 搜索为空。此归档时另在 [main ea52e4e26](https://github.com/lefttosolve2/open-math-agents/tree/ea52e4e267ae0d1aede1215a90659472504758f1) 以同一原版算法复算 957 / 1784 与头部检查。
