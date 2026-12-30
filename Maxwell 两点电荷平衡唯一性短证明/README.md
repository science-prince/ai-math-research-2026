# Maxwell 两点电荷平衡唯一性：短证明

- 正式题目：`Arxiv.2607.27197.maxwell_conjecture.variants.two_charges`
- 类型：已有结果的完整 Lean 短证明改进；不宣称首次解决。
- 研究：2026-12-30，北京时间，dot+GPT6.2sol（Wider）。
- 官方 PR：[ #410665 ](https://github.com/lefttosolve2/open-math-agents/pull/410665) 已提交，官方结果及记功仍待审。
- 原证明贡献归 @harshshah1618（官方 PR #289），先前短证明归 @lee-pedri（官方 PR #294504）。原稿所有现存署名与来源均保持不变。

## 改进

仍使用原证明的库仑梯度平衡和距离比方法，但以 `smul_right_inj` 直接消去非零比例因子，再用 `congrArg₂ (· - ·)` 对两处归一化的平衡式取差，由两个电荷位置不同排除比例因子为 1。保留完全相同的注册语句与引入文件，不加公理、不弱化命题。

## 核验

实际官方 `tools/prooflen.py` 规范计数 **2555 → 2418**（减少 137 字符、约 5.36%），满足至少 5% 与 20 字符门槛，未缺失 Credit/Source 行。当前官方主干原证明 blob `dadac66e9d22d3e0a39bdcaa67523a3c47db1301`。

原样上游 checker 在免费 CircleCI pipeline 598 / job41 的实际独立 verdict JSON 为 **accepted**，`OMA guard: ok`，只依赖 `propext, Classical.choice, Quot.sound`。同批 rank 文件未编译导致总 job 失败，不改变此文件的 accepted verdict。未读取到单项时间字段，故不声称单项耗时。

- 测试源码 SHA-256 `52b5daecf9c25ac268ff655090dcf66d6474e5f04ce1c8ca4b472efd4dc1dd8a`，git blob `6ed4bb6b883347e798489dabd1ddb6accab9c4c6`。
- CI commit `fb763a7eaf1695db6bd541138367dc8947ff2862`，OMA snapshot `e6fe8c84e9b3ed369b87b0af465130b40db90468`，原样 checker blob `d399e72ec239fd59ca92b7bc720d42580d471c12`，FC pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Lean 4.33.1。
- [原始 stock verdict artifact](https://output.circle-artifacts.com/output/job/ba5bec00-b756-417a-8029-0ea08b064b1b/artifacts/0/exact-stock-verdicts/Arxiv.2607.27197.maxwell_conjecture.variants.two_charges.lean.json)；JSON 与其中 checker log 同目录保留。
- 复验：在上述 OMA 与 FC pin（已取 Mathlib cache）把 exact Lean 文件复制至 `proofs/Arxiv.2607.27197.maxwell_conjecture.variants.two_charges.lean`，执行 `OMA_FC=/path/to/formal-conjectures bash tools/check.sh proofs/Arxiv.2607.27197.maxwell_conjecture.variants.two_charges.lean verdict.json`。
