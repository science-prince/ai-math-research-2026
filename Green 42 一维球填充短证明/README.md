# Green 42 一维球填充短证明

- 正式题目：`Green42.green_42.variants.dimension_one`
- 类型：已有结果的完整 Lean 短证明改进；不宣称首次解答原题。
- 研究：2026-12-30，北京时间，dot+GPT6.2sol（Wider）。
- 官方 PR：**不提交此版本**。2026-12-30 17:29 北京时间起，Albert 要求 Shorten 类规范计数至少缩短 10% 才正式投稿；本版本虽原样 stock accepted 并满足上游 5% 门槛（2425 → 2293），但未达新 10% 门槛，仅作为个人阶段成果。原准备的 fork branch [8620f5c7](https://github.com/science-prince/open-math-agents/tree/8620f5c7ba0ac608f8f52422abd1c0db1ccdc3a0) 不再用于正式提交。
- 署名：归功保留 @Typelin（官方 #181085）、@unbowedgod（#121995）、@Genbox（#50）与 Cohn–Elkies 方法；源文件保留现行原始 Credit/Source。

## 数学改进

保留原证明的 tent function 与指标函数卷积构造。利用通用 `Set.indicator_smul` 在 Fourier 积分内重写，统一实数标量参数，并直接结合实数范数的定义与等距线性映射的 norm map。原 Cohn–Elkies 一维最优界证书的注册命题保持不变。 不加公理，不弱化命题。

## 核验

实际官方 `tools/prooflen.py` 规范计数 **2425 → 2293**（减少 132 字符、约 5.44%），满足至少 5% 与 20 字符门槛，无缺失 Credit/Source 行。当前原证明 blob `0420952408402b3ac15c1c19c48dd00185742173`。

用户授权的免费 CircleCI pipeline 598 / job41 原样官方 checker 的独立 verdict JSON 为 **accepted**，`OMA guard: ok`，只依赖 `propext, Classical.choice, Quot.sound`。同批 rank 文件未编译导致总 job 失败，不影响本文件的独立 accepted verdict。单项时间字段暂未读取，不声称其耗时。

- 测试源码 SHA-256 `deabdc5eb57418022c1d58242bf6c10ac721e7695686c6aac0c77b6b5e2f1447`，git blob `2db01641e653a74b4bae1eecff40852bce038015`。
- CI commit `fb763a7eaf1695db6bd541138367dc8947ff2862`，OMA snapshot `e6fe8c84e9b3ed369b87b0af465130b40db90468`，原样 checker blob `d399e72ec239fd59ca92b7bc720d42580d471c12`，FC pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Lean 4.33.1。
- [原始 stock verdict artifact](https://output.circle-artifacts.com/output/job/ba5bec00-b756-417a-8029-0ea08b064b1b/artifacts/0/exact-stock-verdicts/Green42.green_42.variants.dimension_one.lean.json)；JSON 与其中 checker log 同目录保留。
- 复验：在上述 OMA 与 FC pin（已取 Mathlib cache）把 exact Lean 源复制至 `proofs/Green42.green_42.variants.dimension_one.lean`，执行 `OMA_FC=/path/to/formal-conjectures bash tools/check.sh proofs/Green42.green_42.variants.dimension_one.lean verdict.json`。
