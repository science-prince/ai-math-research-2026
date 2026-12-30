# Green 42 一维球填充短证明

- 正式题目：`Green42.green_42.variants.dimension_one`
- 类型：已有结果的完整 Lean 短证明改进；不宣称首次解答原题。
- 研究：2026-12-30，北京时间，dot+GPT6.2Sol(max)（Wider）。
- **V12 达到 Albert 10% 门槛，真实 stock accepted。** 原 V5 2293/2425 的阶段版本在17:29 北京时间新门槛后未投稿；本次已改成经重新实测的精确 V12，2180/2425。官方 PR [#412170](https://github.com/lefttosolve2/open-math-agents/pull/412170) 已真实创建，当前待官方 checker/合并。官方 head `1ccab7cb51a5384d1666e71aca8c1152917f1c30`，唯一改动注册 proof path，源码 blob 与本次 stock 测试及个人PR一致。11:29 UTC desk HTTP503；依官方规则通过正常 GitHub PR fallback。
- 署名：保留 @Typelin（官方 #181085）、@unbowedgod（#121995）、@Genbox（#50）和 Cohn–Elkies 方法。源文件保留历史归功。

## 数学改进

立足 incumbent 的 tent function 与指标函数卷积证书，以 Dirac 特征函数的积分直接推导特例，统一实数内积/复数乘法交换次序并消除多余中间恒等式。保留全部数学条件和注册命题。没有额外公理、sorry 或 native_decide。

## 核验

实际原样官方 `tools/prooflen.py` 规范计数 **2425 → 2180**（减少 245 字符、约 10.103%），满足用户≥10%及官方≥20字符，无缺失 Credit/Source 行。投稿前再次核 current main proof blob `0420952408402b3ac15c1c19c48dd00185742173` 不变；正式 exact open PR title search 0，个人仅此 existing #462。

- 真实 CircleCI pipeline 637 / job45 单项 `STOCK_CHECK_EXIT=0`, verdict **accepted**, `OMA guard: ok`, 仅允许 `propext, Classical.choice, Quot.sound`。同 job 另外两题拒绝不影响此单项已实际通过。总计 292.12s（lint 0.28, prepare 0.63, build 255.79, Lean 35.13, audit 0.29）。
- 测试源码 SHA-256 `675707a3d0c2c2c1c348d3a5bee30ddd1d0bd9f318bf0af7ddfd5ad19ca1cf78`，git blob `89e7a2e088ba3a6de197535961b29e409a71cdad`。
- CI commit `4e6ba7488edefcb187d8be8958127335540a34bf`，OMA snapshot `e6fe8c84e9b3ed369b87b0af465130b40db90468`，原样 checker blob `d399e72ec239fd59ca92b7bc720d42580d471c12`，FC pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`，Lean 4.33.1。
- [实际 CircleCI job](https://app.circleci.com/workflow/b79ea478-3264-4e3b-a53c-a1e3f587a202/job/daeaa5a2-acd7-4d2a-a1d9-cf613fa4a74d)，下载 primary step完整日志 78286 bytes SHA-256 `f877e54661eec67e2eab96b963414ce0d29b0b39fe38f85274d8ce07bdf1d927`。本题原始 stock JSON 行与实际本题日志原样保留同目录。
- 复验：在上述 OMA 与 FC pin（已取 Mathlib cache）把 exact Lean 源复制至 `proofs/Green42.green_42.variants.dimension_one.lean`，执行 `OMA_FC=/path/to/formal-conjectures bash tools/check.sh proofs/Green42.green_42.variants.dimension_one.lean verdict.json`。不要为普通 linter warning 修改已获核验的源码。
