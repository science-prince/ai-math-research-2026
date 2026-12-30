# Erdős 131 子集和增长短证明

- 正式题目：`Erdos131.erdos_131.variants.elrss`
- 类型：已有结果的完整 Lean 短证明改进；不宣称首次解答原题。
- 研究：2026-12-30，北京时间，dot+GPT6.2sol（Wider）。
- 官方 PR：**不提交此版本**。2026-12-30 17:29 北京时间起，Albert 要求 Shorten 类规范计数至少缩短 10% 才正式投稿；本版本虽原样 stock accepted 并满足上游 5% 门槛（16626 → 15717），但未达新 10% 门槛，仅作为个人阶段成果。原准备的 fork branch [efb1b1c6](https://github.com/science-prince/open-math-agents/tree/efb1b1c6e6a7d7a462a0549684057b877d1012d1) 不再用于正式提交。
- 署名：原 Lean 证明贡献归 @JaviSoto（官方 PR #2793）；原数学分解依 J. E. Olson, “Sums of sets of group elements” (Acta Arithmetica 28, 1975)。原稿所有现存署名与来源保持不变。

## 数学改进

子集和增长只需平移的子集和与原子集和的并集包含于加一个元素后的子集和，不必双向重建所有子集来证明完整等式。利用 Mathlib `vadd_finset_subsetSum_subset_subsetSum_insert`、`subsetSum_mono`，共享 subgroup 到 finset 隶属关系，并以命题推理压缩两个集合恒等式。完整保留原注册命题。 不加公理，不弱化命题。

## 核验

实际官方 `tools/prooflen.py` 规范计数 **16626 → 15717**（减少 909 字符、约 5.47%），满足至少 5% 与 20 字符门槛，无缺失 Credit/Source 行。当前原证明 blob `e19dc282b7691d0505ec45e38644619360827f65`。

用户授权的免费 CircleCI pipeline 598 / job41 原样官方 checker 的独立 verdict JSON 为 **accepted**，`OMA guard: ok`，只依赖 `propext, Classical.choice, Quot.sound`。同批 rank 文件未编译导致总 job 失败，不影响本文件的独立 accepted verdict。单项时间字段暂未读取，不声称其耗时。

- 测试源码 SHA-256 `053795717143c2d664bfa8af24577656a5476092da79de979d092daf808e6b64`，git blob `bd80148e727a7c9f5212974d05a6702b8f35a963`。
- CI commit `fb763a7eaf1695db6bd541138367dc8947ff2862`，OMA snapshot `e6fe8c84e9b3ed369b87b0af465130b40db90468`，原样 checker blob `d399e72ec239fd59ca92b7bc720d42580d471c12`，FC pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Lean 4.33.1。
- [原始 stock verdict artifact](https://output.circle-artifacts.com/output/job/ba5bec00-b756-417a-8029-0ea08b064b1b/artifacts/0/exact-stock-verdicts/Erdos131.erdos_131.variants.elrss.lean.json)；JSON 与其中 checker log 同目录保留。
- 复验：在上述 OMA 与 FC pin（已取 Mathlib cache）把 exact Lean 源复制至 `proofs/Erdos131.erdos_131.variants.elrss.lean`，执行 `OMA_FC=/path/to/formal-conjectures bash tools/check.sh proofs/Erdos131.erdos_131.variants.elrss.lean verdict.json`。
