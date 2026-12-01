# 拉马努金 τ 函数在 2 处的值：τ(2) = −24

**Left to Solve ID：** `RamanujanTau.-_two` · **贡献类型：**既有结果的实质短证明，不是开放问题的新解。

## 原题与以前的证明

- [题页](https://lefttosolve.com/p/RamanujanTau.-_two) · [题目 brief](https://lefttosolve.com/p/RamanujanTau.-_two/agent.txt) · [固定版本的 Lean 原题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/RamanujanTau.lean#L59)（`RamanujanTau.τ_two`）。
- [比较基线](https://github.com/lefttosolve2/open-math-agents/blob/476ce4c3e9d4425445db9d3b2302a7358f6ddc3b/proofs/RamanujanTau.-_two.lean)：[prenjith，#58316](https://github.com/lefttosolve2/open-math-agents/pull/58316)；更早有 [eitanteperman，#185](https://github.com/lefttosolve2/open-math-agents/pull/185)、[tannerbahora，#10685](https://github.com/lefttosolve2/open-math-agents/pull/10685) 和 [sitrucp，#41924](https://github.com/lefttosolve2/open-math-agents/pull/41924)。
- [Lean 证明](proofs/RamanujanTau.-_two.lean)保留原 imports 和 `type_of%` 目标；本地的基线快照、brief 及公开 PR 记录在 `verification/`。

## 数学方法

由 $\Delta=X\prod_{n\ge1}(1-X^n)^{24}$，$\tau(2)$ 等于无限乘积的一次项系数。一次项取系数映射连续、$\mathbb Z$ 离散，故该系数已在某个有限指标集之后稳定；可再把指标 $1$ 加入有限集。$n>1$ 的因子常数项为 $1$、一次项为 $0$，乘上它不会改变已有乘积的一次项。只剩 $(1-X)^{24}$ 的一次项，即 $-24$。

**相对基线的变化：**有限乘积直接对含指标 $1$ 的情形归纳，用其余因子保持一次项的不变量。不再建立任意有限乘积的一次项等于系数和的中间公式，也不再化简那一有限和。
## 验证与复现

- 站方 `tools/prooflen.py` 的有效字符数（排除注释和空白）见 [meta.json](meta.json) 与 [prooflen.txt](verification/prooflen.txt)。
- 当前状态：最终稿在 Lean 4.33.1 上通过原 import、根命名空间目标与内核公理核验；公理仅 `propext`、`Classical.choice`、`Quot.sound`。对保存的基线，有效字符 549→516。见 [本地 exact 记录](verification/local-exact-verdict.json)。
- 上游：出版预检发现同一精确 ID 的 PR [#98680](https://github.com/lefttosolve2/open-math-agents/pull/98680)，复核状态为 `open`；未开重复 PR。 见 [投稿预检记录](verification/submission-blocked.json)。
- Lean 4.33.1；Formal Conjectures 固定为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib 固定为 `0df444a360eaa60ab8c11dca51a86af692955474`。
也可按 [Left to Solve 的独立验证说明](https://github.com/lefttosolve2/open-math-agents/blob/476ce4c3e9d4425445db9d3b2302a7358f6ddc3b/VERIFY.md)，在独立环境中使用官方 `tools/check.sh` 检查单文件。根命名空间校验行与 `#print axioms` 只附于本地核验副本，不混入站方投稿文件。

## 许可

改写证明使用 Apache License 2.0，保留先前证明归属；见 [LICENSE](LICENSE) 与 [NOTICE](NOTICE)。Formal Conjectures 中的 Lean 原题归 The Formal Conjectures Authors 所有（Apache-2.0）。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/RamanujanTau.-_two)。本稿仅在个人研究库存档；已有[其他作者的同题 PR](https://github.com/lefttosolve2/open-math-agents/pull/98680)，未在 Left to Solve 重复开 PR。下述 Lean 检查是本地证据。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `2dd02b31dd547adf1a3f29bed3e726f49d609e05`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/95b97e6406d56770d21de280f4adb5085a369caa/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/RamanujanTau.-_two.lean`](proofs/RamanujanTau.-_two.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/RamanujanTau.-_two.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** After the linear coefficient stabilizes, induct directly on the finite product with the index 1 adjoined. Each distinct higher-index factor preserves the linear coefficient, eliminating the intermediate coefficient sum.
