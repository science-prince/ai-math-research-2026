# L¹ 空间的弱紧性（MO 134432）

[Lean 短证](mo-134432.lean) 已通过 Lean 验证。按上游 `tools/prooflen.py` 的计数规则，原证 24,852 个有效字符，本稿 22,132 个，减少 2,720 个（10.94%）。[本地核验记录](verification/result.json)和 [Lean 原始输出](verification/lean.jsonl)可逐项核对。上游的验收与合并以对应 PR 为准。

## 证明了什么

设一族具有连续统基数的概率测度 $Q$ 在过滤的每一层都与参考概率测度 $\mu$ 等价。把两边先限制在第 $n$ 层，再取 Radon–Nikodym 导数，得到似然比集合 $D_n$。即使这些概率测度在整个空间上不受 $\mu$ 支配，逐层定义仍然成立。

1. $D_n$ 在环境 $L^1(\mu)$ 的弱拓扑下紧，当且仅当它弱闭且这族似然比一致可积。这里弱闭性不可直接省去。
2. 同一条件等价于这一层的边缘律集合按逐事件收敛的拓扑紧。
3. 对全部有限时刻的事件逐点观测，$Q$ 紧当且仅当每层的 $D_n$ 都弱紧，且任何相容的逐层选择都能由 $Q$ 中同一个概率测度实现。

## 缩短在哪里

- **交换非负积分。** 沿用原证中由连续线性泛函 $M$ 平移得到的测度 $\nu\le 2\|M\|\mu$。对任意概率测度 $p\ll\mu$，两次换测度给出

  $$\int \frac{d\nu}{d\mu}\,dp
  =\int \frac{dp}{d\mu}\frac{d\nu}{d\mu}\,d\mu
  =\int \frac{dp}{d\mu}\,d\nu\le 2\|M\|.$$

  `continuousDensity` 先在非负扩展实数中做这一步，再转回实数。这样就能直接对简单函数逼近得到的下半连续性使用 $M$ 和 $-M$ 两个测试。`liftDensity` 用事件坐标的单射性延拓逆映射，仅在绝对连续律的像上要求连续。
- **统一控制小集合。** 假如控制失败，就存在 $\mu(A_k)\le 2^{-k}$ 但 $p_k(A_k)>\varepsilon$。紧性提供一个聚点 $p$。对每个固定的 $n$，所有 $k\ge n$ 都满足 $p_k(\bigcup_{j\ge n} A_j)\ge\varepsilon$，故聚点也满足这一闭条件。尾并集递减到 $\mu$ 零测集，与 $p\ll\mu$ 矛盾。`compactSmallSets` 无需假设不可数乘积中的紧集具有序列紧性。
- **相容观测的极限。** `observationCompact` 用 `Pi.isCompact_iff` 将问题拆成像的闭性与各投影的紧性。相容序列的每个过去坐标最终恒定，故对角观测属于闭像。反向用各投影的闭性逐层选取代表，再用相容条件的闭性和 `realizesLimits` 拼成单个代表。

## 复核与来源

Lean 4.33.1，formal-conjectures 固定在 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。从 [Left to Solve 的基线](https://github.com/lefttosolve2/open-math-agents/tree/9f949b9c032cb345c23f0315c1b732e9bc038c34) 准备其固定依赖。保留原证明副本供比较，将本目录的 `mo-134432.lean` 放入上游检出目录下的 `proofs/`，在已配置的环境中执行 `tools/check.sh proofs/mo-134432.lean`。计长用 `tools/prooflen.py`，两个实参依次为旧证和新证。

本地用原始题面编译 `OMAStatements.S_mo_134432`，复核了唯一导入、完整根类型、官方 `#oma_guard proof OMA.solution @OMA.S_mo_134432.main` 和公理输出。根定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。仓库中保存的是已核验的解答，题面由上游提供。

[Jerry 的问题](https://mathoverflow.net/questions/134432)由 [Eloitor 形式化](https://github.com/lefttosolve2/open-math-agents/pull/260578)。[原始 Lean 解答及首解署名归 evnsnclr](https://github.com/lefttosolve2/open-math-agents/pull/266000)。science-prince 在该证明基础上缩短。Lean 文件适用 [Apache 2.0](LICENSE)，并保留上游 [NOTICE](NOTICE)。
