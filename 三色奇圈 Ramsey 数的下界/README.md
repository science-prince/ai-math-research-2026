# 三色奇圈 Ramsey 数的下界

**精确 ID：** `Erdos556.erdos_556.variants.odd_lower_bound`。对每个奇数 $n\ge3$，$R_3(C_n)\ge4n-3$。这是 [Erdős #556](https://www.erdosproblems.com/556) 的已知下界，不证明匹配上界，也不解决主猜想。

## 原题与已有证明

见 [Left to Solve](https://lefttosolve.com/p/Erdos556.erdos_556.variants.odd_lower_bound) 与 [固定 Lean 声明](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/556.lean#L90)。[首证 PR #16](https://github.com/lefttosolve2/open-math-agents/pull/16) 署名 @Genbox；[比较基线](https://github.com/lefttosolve2/open-math-agents/blob/f6f8a1f4201eb79ba15b5941a2a69227801159c1/proofs/Erdos556.erdos_556.variants.odd_lower_bound.lean) 含 @MMexicann 的改进。

## 推导与区别

下界沿用四块构造：把顶点嵌入 $\{0,1\}^2\times\{0,\dots,n-2\}$。第一位不同时染色 0；第一位相同、第二位不同时染色 1；两位都相同则染色 2。前两色各自二部，不含奇圈；色 2 的每条边保持前两位，每个连通块至多 $n-1$ 个顶点。因此每个 $N\le4(n-1)$ 都有避免单色 $C_n$ 的染色。

Lean 的 `multicolourRamsey` 是 `sInf`，还须证明候选集合非空。原证对色 0、色 1 依次使用二色 Ramsey，并分别展开真分支的邻接转换、假分支的排除。本次用统一的 `pair_test` 引理把二元素集的布尔常值直接转换为 `(c i).Adj x y ↔ b = true`。得到 `true` 就抽出单色团；两次得到 `false` 就排除 0、1，利用完全图每条边有颜色推出只剩 2。最后用 `le_csInf` 把每一个候选阶数的下界直接传给下确界，不再取 `sInf` 本身的成员证明。仍使用相同的 Ramsey 上界与四块反例，没有改动目标。

## 验证

按已复核的固定定义窄检查投稿：证明主体及等价命题通过 Lean 4.33.1，公理仅 `propext`、`Classical.choice`、`Quot.sound`。投稿时原 import 本地检查仍排队，原目标以官方 `check-proof` 为准。Lean 计数 4507 → 4090（−9.25%）。[上游 PR #94550](https://github.com/lefttosolve2/open-math-agents/pull/94550) 由 WZMStudio（`@science-prince`）以 `Lease: none` 提交。

计数见 `meta.json` 与 `verification/proof-length.txt`；`tools/prooflen.py` 忽略注释和空白。题目 brief、首轮在途 PR 查询及旧证明保存于 `verification/`。本地原 import、根命名空间目标与公理核验使用 Lean 4.33.1、Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`；结果以 `verification/official-verdict.json`（若存在）为准，不能代替站方回执。

## 许可

Lean 文件沿用 [Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)，保留原署名；详见随附 `LICENSE`、[上游 NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE) 和 `verification/baseline-history.json`。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Erdos556.erdos_556.variants.odd_lower_bound) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/94550)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `2545a0471c417f332caa587979f46860dd69a8d6`。
- Left to Solve [官方 `check-proof`](https://github.com/lefttosolve2/open-math-agents/actions/runs/46269025556) 已检验原 import 与根命名空间目标，回执为 `accepted`；依赖公理：propext、Classical.choice、Quot.sound。这是站方验证，不冒充本机复现；验收不等于合并。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/f6f8a1f4201eb79ba15b5941a2a69227801159c1/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Erdos556.erdos_556.variants.odd_lower_bound.lean`](proofs/Erdos556.erdos_556.variants.odd_lower_bound.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Erdos556.erdos_556.variants.odd_lower_bound.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Reuse one pair-test equivalence in the two Ramsey restrictions. Each Boolean outcome directly asserts either adjacency in the tested colour or its absence; the two negative outcomes leave only colour 2. Apply the resulting nonemptiness witness to the infimum lower-bound lemma and exclude all admissible orders below the bound at once. The lower-bound colouring and exact theorem are unchanged.
