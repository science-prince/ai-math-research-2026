# 单位正方形使四点的不同距离数最少

**精确 ID：** `Erdos91.erdos_91.test.unitSquare_optimal`。这是 [Erdős #91](https://www.erdosproblems.com/91) 的四点 warmup；不是关于大规模最优构型的主猜想，也不声称四点的最优构型唯一。

## 原题与已有证明

在实欧氏平面中，用点集内所有不同点对的距离组成有限集合。要证单位正方形在四点集里使不同距离的数目最少。题面见 [Left to Solve](https://lefttosolve.com/p/Erdos91.erdos_91.test.unitSquare_optimal) 与 [固定 Lean 声明](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/91.lean#L120)。[首证 PR #384](https://github.com/lefttosolve2/open-math-agents/pull/384) 署名 @rorcores；[比较基线](https://github.com/lefttosolve2/open-math-agents/blob/59cfbb1ec4a292ddf6f93116623af1b63e2cd5d9/proofs/Erdos91.erdos_91.test.unitSquare_optimal.lean) 的最近缩短来自 @jacklarmer，文件历史另有 @MMexicann、@nikkkitp。

## 推导与区别

单位边长正方形的四个顶点只产生边长 1 与对角线长 $\sqrt{2}$。反之，假定四个不同点 $a,b,c,d$ 的六个距离都等于 $r>0$。用平方距离展开内积：$a-b$、$c-d$、$(a+b)-(c+d)$ 两两正交；前两个向量的平方长度是 $r^2$，第三个是 $2r^2$。因此三者非零且线性无关，与平面维数为 2 矛盾。结合单位正方形的上界及任意四点的下界即可比较 `minimalDistinctDistances` 的下确界。

基线以同一点为基点写出三个差向量的 Gram 行列式恒等式。本次用成对之差和成对之和作三个正交向量，调用 Mathlib 的正交线性无关与维数定理，不再展开三阶行列式；尾部直接比较 infimum。

## 验证

Lean 4.33.1 已通过原 import、精确根目标与公理检查；公理仅 `propext`、`Classical.choice`、`Quot.sound`。相对于投稿时的 `main`，有效字符 2179 → 2053（少 126，缩短 5.78%）。[上游 PR #97138](https://github.com/lefttosolve2/open-math-agents/pull/97138) 由 WZMStudio（`@science-prince`）以 `Lease: none` 提交。

计数见 `meta.json` 与 `verification/proof-length.txt`；`tools/prooflen.py` 忽略注释和空白。题目 brief、首轮在途 PR 查询及旧证明保存于 `verification/`。本地原 import、根命名空间目标与公理核验使用 Lean 4.33.1、Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`；结果以 `verification/local-exact-verdict.json`（若存在）为准，不能代替站方回执。

## 许可

Lean 文件沿用 [Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)，保留原署名；详见随附 `LICENSE`、[上游 NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE) 和 `verification/baseline-history.json`。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Erdos91.erdos_91.test.unitSquare_optimal) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/97138)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `41dda71b103113286255ede874dbdc50f76e3090`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/59cfbb1ec4a292ddf6f93116623af1b63e2cd5d9/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Erdos91.erdos_91.test.unitSquare_optimal.lean`](proofs/Erdos91.erdos_91.test.unitSquare_optimal.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Erdos91.erdos_91.test.unitSquare_optimal.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Replace the Gram determinant calculation by three orthogonal contrast vectors: the two within-pair differences and the difference of pair sums. Their nonzero orthogonality contradicts the dimension bound. Compare the square directly with the infimum.
