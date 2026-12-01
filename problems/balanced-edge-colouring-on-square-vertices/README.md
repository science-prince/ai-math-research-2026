# 平方顶点数的平衡边染色

**精确 ID：** `Erdos617.erdos_617.variants.r2`。存在无限多个 $r$，使完全图 $K_{r^2}$ 能用 $r$ 色染边，且任取 $r+1$ 个顶点，诱导的边上仍出现全部 $r$ 种颜色。这是 [Erdős #617](https://www.erdosproblems.com/617) 的已知平方顶点数版本，不推广到 $r^2+1$ 个顶点。

## 原题与已有证明

见 [Left to Solve](https://lefttosolve.com/p/Erdos617.erdos_617.variants.r2) 与 [固定 Lean 声明](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/617.lean#L76)。数学构造归于 Erdős 与 Gyárfás，*Split and balanced colorings of complete graphs*（1999），见题面引用。[首证 PR #147](https://github.com/lefttosolve2/open-math-agents/pull/147) 署名 @Deldor14；[比较基线](https://github.com/lefttosolve2/open-math-agents/blob/476ce4c3e9d4425445db9d3b2302a7358f6ddc3b/proofs/Erdos617.erdos_617.variants.r2.lean) 的最近缩短来自 @jacklarmer，历次贡献者见 `verification/baseline-history.json`。

## 推导与区别

取任一素数 $p$，以 $\mathbb F_p^2$ 为顶点集，边色是 $((u_2-v_2)/(u_1-v_1))\in\mathbb F_p$ 对应的 `Fin p`。交换端点会同时反号，故染色定义在无序点对上。Lean 用零的全域除法定义处理竖直边，不依赖竖直边来实现颜色。给定 $p+1$ 个点和一指定颜色 $k$，映射 $u\mapsto u_2-ku_1$ 只取 $p$ 个值；鸽巢原理给出相异两点 $u,v$ 具有相同截距。若第一坐标也相同，截距等式推出第二坐标相同，矛盾。故横坐标差非零，截距等式重排给出斜率 $k$。素数有无限多个。

原证在除法判据内嵌套产品外延和截距改写。本次把碰撞的两个子类型元素直接用于构造存在见证，并单独以坐标外延和截距等式排除零分母。不改染色构造，也不把已有数学结果称为新解。

## 验证

计数见 `meta.json` 与 `verification/proof-length.txt`；`tools/prooflen.py` 忽略注释和空白。题目 brief、首轮在途 PR 查询及旧证明保存于 `verification/`。本地原 import、根命名空间目标与公理核验使用 Lean 4.33.1、Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`；结果以 `verification/local-exact-verdict.json`（若存在）为准，不能代替站方回执。

## 许可

Lean 文件沿用 [Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)，保留原署名；详见随附 `LICENSE`、[上游 NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE) 和 `verification/baseline-history.json`。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Erdos617.erdos_617.variants.r2) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/91919)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `e9ac0878b2032a16c582f424d99a4c6328177ad5`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游的审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/bf1cb43eea88cd732a3da64b256c0e49818df837/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Erdos617.erdos_617.variants.r2.lean`](proofs/Erdos617.erdos_617.variants.r2.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Erdos617.erdos_617.variants.r2.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Keep the finite-field slope colouring, but pass the colliding intercept fibres as subtype witnesses directly. The nonzero horizontal difference follows from product and subtype equality: equal first coordinates plus equal intercept force equal second coordinates, a contradiction. This discharges the denominator condition separately from the intercept calculation.
