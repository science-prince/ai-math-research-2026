# Erdős 151：K₄-free 图的团横截数

贡献账号：**science-prince / WZMStudio**。研究与核验日期：2026-11-30 至 2026-12-01（Asia/Shanghai）。

**本项目没有证明或推翻完整猜想。** 这是部分定理及其可复现证据的研究工程。
本仓库的研究 PR 不代表 Left to Solve 接受了原题的解答。
当前已核对的上游目标及方法缺口见 [`UPSTREAM_STATUS.md`](UPSTREAM_STATUS.md)。

公开核验已通过：[CI 46587146705](https://github.com/science-prince/ai-math-research-2026/actions/runs/46587146705)，
对应证明提交 `48473743556f0916000ba0f800b77ebd02f5e018`。
**45 个源码模块全部通过内核检查，39 个公开审计入口仅使用三项允许公理。**
下载后的审计附件及独立核对记录保存在
[`verification/ci-46587146705/`](verification/ci-46587146705/verification.json)。
其中包含 30 个命名部分定理及 9 个代表表入口或辅助定理；39 不是独立数学新结果的数量。

目标为 `Erdos151.erdos_151.variants.cliqueFree_four`：对 n 顶点 K₄-free 图 G，证明

\[
\tau(G)\le n-H(n).
\]

τ 命中每个包含极大且至少两点的团；H(n) 是所有同阶无三角形图都保证具有的独立集大小，
使用原始声明中的精确 `sSup` 定义。[原题](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four)。

## 已通过 Lean 的部分结果

[`AllResults.lean`](AllResults.lean) 原样保留了七份源码的正文。23 个命名定理已编译并审计，
传递公理只含 `propext`、`Classical.choice`、`Quot.sound`。
[`verification/bundle-inputs.json`](verification/bundle-inputs.json) 固定每份源码的 SHA-256。
历史本地核验使用合并文件。公开 CI 分别核验原始模块，再通过 `CoreResults.lean` 汇总审计。
验证器使用 `lean -o` 调用。此前 Linux CI 的 Lake 构建及仅生成 olean 的调用
均在 7000 MB 阈值下报告内存异常；没有证据表明生成 C 是根因。
公开研究 CI 将阈值改为 12000 MB 后完整通过，核验步骤记录的峰值 RSS 为 7,581,760 kB。
本地历史回执使用 7000 MB。这不是站方 7 GB 限制下的解题核验。

| 结果 | 关键声明 | 范围 |
|---|---|---|
| 带误差的精确横截界 | `Erdos151Topic14.transversal_of_defective_edge_coloring` | 若 B 命中边二着色的全部单色三角形，则 τ(G)≤n−H(n)+\|B\| |
| 五色可着色情形 | `transversal_of_five_colorable`；`counterexample_not_five_colorable` | 原题的任何反例都不能五色着色 |
| 严格 Hall 的构造性二着色 | `Erdos151Scout.coloring_of_strict_hall` | 有限子句族的任意非空子族都有“并集大小大于子句数”，则可使每个子句含异色元素 |
| 三角形关联桥梁 | `transversal_of_triangle_strict_hall` | 对三角形的边子句满足上述条件，推出原题的精确界 |
| 八顶点十边局部障碍 | `Erdos151SparseEight.sparse_obstruction_certificate`；`edge_minimal_nonadaptable` | 给出不可适配着色，并证明每个真生成子图对任意对称边着色都可适配 |
| Paley 17 图 | `Erdos151Paley17.paley17_certificate`；`chromaticNumber_gt_five` | K₄-free、八正则、Wagner 邻域、不可五色着色，且具有无单色三角形的边着色与原始横截界 |

局部着色障碍并不是原题反例。Paley 图、适配着色和超图背景属于经典结果，
本项目不主张数学新颖性。无缺陷比较引理改编自 dk8827 的公开 R1 reduction，详见 [`NOTICE`](NOTICE)。

## 本轮新增：关联计数自动导出严格 Hall

[`IncidenceProgress.lean`](IncidenceProgress.lean) 新增 7 个本地核验及审计通过的定理，
与原核心合计 **30 个命名部分定理**。它补齐此前报告中仍停留在书面论证的一步：
若每个子句恰含 k 个元素，每个元素出现至多 k 次，且每个非空、按相交关系闭合的子族
都包含一个在全族中出现少于 k 次的元素，则任意非空子族都有严格 Hall 余量，并可作所需二着色。

`strict_hall_of_three_uniform_degree_le_three` 与
`coloring_of_three_uniform_degree_le_three` 给出 k=3 的全部显式假设。
这里逐个闭合子族要求低度元素；仅要求整个超图非正则并不足够。
没有形式化这个假设与 `ConnectedComponent` 表述的等价，也没有证明所有图的三角形族都满足该假设。

新增证明的本地回执为 [`verification/local-incidence-check.json`](verification/local-incidence-check.json)。
本地使用已核验 `AllResults` 缓存；公开源码只替换 imports，映射和两份 SHA-256 记录在
[`verification/additional-theorems.json`](verification/additional-theorems.json)，由 CI 重新验证公开 imports。

## 八顶点代表证书与完整有限计算

[`scout-local/`](scout-local/README.md) 收录完整离线数据、生成器及独立验证器。
410 个无三角形图同构类中，403 个可适配、7 个不可适配；三个边极小障碍都只有十条边。
在本发布目录复制后重新执行独立验证器已经通过，回执为
[`verification/local-finite-check.json`](verification/local-finite-check.json)。

Lean 代表证书的全部 36 个模块及表入口已通过上述公开 CI；Good 模块缺少有限类型导入的问题已修复。
表不计入此前本地通过的 30 个定理。公开审计清单另包含 9 个表入口或辅助定理。
所有代表证书也不构成“同构分类完备性已形式化”的声明，分类覆盖仍由独立计算保证。

## 复现

固定 Lean **4.33.1**；Formal Conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`。
依赖通过 `lake-manifest.json` 锁定，使用原始 Formal Conjectures 模块，不改写其问题声明。

```bash
cd problems/erdos151-clique-free-four
lake exe cache get
bash scripts/verify.sh
python3 scout-obstruction/verify_paley17.py
python3 scout-local/verify_certificates.py
```

`verify.sh` 构建七个核心模块及新增模块，重新输出声明清单中全部定理的公理依赖，再逐一检查。
固定依赖交给 Lake；证明模块由 `scripts/build_kernel.py` 单线程顺序核验，不生成 C 或编辑器元数据。
`check_artifacts.py` 同时检查七份正文、确定性合并结果和本地历史回执。
本地历史核验见 [`verification/local-core-check.json`](verification/local-core-check.json) 与
[`verification/local-core-check.log`](verification/local-core-check.log)。公开 CI 会重新构建并保存新的审计 artifact。

在本项目的共享 Windows 工作区执行 Lean 前，须使用公共 mutex
`Local\AI4MATHSmallProblemsLeanCompiler`；禁止同时启动第二个重型 Lean 检查。
该机器的 Python 使用 Anaconda 的 `selfcontrol` 环境。独立 Linux CI 使用托管运行器的 Python。

## 来源与边界

研究背景：Hell–Zhu (2008), DOI `10.1016/j.ejc.2007.11.015`；
Bikov (2016), [arXiv:1604.03716](https://arxiv.org/abs/1604.03716), §8；
Henning–Yeo (2013), DOI `10.1016/j.ejc.2013.04.005`, Theorem 9。

原始背景报告置于 `reports/`，其中的历史路径相对于 topic14 工作目录；
当前已核验状态以本页和 `verification/` 回执为准。旧报告中的表核验失败属于历史尝试，
完整表的当前通过记录见上述公开 CI。
源码按 Apache-2.0 发布，原始归属见 `LICENSE`、`NOTICE`。

The universal conjecture remains open in this work. This repository publishes kernel-checked
partial theorems with pinned dependencies and explicit audit scope. Local proof success,
the platform verdict, and an upstream merge are separate facts.
