# Dixmier 猜想的 Poisson 蕴含关系

**已通过 Lean 验证**。在任意固定维数 `n` 上，如果每个特征零域都满足 Poisson 猜想，那么每个特征零域都满足同一维数的 Dixmier 猜想。结论是这个条件命题。两个猜想本身的真伪不在本证明的范围内。

[完整证明](proofs/Arxiv.math.0608009.dixmier_conjecture.variants.poisson_implication.lean) · [原始命题第 148 行](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean#L148) · [Adjamagbo 与 van den Essen 的定理 7](https://arxiv.org/abs/math/0608009) · [Left to Solve 题面](https://lefttosolve.com/p/Arxiv.math.0608009.dixmier_conjecture.variants.poisson_implication)

## 本次贡献

这是对已有 Lean 形式化的短证。WZMStudio（science-prince）改写了 [bosebaer123 的 #283605](https://github.com/lefttosolve2/open-math-agents/pull/283605)，沿用其正规序、素特征中心、超积与特化的证明思路。另将 [Volkopat 的 #6611](https://github.com/lefttosolve2/open-math-agents/pull/6611) 纳入长度对照。原作者与许可见证明头、[LICENSE](LICENSE) 和 [NOTICE](NOTICE)。

| 版本 | 有效字符 | 本稿减少 |
| --- | ---: | ---: |
| #283605，改写来源 | 62,245 | 5,426（8.72%） |
| #6611，对照 | 182,739 | 125,920（68.91%） |
| 本稿 | 56,819 | — |

[官方计数脚本](https://github.com/lefttosolve2/open-math-agents/blob/c4b6c59acbe893309adc1a43bc228c13e81a07c0/tools/prooflen.py) 扣除注释和空白。[来源与计量记录](verification/sources.json) 列出两份对照稿的提交、Git blob 与 SHA-256。检查时上游 main 还没有收录该题证明，表中比较的是公开 PR 稿，未取得平台最短证明记录。

## 为什么能缩短

- **统一单射判据。** 若核中有非零元，选取正规序多项式次数最小的非零元。与生成元取交换子会给出次数更低的偏导数，所以偏导数全部为零。`kernel_test` 把这一步只证明一次，特征零与素特征各自处理余下的情形。
- **把逆映射的两个等式一起传回。** 在特征零超积中，Poisson 假设给出双射。取生成元的逆像组成多项式组 `G`。利用单射性得到反向代入恒等式，再把两个方向同时特化。`uniform_poisson` 因而直接给出次数有界的双边逆，省去了原稿另证诺特环满自同态为单射的一段。
- **复用正规序规则。** `OrderingRules` 集中记录标量、位置与动量的三个恒等式。`power_degree` 在非零情形同时归纳幂的非零性和次数公式。最后，`lift_inverse` 将次数界带回 Weyl 代数，`descent` 用分离线性泛函排除缺少生成元原像的情形。

## 验证边界

Lean 4.33.1 在固定的 Formal Conjectures 版本上编译通过，零警告。原版 [OMA guard](verification/oma_guard.lean) 核验根定理 `OMA.solution` 的类型为 `type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.poisson_implication`。[本机原始日志](verification/lean.jsonl) 仅列出 `propext`、`Classical.choice`、`Quot.sound`。导入的题面声明只用于提供类型。

2026 年 12 月 13 日，上游 [#6617](https://github.com/lefttosolve2/open-math-agents/issues/6617) 仍未修复。`math.0608009` 是单个目录名。同一证明正文分别使用以下首行，结果见[对照试验](verification/catalog.json)和[官方客户端本地回执](verification/submit-verdict.json)。

| 导入路径 | 官方 lint | Lean |
| --- | --- | --- |
| `FormalConjectures.Arxiv.math.0608009.DixmierConjecture`（目录原文） | 通过 | 首行第 36 列解析失败（从 0 计） |
| `FormalConjectures.Arxiv.«math.0608009».DixmierConjecture`（本文） | 拒绝 | 编译、类型与公理检查通过 |

官方客户端在本地预检阶段停止。本稿没有上游 PR、官方验收或合并记录。此仓库的工作流独立复核带引号版本的 Lean 结果。

## 复现

在 Linux 上使用 Git、Bash、Node.js、elan 和带 Mathlib 缓存的 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) 干净检出。将其固定到 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，在本题目录运行以下命令。

```bash
bash verify.sh /path/to/formal-conjectures
```

脚本检查原题、证明与 guard 的哈希，构建 `FormalConjecturesUtil`，再按 Jacobian、Poisson、Dixmier 的顺序编译原题模块。它将核验命令插入临时文件，校验该文件与本机通过的版本逐字节一致，并检查 Lean JSON 中的根目标和公理。只复核归档日志时可运行 `bash verify.sh --check-log verification/lean.jsonl OMASubmission_0c60b2f7ff68.lean`。
