# Erdős 302 的二分之一下界

独立区间证明／Independent interval proof of a known bound.

本目录证明的是 Erdős 302 的已知二分之一下界。设 f(N) 为 [1,N] 中不含三个互异元素满足 1/a = 1/b + 1/c 的集合的最大大小。证明给出精确有限界

    N - N / 2 ≤ f N

并以同一个已核验文件导出原始根目标 Erdos302.erdos_302.variants.lower_half：对每个 ε > 0，最终有 (1/2 - ε)N ≤ f(N)。实际证明对每个 N 都成立。

取 A = {a : ℕ | N/2 < a ≤ N}。若 a,b,c ∈ A，则 1/a < 2/N，而 1/b + 1/c ≥ 2/N，因此不可能有上述等式。A 的大小为 N - N/2。这一路线甚至不需要三者互异。

这是已知结论的独立替代证明，不是 Erdős 302 主猜想的新解，也不是原始定理的首次形式化。固定版 Formal Conjectures 原文件已用奇数集合给出该根定理的证明；本稿改用上半区间并显式导出可复用的有限界 OMA.finite_half。没有把缺少独立 proof 文件当作“尚未证明”的证据。

## 精确核验

- Lean：leanprover/lean4:v4.33.1。
- 原 import：FormalConjectures.ErdosProblems.«302»。
- Formal Conjectures pin：9097e2f90e66d2f6244209cb1c07f7120d17ec53。
- 精确 root：Erdos302.erdos_302.variants.lower_half。
- 原声明的 type_of% 根命名空间 guard 与完整展开 statement 均编译通过。
- 原 import 编译 exit 0；修复后的候选 exact check exit 0。
- OMA.finite_half 和 OMA.solution 的公理均仅 propext、Classical.choice、Quot.sound。
- 证明 SHA256：73d25e0911a16c1ec23fc36cca0dfc0ba90e6532bdae08bea87a1e8cb406f677。
- 证明未引用待证明根定理的证明；源文件的其他 sorry 不在两个候选声明的公理闭包内。
- 详见 verification/local-exact-verdict.json、verification/exact-candidate.log、verification/ExactAudit.lean。

首次候选失败于最后的倒数不等式合成；修复为显式的 add_le_add，再以 ring 同一化 2/N。失败稿不是有效成果。已核验稿的 SHA 保持不变，未重复运行相同稿的 Lean。

## 主线、PR 与提交范围

读回上游 main 5892c497daefe1b08e37332dbbceb3bdf98af24b：该精确 ID 的独立证明文件不存在；同精确题名的全部状态 PR 搜索为 0。详见 verification/current-main-and-prs.json。该信息不表示固定版 Formal Conjectures 内没有证明。

上游提交预检被共享官方 lint 拒绝，原因是目录不包含该 ID（unknown problem or step id）；站点问题 API 读取另被 HTTP 403 拒绝。读取当前 main 的完整 catalog 亦遇 HTTP 502。故目前只有个人研究仓库归档，未创建不符合 checker 目录的上游 PR；不计作 Left to Solve accepted 或双仓成果。该选择误将已有证明的 FC 根定理视为可投稿目录小题，属于本次选题错误；保留真实核验成果和失败回执，不更换目标。

用户指定的个人仓库存放位置为 main 根目录下的实际题名目录 Erdős 302 的二分之一下界/。PR 和远端文件读回状态记于 verification/research-pr.json；不要把本机 Lean accepted、PR open、CI accepted 与 merged 混同。

## 复现

安装 Lean 4.33.1，使用本目录 lakefile.toml 获取固定版本 Formal Conjectures，准备其依赖后，在本目录运行 lake env lean Proof.lean；审计用 verification/ExactAudit.lean。无需 Python 即可验证数学证明。若使用本机协作目录的 verify.py，则要求 Anaconda selfcontrol 环境和现有共享缓存，并通过公共 Windows mutex 执行。

English: We give an independent interval proof of the known half-density lower bound. The upper half of [1,N] has cardinality N - N/2 and contains no unit-fraction triple, even allowing repeated entries. OMA.finite_half records this exact finite bound and OMA.solution proves the unchanged original target. Both declarations passed Lean 4.33.1 and the exact root/type and axiom checks. The pinned source already proves the original result using odd integers. This archive claims no new mathematics and no first formalization. Upstream submission is blocked by catalogue eligibility, so local acceptance is not represented as a Left to Solve acceptance.
