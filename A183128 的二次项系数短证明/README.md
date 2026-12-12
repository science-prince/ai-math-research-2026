# A183128 的二次项系数短证明

给出 OEIS A183128 既有二次项系数结论的 Lean 短证明。精确目标为 OeisA183128.a_2。

提交稿直接将相关系数的有限和限制到支集 1、2，展开乘积的系数，再由 Lean 内核完成有限计算。按官方 PR 记录的对照稿计数，299 → 279 个有效字符。

## 验证与提交

已通过 Lean 验证。官方检查保留 FormalConjectures.OEIS.«183128» 原导入，核对精确根目标，并验证传递公理为 propext、Classical.choice 和 Quot.sound。[官方核验](https://github.com/lefttosolve2/open-math-agents/actions/runs/48985442302) · [验收回执](verification/verdict.json)

个人仓归档的 Lean 文件与官方 PR 的 Git blob 一致。核对时官方检查已验收，PR 仍在等待合并。[提交源码](proofs/OeisA183128.a_2.lean) · [来源与哈希](verification/provenance.json) · [官方 PR #271173](https://github.com/lefttosolve2/open-math-agents/pull/271173)
