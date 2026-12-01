# 四素因子 Giuga 数的完整分类

本题给出经典局部整除判据的独立 Lean 形式化：对任意四个严格递增素数 `p < q < r < s`，

```text
p ∣ qrs−1, q ∣ prs−1, r ∣ pqs−1, s ∣ pqr−1
    ⇔ (p,q,r,s) = (2,3,7,41) 或 (2,3,11,13).
```

两个乘积分别是 1722 和 858。反向的全部整除条件也已核验，变量没有外加搜索上界。精确入口为 `AgohGiuga.FourPrimeFactors.classification`，另有倒数和、最小两因子、乘积分类以及不满足 Korselt 全部整除条件的推论。唯一目标只计一项。

## 研究作用和边界

源池为 Left to Solve 的 **find a proof**；源父题是 `AgohGiuga.agoh_giuga`，其 2026-12-01 实时说明见 `source/parent-agent.txt`。初查的同模块 1000 位下界已经解决，该事实保存在 `source/agent.txt`，没有把该已解目标作为本次成果。

这里形式化的是上面完整陈述的“四个素因子的局部整除条件分类”，不是平台注册主目标。`LocalConditions` 与原始模块采用幂和定义的 `IsWeakGiuga` 之间的通用桥接不在本证明中重新形式化；该桥接是已有结果，见 `source/COMPARISON.md`。不能把本稿说成原始 `IsWeakGiuga` 定义下另一个未经核验的精确目标。对强 Giuga 数，原研究还需要 Carmichael 条件；本稿的 `excludes_korselt` 显示两个分类结果都不满足那组局部条件。没有证明主猜想，也没有改进已有更强素因子数/位数下界。

贡献是这个无界、双向分类和可复用分解步骤的独立形式化；不主张新数学、首次证明或短于某个已有同目标证明。没有使用其他代理的证明，没有把 main/PR 的证明复制为自己的贡献。

## 数学证明

记 `N=pqrs`，`T=qrs+prs+pqs+pqr−1`。各局部条件分别给出 `p,q,r,s ∣ T`。四素数互异而两两互素，故 `N ∣ T`，且 `T>0`。于是

\[
k=\frac1p+\frac1q+\frac1r+\frac1s-\frac1N
\]

是正整数。利用 `p≥2,q≥3,r≥4,s≥5` 得 `k<2`，故 `k=1`。

若 `q≥5`，素性与次序给出 `r≥7,s≥11`，因而

\[
1=k<\frac12+\frac15+\frac17+\frac1{11}=\frac{719}{770}<1,
\]

矛盾。所以 `q=3,p=2`。清除倒数等式的分母得 `rs+1=6r+6s`。素性排除 `r≤6`；当 `r≥7` 时它等价于 `(r−6)(s−6)=35`，又推出 `r≤12`。此区间的素数只有 7 和 11，对应 `s=41` 和 `s=13`。最后直接核验两组整除条件。所有有限分支仅在已证明的界内展开，由 Lean 内核核验。

## 验证与文件

- Lean：`leanprover/lean4:v4.33.1`。
- Formal Conjectures：`9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
- Mathlib：`0df444a360eaa60ab8c11dca51a86af692955474`。
- `Proof.lean` 保留原始 `import FormalConjectures.Wikipedia.AgohGiuga`。
- `ExactAudit.lean` 用 `_root_` 展开四个整除条件和完整双向分类，并检查父目标的类型；父目标只作为类型被检查，没有使用其未证明项。
- `verification/ExactCombined.lean` 是本机实际检查输入：Proof 原字节加去掉首行 import 的 ExactAudit；生成方式在 `verify_shared.py` 中。
- 最终结果、各入口公理和源码 SHA256 见 `verification/local-exact-verdict.json`；全部传递公理仅 `propext`、`Classical.choice`、`Quot.sound`。
- `verification/attempt-01` 至 `attempt-03` 保留真实失败源码及日志，`attempt-04` 是完整分类首次通过。失败稿不是交付证明，不能从失败日志推断通过。
- 原始模块快照自身含未证明父问题。这些项未进入六个本题定理的传递公理依赖。

本次使用已有同 pin 缓存，并通过公共 Windows mutex 串行编译。没有执行空缓存全构建，没有新增或声称个人 CI 成功；官方投稿按用户要求不需要也未执行。

## 复现

本题根目录的 `lake-manifest.json` 含完整匹配的 Formal Conjectures、Mathlib 及传递依赖 pin，`lean-toolchain` 和 `lakefile.toml` 与之对应。常规独立机器可安装指定 Lean，使用本目录 Lake 项目构建 `GiugaFourPrime`，随后运行 `lake env lean ExactAudit.lean`。这一空缓存路径是复现入口说明，并非本次实际执行的检查。

本批次 Windows 环境使用以下入口，所有重型任务仍由公共 runner 取得互斥锁；不会写共享依赖：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' './verify_shared.py' `
  --fc 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/_manager/fc' `
  --packages 'D:/LeanShared/lefttosolve-v4.33.1/packages' `
  --util-overlay 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/_manager2/util-overlay' `
  --runner 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/_manager/lean_runner.py'
```

入口验证源码/pin，优先复用匹配的原模块构建，只向本目录写产物；使用 `--reuse-verified` 可复用同哈希的既有回执；未指定时执行精确审计。实际执行历史、完整日志和时间见 `verification/`。本次开发的原始命令入口保存在工作目录中，发布的 `verify_shared.py` 对相同命令作参数化封装，其静态解析、依赖一致性检查及 `--reuse-verified` 路径已实际通过，完整编译封装未另行重复执行。

## English

For arbitrary ordered distinct primes `p<q<r<s`, all four local Giuga divisibilities hold **if and only if** the quadruple is `(2,3,7,41)` or `(2,3,11,13)`. The products are 1722 and 858. The proof first combines coprime divisibilities into a positive integral reciprocal sum, proves that it is one, forces the first two primes to be 2 and 3, and reduces the remaining classification to `(r−6)(s−6)=35`. There is no unproved numerical search cutoff.

This is an independent formalization of a classical subproblem, not a solution of the Agoh–Giuga conjecture. The generic bridge to the upstream power-sum definition `IsWeakGiuga` is existing work and is not re-proved here. Strong-Giuga lower bounds in main and related PRs are stronger exclusion results under additional conditions; they are credited in `source/COMPARISON.md`. No mathematical novelty, shortest-proof, official-acceptance or CI claim is made. The exact original import, expanded root guards, six transitive axiom audits, SHA256 hashes and actual Lean logs are preserved. Publication is restricted to the owner's personal repository.

## 归属与许可

独立证明代码：WZMStudio / GitHub `science-prince`，2026。Apache-2.0。Formal Conjectures 原题与定义属于其原作者，原始版权头保留。Giuga 经典判据及 main/PR 作者见 `source/COMPARISON.md`；参照稿保留署名，不计为本稿原创证明。
