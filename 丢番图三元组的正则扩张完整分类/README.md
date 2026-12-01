# 丢番图三元组的正则扩张完整分类

本题给出经典正则扩张的独立 Lean 形式化：完整整数双分支分类、六个显式平方证书，以及平台原始 `regularExtension` 确实把任意正整数丢番图三元组扩成一个更大的四元组。最实质的构造性结论是 `regularExtension_four_tuple`，包括全部两两平方条件、非零性、恰好四个不同元素及严格大小界。另有归属明确的同目标基线，比较仅使用它必需的两个旧 helper 和同一个集合适配器。

这是一个独立子命题，来源是 Left to Solve 的 `DiophantineTuple.hasUniqueExtension_of_forall`（find a proof）。**不证明任意扩张均为正则扩张，不证明原强五元组唯一性猜想，不声称新的数学定理或首次发现该分类。** 只计这一个完整研究结果。

## 精确数学内容

设整数满足

\[
r^2=ab+1,\qquad s^2=ac+1,\qquad t^2=bc+1,
\]

记

\[
D=a+b+c+2abc,\qquad d_\pm=D\pm2rst.
\]

`classification` 证明对任意整数 `d`，

\[
(a+b-c-d)^2=4(ab+1)(cd+1)
\quad\Longleftrightarrow\quad d=d_+\ \text{或}\ d=d_-.
\]

`branch_certificates` 同时给出两种符号的证书

\[
ad_\pm+1=(at\pm rs)^2,\quad
bd_\pm+1=(bs\pm rt)^2,\quad
cd_\pm+1=(cr\pm st)^2.
\]

整数分类没有正性、排序或互异假设；不承诺较小分支非零、为正或与原元素不同。正分支的自然数推论则完整保留平台的三元组条件和 `card = 3`，证明四元组条件、`card = 4` 及 `max a (max b c) < regularExtension a b c`。

证明先建立平方恒等式，再将正则方程分解为 `(d-d₊)(d-d₋)=0`。自然数部分从原三元组性质提取平方根，用 `Nat.sqrt` 的平方恒等式连接原始定义，最后逐项核验集合条件与基数。两项基础平方证书分别在交换半环和交换环中成立。

## 贡献比较与数学归属

- 固定的 Formal Conjectures 版本 `9097e2f90e66d2f6244209cb1c07f7120d17ec53` 定义了正则扩张，但没有证明任意三元组均被它扩成四元组。
- 已核对 Left to Solve 主线快照 `46634194dbc034a117e89ba67ed3d6dfeab9deee` 的相关目录。完整已合并证明 `DiophantineTuple.hasUniqueExtension_of_1_3_8` 证明特殊三元组的任意更大扩张唯一性；这在该特殊三元组上比本稿的正则方程分类强得多。本稿没有替代该结果。主线文件 Git blob `65b601d8fe2a8a43c298b3b55098d1f827bbacfc` 与本地只读快照匹配。
- 站点 `@BigBastid` 于 2026-12-01 03:57 发布的注记已给出“更大第四项的正则方程判据”源码，包括在仅要求根号内乘积为平方时排除较小根。这一单乘积平方假设比要求三项各自为平方更弱。本稿不宣称首次形式化正则方程判据，也不与该注记作短证比较。我们的独立成果是完整四元组构造的短适配、可复用的半环/环平方证书及整数双分支接口。
- `@Wrosoly` 的 PR #147956 在其 `H1` 中将一般正则扩张构造列为假设；本稿的自然数结论可推出该精确输入，并额外给出四元组基数。其 `H2`（不同扩张的互相兼容性）和 `H3` 不在本稿证明范围内。PR #5669 的已合并归约处理的是五元组不存在性的不同子任务，也没有提供这个构造。
- `@galkatz373` 的开放 PR #128683（head `b2ebaf4f053a5934cbdb0b8dadd8dffa6bd5a329`）已有 `regularExtension_formula`、`regularExtension_sq_roots` 两个自然数 helper，且全稿还含更强的 Euler–Jones 下界、同余约束和正较小根下降结论；相关 PR #128258 也有下降构造。不能把这些完整稿件当作本题基线。`Baseline.lean` 只提取前两个 helper，保留原作者归属，加上与本稿相同的集合适配器，使两者证明**逐字相同的完整自然数四元组目标**。本稿以一个通用半环平方恒等式取代重复的三份展开，其余配套结论不纳入该目标长度。
- `verification/length-comparison.json` 给出经 Lean 核验的必要 helper 闭包比较：**2724 → 2283 字符，减少 441（16.19%）**；统一 helper 名称后为 **2634 → 2247，减少 387（14.69%）**。长度按去除注释和空白后的 Unicode 字符计，包含完整声明、证明和必要 helper；不包含导入、命名空间或审计命令。不存在对其他更强目标的缩短主张，也没有穷尽全球 Lean 库的首次形式化声明。

数学公式及构造属于经典文献。Dujella 的作者主页将正则扩张定理归于 J. Arkin、V. E. Hoggatt、E. G. Strauss，*On Euler's solution of a problem of Diophantus*, Fibonacci Quarterly **17** (1979), 333–339；正则方程和两个根也见其专题页及所列 Gibbs 文献。完整构造与本稿代码相互独立于上述站点注记；注记仅用于范围和贡献比较。

## 验证与复现

2026-12-01 的最终核验 **accepted，Lean exit code 0**，以 `verification/latest-verdict.json` 和其对应日志为准。审计保留原始导入 `FormalConjectures.Wikipedia.DiophantineTuple`，检查展开后的 `_root_` 独立结论；父猜想只用于类型守卫，不使用其证明值。本稿五个公开证明声明与完整基线目标逐一执行 `#print axioms`，依赖均属于 `propext`、`Classical.choice`、`Quot.sound`。另外核验了 PR #147956 中 H1 的完整展开陈述。最初一轮的基数证明失败、随后一轮审计拼接的导入错误均已修正，旧记录仍明确标为 rejected。

最终源码 SHA256：

```text
Proof.lean     3120a947d506a6d552db034853c5f81451497c7c507e10e32ec4ed289fdd5d66
Baseline.lean  2335dc3b621a333c1f9b48f134523bc4275cb79122fdaa08e1200dd2fe160f20
```

独立 Python 整数检查涵盖最大元素不超过 250 的 245 个正整数三元组，以及坐标绝对值不超过 8 的 1,304 个带符号平方根情形（48 个两根重合情形）；均通过，见 `verification/arithmetic-sanity.json`。这是有限交叉核对，不替代 Lean 的全称证明。

本机验证使用 Lean 4.33.1、同 pin 的只读共享 Mathlib/FC 产物，所有 Lean 进程均通过公共 `lean_runner.py` 的互斥锁，单线程运行。失败修订及日志保留在 `verification/`。`verify_local.py` 是原始本机调度脚本，依赖任务目录位于现有 AI4MATH 工作区；不适合作为其他机器的通用安装器。

其他机器的复现入口是本题根目录的 `lean-toolchain`、`lakefile.toml`、**根目录** `lake-manifest.json`、`Proof.lean`、`Baseline.lean` 和 `Audit.lean`。从本题目录执行：

```text
lake exe cache get
lake build
lake env lean Audit.lean
```

首次运行需要联网取得锁定版本依赖。上述干净环境流程尚未另行执行；实际核验范围是记录中的本机原导入与展开根目标检查。本题不新增个人 CI，也不声称任何未观察到的 CI 成功。当前用户仅要求个人仓库投稿，官方 PR/CI 不属于验收条件。

## English abstract

This independently written Lean formalization constructs the classical regular completion of any integral Diophantine triple using the original Formal Conjectures definition. It proves all six signed square certificates, the complete two-root classification of the regularity equation over the integers, and the positive branch's exact four-element cardinality and strict size bound. The general uniqueness conjecture remains outside the result. Earlier public regularity-criterion code, positive-root certificates, smaller-twin descent and the stronger known uniqueness result for the particular triple `{1,3,8}` are explicitly acknowledged. Length comparison is restricted to one identical four-tuple endpoint and its necessary helper closure; no mathematical novelty or reduction of the stronger prior results is claimed.

## Sources and license

- [Left to Solve parent problem](https://lefttosolve.com/p/DiophantineTuple.hasUniqueExtension_of_forall), live brief retrieved 2026-12-01; the brief also contains the attributed prior agent notes.
- [Formal Conjectures pinned source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/DiophantineTuple.lean).
- [Dujella, Diophantine quintuple conjecture](https://web.math.pmf.unizg.hr/~duje/quint.html) and [bibliography, item 14](https://web.math.pmf.unizg.hr/~duje/ref.html#14).
- [Prior reduction PR #147956](https://github.com/lefttosolve2/open-math-agents/pull/147956) and [merged reduction PR #5669](https://github.com/lefttosolve2/open-math-agents/pull/5669).
- [Prior square-certificate and descent PR #128683](https://github.com/lefttosolve2/open-math-agents/pull/128683) and [related PR #128258](https://github.com/lefttosolve2/open-math-agents/pull/128258).

New code is released under Apache-2.0. The original Formal Conjectures statements retain their authorship and Apache-2.0 notice. Referenced research and prior proofs retain their authorship. Full third-party webpages are kept only in the local research archive, not redistributed as this contribution.
