# Carmichael 欧拉函数反例的素数平方强制整除

唯一研究目标是 `CarmichaelTotient.Counterexample.prime_square_forcing`：

> 设 (n>0)，且不存在 (m\ne n) 满足 (\varphi(m)=\varphi(n))。
> 对任意素数 (p)，若 ((p-1)^2\mid n)，则 (p^2\mid n)。

由此在 (p=2,3,7,43) 依次应用，得到

\[
2^2\cdot3^2\cdot7^2\cdot43^2=3261636\mid n.
\]

这是 Carmichael 猜想潜在反例必须满足的必要条件。**完整猜想、Ford 的巨大下界、以及原题剩余步骤都没有在本项目中得到解决。** 数值推论与统一定理共同只算一项成果。

## 贡献与已有工作的关系

这是经典初等结果的独立 Lean 证明及证明结构简化，不是新数学结果，也不主张首次形式化。独立推导和首稿在阅读已有解答前保存于 `INDEPENDENT_DERIVATION.md`。

最初只发现平台 H1–H3 分别处理有限素数。后续取得当前 main 的更强 `CarmichaelExchange.forced_square` 和相关 PR #135867 后，确认其包含本目标。于是贡献限定为：对选定的平方整除目标，直接使用 gcd–totient 乘积公式，省去更一般的素因子支撑归纳。

按平台 `prooflen.py` 去除注释及空白，独立核心（原导入、所需辅助引理、定理和命名空间）为 **1583** 字符；既有 main 中逐字保留的必要辅助引理，加同一目标的包装为 **2136** 字符，减少 **553 / 25.9%**。数值推论和审计代码均不计入比较。不能将此数字理解为取代原有更强通用定理的缩短比例；也不声称比借用已经编译好的上游引理的一行引用更短。

`source/Baseline.lean` 保留比较引理归属，独立核验同一全称目标。详见 `COMPARISON.md`、`source/comparison-lengths.json` 和 `NOTICE.md`。
运行 `compare_lengths.py` 可复算长度；Windows 使用指定的 selfcontrol Python。

## 数学证明

先用恒等式

\[
\varphi(\gcd(a,b))\varphi(ab)
=\varphi(a)\varphi(b)\gcd(a,b)
\]

证明：若 (a>0) 且 (a\mid b)，则 (\varphi(ab)=a\varphi(b))。

若 (p\nmid n)，写 (n=(p-1)b)，其中 (p-1\mid b)。素数乘法公式及上述引理给出

\[
\varphi(pb)=(p-1)\varphi(b)=\varphi(n),
\]

而 (b>0) 保证 (pb\ne n)。

若 (p\mid n) 但 (p^2\nmid n)，写 (n=pb)，则 (p\nmid b)。由 (\gcd(p,p-1)=1) 及 (p-1\mid n)，得到 (p-1\mid b)。于是 ((p-1)b\ne n)，且两者的欧拉函数相同。这两种情况均与反例假设矛盾，故 (p^2\mid n)。

## 来源、核验与复现

来源：Left to Solve 的 `find a proof` 原题 `CarmichaelTotient.charmichaelTotient`，实时快照 `source/problem-live.json` 为 `kind=open`。只筛查这一个候选。使用原始导入 `FormalConjectures.Wikipedia.CarmichaelTotient`；独立子命题的完整类型由显式 `_root_` 守卫检查，绝不把子命题当作原主目标。

固定版本：Lean `4.33.1`；Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。全部依赖固定在 `lake-manifest.json`。

本机最终核验已通过：统一定理、数值推论和同目标基线均退出 0，传递公理仅 `propext`、`Classical.choice`、`Quot.sound`。具体见 `verification/local-exact-verdict.json`、`verification/original-import.log`、`verification/baseline-verdict.json` 和 `verification/proof.sha256`。首轮错误日志留存，不能作为通过回执。导入的原题文件包含其他未解声明，但这些不在本定理的传递依赖中。

在新的 Linux/macOS Lean 环境运行：

```sh
lake exe cache get
bash verify.sh
```

在本项目共享 Windows 主机，使用 `verify_shared_windows.py`，它只读复用已固定缓存，并通过 `_manager/lean_runner.py` 的公共 mutex 编译：

```powershell
& D:/Anaconda3/envs/selfcontrol/python.exe -X utf8 -B ./verify_shared_windows.py
```

个人发布仅向 `science-prince/ai-math-research-2026`，`official_status=not_required_per_user`。没有创建或重试官方 PR，也不将个人 PR 状态、CI 状态与本地 Lean 验证混为一谈。

## English

For a positive integer with no distinct Euler-totient mate, every prime (p)
whose predecessor squared divides the integer must itself divide it at least
twice. Applying this uniform theorem to 2, 3, 7 and 43 gives the necessary
divisor 3,261,636. The full Carmichael conjecture remains open.

This is an independent formalization of a classical elementary argument, with
a smaller standalone proof for the chosen target. The inspected existing
upstream exchange theorem is stronger and already implies this result. The
25.9% reduction compares complete standalone dependency closures for the same
target, not the overall stronger upstream theorem. Original attribution is
preserved, and no mathematical novelty or first-formalization claim is made.
