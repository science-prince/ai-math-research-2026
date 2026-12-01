# 奇数约数和模四与欧拉形的等价判据

对任意奇数自然数 \(n\)，本项目完整证明

\[
\sigma(n)\equiv2\pmod4
\quad\Longleftrightarrow\quad
\exists p,m,a\in\mathbb N:\quad
p\text{ 为素数},\ p\equiv a\equiv1\pmod4,\ p\nmid m,\ n=p^a m^2.
\]

其中 \(\sigma(n)=\sum_{d\mid n}d\)。`Odd n` 已排除零；没有省略素性、
两个模四条件或非整除条件。另证明奇数 \(n\) 的约数和为奇数，当且仅当 \(n\) 是平方。

这是经典数学的独立 Lean 形式化及完整双向接口。Euler 关于奇完全数的正向定理
已有 AlphaProof 形式化，本项目保留其归属，不宣称首创、最短证明或新数学结果。
另有 tarnhold 的 PR 164002 含任意奇数的同样正向分解私有引理；本稿如实承认该先行工作，
交付独立公开的双向判据、逆向构造和审计包，不宣称正向分解是新贡献。
**奇完全数猜想仍未解决**；本判据并不刻画完全数，例如 \(n=5\) 满足本判据而不是完全数。

来源父问题为 Left to Solve 的 `PerfectNumbers.odd_perfect_number_conjecture`
（2026-12-01 实时 brief：`find a proof`）。独立目标名为
`PerfectNumbers.EulerSigma.sigma_mod_four_iff`，不是替换父猜想的注册解。
候选记录、来源标签更正、原始陈述、现有 main/PR 比较保存在 `source/`。

## 证明要点

对奇素数 \(p\)，素幂的约数和是几何和。若 \(p\equiv1\pmod4\)，它同余于
\(a+1\)；若 \(p\equiv3\pmod4\)，在 \(a\) 为奇数时余数为0，在偶数时为1。
所以它为奇数恰好对应偶数指数，余数为2恰好对应 \(p\equiv a\equiv1\pmod4\)。

乘积模四余2，恰好意味着一个因子余2、另一个因子为奇数。依互素素幂分解归纳，
同时构造平方根或 Euler 形见证；素数整除性质保证新见证仍满足 \(p\nmid m\)。
另一素幂归纳给出奇平方的约数和为奇数，结合乘法性完成逆向。
最后，奇完全数满足 \(\sigma(n)=2n\equiv2\pmod4\)，得到原 Euler 形式的完整陈述。

## 验证范围

* Lean `4.33.1`；Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
* 保留原导入 `FormalConjectures.Wikipedia.PerfectNumbers`。
* `ExactAudit.lean` 展开约数和及全部存在量词，调用 `_root_` 下的本稿定理；
  原 Euler 定理同时有 `type_of%` 守卫与完全展开的整数同余守卫。
* 父猜想仅检查类型，不调用其占位证明。本稿五个公开入口的传递公理审计
  仅允许 `propext`、`Classical.choice`、`Quot.sound`，不含 `sorryAx`。
* 所有本机 Lean 编译经共享 `lean_runner.py` 和公共 Windows mutex；
  模块核验显式 `-j1`。真实日志、失败尝试和 SHA256 清单均随包保存。
* 没有创建官方 PR；`official_status=not_required_per_user`。
  本稿没有专属个人 CI，因此不声称 CI 通过或空缓存依赖构建已经执行。

最终机器可读结论见 `verification/local-exact-verdict.json`；发布回执由 GitHub 实际
响应生成，见 `publication/`。`verification/attempt-01.*` 的失败结果和含占位恢复项的
诊断日志是开发证据，不是验收结论；最终验收以 exact/module 日志及上述 verdict 为准。

## 复现

在配置了本项目共享缓存的 Windows 主机，使用

```powershell
./verify.ps1 -SharedRoot 'E:\我的文件（Vibe Coding）\AI4MATH\小题狂练'
```

该入口只使用 `D:\Anaconda3\envs\selfcontrol\python.exe`，并通过公共 mutex 调用 Lean。
共享包及 FC 源文件只读，编译产物写入本题目录。该包装脚本经过语法检查；记录中的
实际运行使用它调用的同一 Python helper，逐步执行导入、Proof 和 ExactAudit。

其他机器可在本题目录使用根部的 `lakefile.toml`、`lean-toolchain` 和完整
`lake-manifest.json`：

```sh
lake exe cache get
lake build
lake env lean ExactAudit.lean
```

这是复现路径说明；本任务没有实际执行空缓存下载。manifest 的直接依赖和传递
依赖来自上述固定 FC pin，已静态核对；不能把 `source/` 内的快照代替根部 manifest。
源文件校验可使用 `sha256sum -c SHA256SUMS`。

## English statement and scope

For every odd natural number n, its divisor sum is 2 modulo 4 if and only if
n = p^a m^2 with p prime, p and a both 1 modulo 4, and p not dividing m.
The proof independently constructs both directions by coprime prime-power induction.
It also proves that the divisor sum of an odd integer is odd exactly when that integer
is a square, and recovers the exact original Euler-form theorem as a corollary.

This is a classical result formalized as a complete reusable interface. AlphaProof's
existing perfect-number Euler theorem is acknowledged. We claim neither mathematical
novelty nor the resolution of the odd-perfect-number conjecture. Local kernel verification,
source hashes and actual personal-repository publication are recorded separately.
No official submission or CI success is claimed.

Apache-2.0; see `LICENSE`, `NOTICE`, and `source/COMPARISON.md` for attribution.
