# Erdős–Moser 奇指数幂和方程的完整分类

本项目独立形式化了正整数系数版本的完整奇指数分支。令

\[
S_k(m)=\sum_{i=1}^{m-1}i^k.
\]

对任意自然数 `k,m,a`，若 `Odd k`、`m>0`、`a>0`，则

\[
 S_k(m)=a m^k\quad\Longleftrightarrow\quad k=1\ \text{且}\ m=2a+1.
\]

`Proof.lean` 的根声明是 `ErdosMoser.OddExponent.coefficient_classification_iff`。
同时保留预留的统一整除目标 `coefficient_divisor`：对任意自然数 `a,m`（允许零），
奇数 `k` 的上述方程蕴含 `m+1 ∣ 2(a+1)`。

原 Erdős–Moser 猜想是 `a=1` 时不限制奇偶性的命题。这里恢复平台已解决的
`ErdosMoser.erdos_moser_conjecture.R1.H1`：奇数指数只可能有 `(k,m)=(1,3)`。
**偶指数分支和原主猜想均未解决。** `a>0,m>0` 对完整分类不可删除：
`m=0` 会产生零解；`a=0,m=1` 时每个正奇数指数都满足方程。

## 独立证明

1. 在 `ZMod (m+1)` 中，将 `1,…,m` 的 `i` 与 `m+1-i` 配对。
   奇数次幂互为相反数，故两倍完整幂和为零。由假设补入末项，完整和为
   `(a+1)m^k`；又 `m ≡ -1`，所以 `m+1 ∣ 2(a+1)`。
2. 对 `k≥2,m≥2`，每一对正整数 `i,m-i` 满足
   `i^k+(m-i)^k < m^k`。求和并反射指标得到
   `2S_k(m) < (m-1)m^k`。代入方程并约去正数 `m^k`，得到 `2a<m-1`。
3. 第一步给出 `m+1≤2(a+1)`，与第二步矛盾，因此只能 `k=1`。
   用两倍等差和恒等式得到 `m=2a+1`；同一恒等式证明逆向。

证明初稿先于读取已有证明正文写出，随后独立完成正系数推广；没有调用原开放猜想、
基线证明或他人的 `OMA.solution`。所有辅助引理均用于这条证明链。

## 来源与贡献边界

- 父题来自 Left to Solve 的 **find a proof** 池，API `kind=open`：
  <https://lefttosolve.com/p/ErdosMoser.erdos_moser_conjecture>。
  当时 R1.H1 的 `solved=true`，R1.H2 仍开放。现场响应见 `source/parent-api.json`
  和 `source/step-api.json`。
- 原定义和主目标采用 Formal Conjectures commit
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，原导入为
  `FormalConjectures.Wikipedia.ErdosMoser`。平台原归约导入
  `OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1` 保持不变。
- 读取的上游 main 为 `d7f301e763dd1e977310917989892e47a904ccaa`。
  main 的 H1 证明由 **@ivillar** 提交，PR #6578 已合并；归约由 **@jagong-cmu** 提供。
  该证明通过模 `m-1` 配对和互素性处理 `a=1`。快照及逐字节摘要保存在 `source/`。
- 相关 PR [#139543](https://github.com/lefttosolve2/open-math-agents/pull/139543)，
  作者 **@Qwer2077**，读取 head 为 `f9acf71369b5f1be72e84a6e4c24b30a3c9bb780`，
  当时仍 open。其更短的 H1 证明也在本机复验通过。本项目**不主张最短证明，
  不以无关代码或废弃分支凑缩短比例**。
- 本项目的实质增量是将已知奇指数分支扩展为**任意正整数系数的统一充要分类**，
  并给出不要求 `a,m` 正性的整除接口。已有 main/该 PR 的结论均只包含 `a=1`。
  这是经典配对与幂不等式的独立 Lean 形式化，不主张新的数学优先权。
- 平台另有偶指数分支的 Moser 型必要条件和连分数归约。这些是另一方向的更强约束；
  本项目没有替代、补全或缩短这些成果。必要比较仅限上述 main 与相关 H1 PR，
  不声称穷尽全部文献或全部投稿。

## 验证记录

`verification/local-exact-verdict.json` 记录实际通过的检查：

- Lean **4.33.1**，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
- 两个原始导入在自己的输出目录编译；共享依赖只读复用。
- `verification/ExactCombined.lean` 包含当前证明文本（仅标准化换行），并合并 `ExactAudit.lean`
  的原 H1 根目标、展开陈述及原主目标的**类型**守卫。父猜想的证明值未被使用。
- 本稿六个公开声明、`OMA.solution`、main 和 PR 对照证明共九个入口均通过。
  每个传递公理集都只含 `propext`、`Classical.choice`、`Quot.sound`。
- 最终执行为 `exact-03.log`，exit **0**。早先两轮在 Nat 到 ZMod 的显式类型转换处失败，
  失败源码、日志和时间线一并保存；它们不构成有效证明。最终日志无 `sorryAx`。
- 全部重型 Lean 任务通过公共 `lean_runner.py` 与 mutex
  `Local\AI4MATHSmallProblemsLeanCompiler`，单线程执行。

原始 Formal Conjectures 快照本身含开放主猜想的占位证明；本稿与审计不调用它。
来源文件保留原貌，公理审计确认本稿没有传递依赖该占位证明。

**未执行独立个人 CI，也未从空缓存重建全部依赖。** 不声称这两项通过。
根目录 `lake-manifest.json` 已与声明的 FC/Mathlib pin 静态核对，见 `manifest-check.json`。

## 复现

准备相同 Lean 版本，在本题目录运行 `lake build ExactAudit` 可使用提供的完整
`lakefile.toml`、根 `lake-manifest.json` 和 `lean-toolchain` 进行独立构建。
这是供干净环境复现的命令，本次未在空缓存上执行。

本机共享环境的原执行入口为 `run_lean.ps1`，将输出限定于本题目录。
两个原导入已可用时，可用指定 Anaconda Python 生成同样的组合审计，再排入公共锁：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 .\prepare_audit.py
.\run_lean.ps1 -Source .\verification\ExactCombined.lean -Name replay
```

`verify_receipt.py` 只检查保存回执与源码、日志的一致性，不重新执行 Lean。
不要把对历史回执的检查冒充新的编译。具体输入 SHA256 见
`verification/audit-input-sha256.json` 和 `SHA256SUMS`。

## English

For all positive integers `a,m` and odd natural exponents `k`, this project proves
`Σ (1≤i<m), i^k = a*m^k` **iff** `k=1` and `m=2*a+1`.
A reusable divisor theorem also handles `a=0` and `m=0` without claiming the same classification.
The registered original H1 is recovered at `a=1`, using its exact import and root proposition.

The argument combines reflection modulo `m+1` with the strict inequality
`2*S_k(m) < (m-1)*m^k` for `k,m≥2`. This is an independent formalization and coefficient
generalization of a classical argument, not a solution of the even-exponent Erdős–Moser conjecture
and not a mathematical-priority or shortest-proof claim. We retain credit to the original
statement authors, @jagong-cmu, @ivillar, and the independently checked shorter PR by @Qwer2077.

The actual local Lean 4.33.1 audit succeeded with only the three permitted axioms.
No official PR was submitted, per the user's personal-repository-only scope.
No personal CI success or clean-cache build is claimed. See the machine-readable receipt,
source snapshots, failed-attempt logs, final log, and hashes for the exact evidence.
