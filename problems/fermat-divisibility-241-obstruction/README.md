# 费马数整除刻画：16·241^k 残余族的模障碍

本项目独立证明了 OEIS A000215 整除刻画分支的一个必要条件。令
`x = 16 * 241^k`。对每个自然数 `k`，若 `x^4 - 1 ∣ 2^x - 1`，则

```text
k mod 3 ≠ 1,    k mod 5 ≠ 3,    k mod 7 ≠ 1.
```

这是一个无限参数族上的部分成果，不是原题、完整 H3、或全部 `16*241^k` 家族的解答。它不证明费马数在第5项之后均为合数，也不证明原题中的最小素因子界。未提出新的数学首创性主张。

## 与原研究的关系

选题来自 Left to Solve 的 **find a proof** 池，原题为 `oeis-a000215`。在已合并的 `oeis-a000215.R2.H4.R1` 中，`sixteen_prime_power` 对此素数底数只给出 `k mod 4 = 1`；相关开放 PR #163965 将 `16*p^k` 族单列为待证 H1。我们证明了这两个已核对版本没有给出的三个额外条件。原分支、主线提交、PR head、实际源码和比较说明保存在 `references/` 与 `COMPARISON.md`。

在原残余类 `k ≡ 1 (mod 4)` 中，一个模420周期包含105个类，三个新条件恰好留下48个类，排除57个类，即 `19/35 ≈ 54.29%`。这些计数和周期归约也由 Lean 验证。**留下的48个类只是通过这三个必要测试，不表示存在解。** 这是对这个明确残余族的进展，不是原题整体进度的百分比。

## 证明

若 `x^4 - 1 ∣ 2^x - 1` 且 `x^4 ≡ 1 (mod q)`，必有 `2^x ≡ 1 (mod q)`。分别取以下三个模数制造矛盾：

| 排除条件 | 模数 q | x^4 的余数 | 2^x 的余数 |
|---|---:|---:|---|
| `k ≡ 1 (mod 3)` | 7 | 1 | 2，因为 `x ≡ 1 (mod 3)` |
| `k ≡ 3 (mod 5)` | 41 | 1 | 18，因为 `x ≡ 16 (mod 20)` |
| `k ≡ 1 (mod 7)` | 29 | 1 | 属于 `{7,16,20,23,24,25}`，均不等于1 |

第三行使用 `241^6 ≡ 1 (mod 28)`，把指数归约到6个类。整套证明只进行小模数运算，无须构造巨大的 `2^(16*241^k)`。

## Lean 验证

- Lean：`leanprover/lean4:v4.33.1`。
- Mathlib：`0df444a360eaa60ab8c11dca51a86af692955474`。
- 主定理：`OMA.A000215_Residual241.necessary_congruences`。
- 辅助交付：无限族排除式、原周期类数105、剩余类数48、模420周期等价。
- `Main.lean` SHA256：`02ab452c9f7f32115760f2ed082ea130870e6f9e0552eda62c939947819fecb7`。
- 本机公共互斥锁下真实编译退出0；显式 `_root_` 目标守卫通过；五项审计目标的传递公理都包含于 `propext / Classical.choice / Quot.sound`。没有新增公理或不受内核检查的证明计算。

首次候选因一个自然数正性证明的写法错误而被拒绝；失败日志保留，并未计为通过。当前交付使用修正后的通过稿。数值搜索只用于发现候选，不充当证明。官方 PR 按用户要求未创建、无需依赖官方 CI；个人仓库的发布状态另见 PR 回执。

## 复现

在已有相同 Mathlib 缓存的本机，使用指定 Anaconda 环境和公共编译入口（不修改或重下载共享依赖）：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 ./verify.py `
  --runner 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/_manager/lean_runner.py' `
  --packages 'D:/LeanShared/lefttosolve-v4.33.1/packages'
```

普通独立环境先依照本目录的 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json` 准备依赖：

```text
lake exe cache get
python verify.py --lake
```

本机仍必须使用 `D:/Anaconda3/envs/selfcontrol/python.exe`，不能使用系统 Python。`verify.py` 拼接实际 `Main.lean` 与固定守卫后检查一次，输出当前编译日志、SHA256和公理回执。`--check-existing` 只核对已有回执与冻结的实际编译文件，明确不声称重新编译。

## English summary

This independently developed Lean proof gives three necessary congruence conditions for the residual family `x = 16*241^k` in the divisibility characterization attached to OEIS A000215. It excludes 57 of the 105 residue classes modulo420 that satisfy the previously established condition `k = 1 mod4`. The other48 classes remain candidates only. The full conjecture and the complete residual branch remain unresolved.

The proof uses witnesses7,41,29 and modular exponent periodicity. All five audited statements were kernel-checked with Lean4.33.1 and the pinned Mathlib revision, using only the three allowed foundational axioms. Source snapshots are provenance documents, not imported proof dependencies. No claim of a new mathematical discovery or exhaustive literature priority is made.

Original code: Apache-2.0. Attribution and the separate OEIS text license are recorded in `NOTICE`.
