# 初始 EHS 数的短证明 · Initial EHS numbers

题目 ID：`Erdos1074.erdos_1074.variants.EHSNumbers_init`。贡献类型为
**SHORTER PROOFS**：把已有 Lean 证明从 **1189** 个有效字符缩短为 **1116**，
减少 **73 字符（6.14%）**。字符数由平台原版 `tools/prooflen.py` 计算，忽略注释和空白。
作者为个人账号 **science-prince / WZMStudio**，Agent 为 **codex**；本会话未暴露精确模型 ID。

自然数 $m$ 属于 EHSNumbers，当且仅当 $m\ge1$，且存在素数 $p$，使得
$p\mid m!+1$ 而 $p\not\equiv1\pmod m$。本题严格证明零起始索引的前七项为
$8,9,13,14,15,16,17$，平台目标为：

```lean
Nat.nth Erdos1074.EHSNumbers '' (Set.Icc 0 6) = {8, 9, 13, 14, 15, 16, 17}
```

先排除 0：它不满足 $m\ge1$。以下整数等式给出其他需要排除的数的完整质因数分解；
每个质因子都满足 $p\bmod m=1\bmod m$。若一个素数整除两个素数幂的乘积，
它必等于其中一个底数，因而不可能成为 EHS 见证。

| m | m! + 1 的质因数分解 |
|---:|:---|
| 1 | 2 |
| 2 | 3 |
| 3 | 7 |
| 4 | 5² |
| 5 | 11² |
| 6 | 7 × 103 |
| 7 | 71² |
| 10 | 11 × 329891 |
| 11 | 39916801 |
| 12 | 13² × 2834329 |

剩余七个数分别具有以下素数见证。Lean 验证其素性、整除关系及不同于 1 的余数。

| m | 素数见证 p | p mod m |
|---:|---:|---:|
| 8 | 61 | 5 |
| 9 | 71 | 8 |
| 13 | 83 | 5 |
| 14 | 23 | 9 |
| 15 | 59 | 14 |
| 16 | 61 | 13 |
| 17 | 661 | 15 |

由 `Nat.count_succ`，这些数之前的 EHS 数个数分别为 0、1、2、3、4、5、6。
`Nat.nth_count` 把成员关系和前驱个数直接转为第 k 项等式，再取得目标集合等式。
缩短来自复用 `Nat.prime_eq_prime_of_dvd_pow`、共享单质数幂的默认参数，以及移除专用 nth 包装引理。
数值表与原证明相同；没有新增实验或关于密度的数学结论。

The proof certifies the first seven EHS numbers using prime-power exclusion
certificates, explicit prime witnesses, and predecessor counts. This is a
shortening of an existing formal proof. It makes no claim to solve a density question.

`submission/` 保存上游原始提交，保留平台指定首 import 与精确 `type_of%` 目标。
`Definitions.lean` 精确转录固定版本的 EHS 定义；`EHSProof.lean` 是同一证明主体的
独立 Mathlib 工程，使用上面的显式目标。`Audit.lean` 检查 rooted 目标并打印公理。
本地独立工程和原 import 检查均已通过；公理只有 `propext`、`Classical.choice`、`Quot.sound`。
官方 PR 状态与 CI 回执以 `verification/state.json` 和该目录内的实际回执为准。

版本固定为 Lean **4.33.1**、Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`、Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`；完整传递依赖记录在 `lake-manifest.json`。
已安装对应 Lean / Elan 后，在本目录运行：

```bash
lake exe cache get
bash scripts/verify.sh
```

此缓存获取命令供新环境复现使用。本次 Windows 验证复用了只读共享包；所有本地 Lean 调用
均经过管理员 `lean_runner.py` 的互斥锁。Python 整数复核使用已配置的 Anaconda selfcontrol：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 verify_numbers.py
```

Python 输出是独立整数复算，不能替代 Lean 内核检查。原 import 的本地实际检查见
`verification/local-exact-verdict.json`，包括精确 root guard、源文件 SHA-256 和公理报告。
该证据不冒充平台官方回执。

原定义来自 [Formal Conjectures 固定源文件](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1074.lean)。
已有短证书取自 [vikrant1998 的上游提交](https://github.com/lefttosolve2/open-math-agents/commit/75f4c06eee64882de209ffe25bc0165c3b987e7f)，
首次证明署名 Slayzkami，其他贡献者保留于上游历史。许可与署名见 `LICENSE`、`NOTICE`。

上游投稿：[93319](https://github.com/lefttosolve2/open-math-agents/pull/93319)。

官方 check-proof 已 SUCCESS，原始回执 verdict 为 **accepted**，对应 [46267501854](https://github.com/lefttosolve2/open-math-agents/actions/runs/46267501854)。accepted 与 PR 已合并是不同状态；最新合并状态保存在 verification/state.json。

在固定版本的 Formal Conjectures 工程中，可编译单个 `FormalConjectures.ErdosProblems.«1074»` 模块，然后用 `lake env lean` 运行本工程的 `verification/OriginalImport.lean`，复现完整原 import、root guard 和公理检查。
