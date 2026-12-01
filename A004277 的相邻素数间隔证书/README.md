# A004277：相邻素数间隔的有限证书

**2026-12-01 发布更新。** `oeis-a004277.R1.H1` 中的 100 以内正偶数间隔短证。 已提交至[上游 PR #170672](https://github.com/lefttosolve2/open-math-agents/pull/170672)，待官方验收。

**原全称猜想没有解决。** 这里核验有限结论：每个正偶数 k≤100 都是某对
相邻素数之差，同时给出平台精确子步骤 `oeis-a004277.R1.H1`（k≤100）的
更短证明。它不声称每种间隔无穷多次出现。

## 已验证的内容

- `OMA.solution`：严格保持已合并归约 R1 的原 H1 类型。
- Lean 4.33.1、本题原 import、根命名空间守卫及完整展开目标已在本机通过；
  公理仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
- 官方计数字符为 **1314**；所比较的 main 快照为 2486，减少
  1172（47.14%）；开放 H1 PR #126581 为 2130，
  减少 816（38.31%）。
- ≤128 的完整证书仅通过独立 Python 检查；该扩展的 Lean 核验于 1200 秒
  上限超时，没有 kernel 通过回执，见 `verification/extension-128-timeout.json`。

这不是新的有限范围纪录。待处理 R2 PR #130391 的源码已有声称覆盖 ≤252 的
证明；本项目没有独立编译该稿。这里的贡献是对精确 H1 的结构性压缩及
独立复核资料，不能把早已有见证的素数间隔称为新数学发现。

## 证明方法

用每种间隔的一个起始素数 p 构成有限表。根据平方根试除准则，
`decide +kernel` 直接证明 p 与 p+k 是素数，并证明全部 k−1 个内点不是
素数；没有 `native_decide` 或额外公理。由此 p+k 是大于 p 的最小素数。
使用 `Nat.count` 和 `Nat.nth` 的反演定理，得到原定义中的相邻素数间隔。

与原稿相比，删除了自定义 Boolean 素性测试、其正确性桥以及一次中间
表转换。前 50 个见证保留原作者成果；新增 14 对也只是既有数学事实的
重新计算，不主张首先发现。详见 [来源与比较](SOURCES.md)。

## 复现

依赖锁：Lean `v4.33.1`，Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`。

在本目录的 Bash 中：

```bash
lake exe cache get
bash scripts/verify.sh
```

这会检查源码哈希、构建原陈述与归约、编译 Main，并重新检查精确目标和
公理依赖。`Main.lean` 与官方单文件候选逐字节相同：

```text
SHA-256 38c3f5d28235c6eb97b1a8900d064d6544ce5d657aa370f758add9846d7ba450
```

独立计算只使用 Python 标准库。在用户的 Windows/Anaconda 环境中：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B -X utf8 computation/generate.py --verify-only
```

主筛及另一条独立筛法检查完整前缀 2..6,800,001，得到 463,872 个素数。
全部 64 对见证、4,096 个内点分解及端点素性证书均通过 Python 读回验证。
这些全前缀计数、首现位置和具体数值索引是计算结果，**没有**作为 Lean
已证明的结论；Lean 只需要局部端点和全部内点证据。详见
[计算说明](computation/COMPUTATION.md)。

## 交付与限制

`verification/local-exact-verdict.json` 是本机回执，不代表 Left to Solve
accepted、GitHub CI success 或已合并；这些远端状态由本次 PR 及独立发布
回执记录。源码中的原 `main` 陈述保留上游占位，但不被当作证明前提使用，
传递公理审计排除了 `sorryAx`。

量词与失败路线记录于 [独立数学尝试](analysis/ATTEMPTS.md)。CRT 排除内部
合数之后，仍缺两个指定端点同时为素数的存在性步骤。本项目不将
条件性构造、有限实验或未编译 Lean 草稿算作原猜想解答。

## English record

This is a shorter exact proof of the already known finite substep H1, through
gap 100. The separate certificate through 128 is computational only: its
Lean audit timed out after 1,200 seconds. The universal A004277 prime-gap
conjecture remains unresolved here. It asks for one occurrence of each
positive even gap; this work proves neither that universal statement nor
the stronger infinitely-many-occurrences assertion.

Credit and licensing follow LICENSE, NOTICE and SOURCES.md.
