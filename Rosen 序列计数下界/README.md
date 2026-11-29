# Rosen 序列计数下界 · Lean 证明

[![Lean proof](https://github.com/science-prince/ai-math-research-2026/actions/workflows/topic1-lean.yml/badge.svg)](https://github.com/science-prince/ai-math-research-2026/actions/workflows/topic1-lean.yml)

本目录保存 `Erdos954.erdos_954.variants.lower` 的简化证明，以及可独立编译的 Lean 工程。精确结论是：

```lean
∀ x : ℕ, x ≤ Erdos954.solutionCount x
```

这是 **已有基础结果的证明简化**。Erdős #954 的完整渐近估计问题仍不在本仓库的证明范围内。原形式化证明由 danhab05 提交，后经 VestigeClub、Witek-ops 简化；本次只改进数对计数中的单射论证。

原平台提交：[Left to Solve PR #78597](https://github.com/lefttosolve2/open-math-agents/pull/78597)。作者账户：[science-prince](https://github.com/science-prince)（WZMStudio）；使用工具：Codex。

## 本次改进

用 `Finset.card_le_card_of_injOn` 直接证明 `j ↦ (0, j)` 给出单射，替代显式嵌入、映射后有限集和子集关系的构造。官方计数工具忽略注释与空白后，完整提交文件从 **1808 缩短到 1579 字符**，减少 **229 字符（12.67%）**。

证明思路：若最终合法数对不足 `x` 个，则由 Rosen 序列的最小值定义，所有 `1 ≤ j ≤ x` 都满足 `rosen j ≤ x`。于是 `(0, j)` 至少给出 `x` 个互不相同的合法数对，矛盾。详见 [数学说明](docs/MATHEMATICS.md)。

## 复现

依赖版本固定为 Lean **4.33.1**，Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`，完整依赖锁定见 `lake-manifest.json`。安装 [elan](https://github.com/leanprover/elan) 和 Git 后：

```bash
git clone https://github.com/science-prince/ai-math-research-2026.git
cd 'ai-math-research-2026/Rosen 序列计数下界'
lake exe cache get
bash scripts/verify.sh
```

PowerShell 中最后一步使用：

```powershell
./scripts/verify.ps1
```

验证脚本编译 `RosenLower.lean`，再核对完整目标与 `OMA.solution` 的公理依赖，允许的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。首次运行需要下载 Lean 和 Mathlib。

## 文件与验证范围

| 文件 | 用途 |
| --- | --- |
| [RosenLower.lean](RosenLower.lean) | 独立语义版本：从固定 Formal Conjectures 复制定义，证明展开后的完整结论 |
| [proofs/Erdos954.erdos_954.variants.lower.lean](proofs/Erdos954.erdos_954.variants.lower.lean) | 平台原始 import 和精确 `type_of%` 目标，内容与修正版 PR 一致 |
| [verification/AxiomAudit.lean](verification/AxiomAudit.lean) | 复核目标并输出完整证明的公理依赖 |
| [docs/VALIDATION.md](docs/VALIDATION.md) | 实际验证结果、首轮 CI 诊断及修订说明 |
| [docs/PROVENANCE.md](docs/PROVENANCE.md) | 上游来源、原作者与改动范围 |

独立工程的验证与平台原始 import 的正式验收分别记录。首轮平台 CI 在简化步骤留下 `j ≤ x` 子目标，修正版已显式使用该假设；正式重检结果以 PR 页面及验证记录为准。

Apache License 2.0；第三方来源及原作者署名保留于 [NOTICE](NOTICE)。
