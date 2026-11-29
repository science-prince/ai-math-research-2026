# 验证记录

日期：2026-11-29（Asia/Shanghai）。结果按验证范围分别记录。

## 统一仓库迁移

本工程迁入 `science-prince/ai-math-research-2026` 的 `topic1/` 目录。Lean 源码、固定依赖和验证脚本保持不变；CI 调整到仓库根目录的 `.github/workflows/topic1-lean.yml`，在 `topic1/` 中运行。

旧独立仓库在迁移前的 GitHub Actions run `46251631237` 已实际完成并返回 SUCCESS。机器可读记录和验证步骤输出保存在 `verification/previous-repository-ci.json` 与 `verification/previous-repository-ci.log`。这是迁移前的历史证据，统一仓库的新 CI 状态由本仓库 Actions 页面给出。

## 修正版

- 平台分支修复提交：`2be79e13`；追加来源声明后的提交：`dec1a1e1`（只修改注释）。
- 精确目标及第一行 import 保持不变。
- 官方 `tools/lint.py`：通过。
- 官方 `tools/prooflen.py`：1808 → 1579，减少 229 字符（12.67%）。
- 完整独立语义检查：Lean/Mathlib 4.33.1 编译退出码 0；日志见 `verification/semantic-check.log`。
- 公理报告：`'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`。
- 独立工程的 `lake build RosenLower` 与 `scripts/verify.ps1` 也已实际运行成功，日志见 `verification/local-package-check.log`。
- 平台原始 import 的修正版正式重检：已推送，等待最新 CI。

仓库自身的 GitHub Actions 编译 `RosenLower.lean` 并运行 `verification/AxiomAudit.lean`。这个独立工程直接携带固定定义，平台则通过 Formal Conjectures 原始 import 和根命名空间目标检查验收。两种检查的范围不同。

## 首轮 CI 与修复

[原平台 run 46248437860](https://github.com/lefttosolve2/open-math-agents/actions/runs/46248437860) 在 2026-11-29 17:55:42（Asia/Shanghai）以 FAILURE 结束。官方 verdict 为 `rejected / does not compile`，原始诊断保存在 `verification/original-first-verdict.json`。

诊断指出 `OMA.le_pairCount` 中的 `simp` 留下了子目标 `j ≤ x`。该事实已由区间成员关系给出为 `h2`，但先前只向简化器提供了 `Nat.lt_succ_of_le h2`，未提供 `h2` 本身；在完整上游导入的化简环境下，两者没有按预期完成同一目标。窄 Mathlib 导入的早期检查未发现该差异。

修正版显式使用 `h2` 以及 `Nat.lt_succ_iff`：

```lean
simp [h0, h j h1 h2, h1, h2, Nat.lt_succ_iff]
```

同时补充模块说明注释，消除首轮缺少模块文档的警告。修订未更换目标，也未增加任何假设或公理。

## 精确环境

| 项目 | 固定值 |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Lean commit | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib commit | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Formal Conjectures commit | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Python（本机计数与静态检查） | Anaconda `selfcontrol` 环境 |

独立 Lean 构建和公理检查不需要 Python。若在作者的 Windows 环境中运行计数工具，应使用配置好的 Anaconda Python：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 tools/prooflen.py proofs/Erdos954.erdos_954.variants.lower.lean
```

尚未验收的状态不能视为平台已经合并或授予积分；正式结果以原 PR 与其最新 verdict 为准。
