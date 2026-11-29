# C₆ 的围长

**Girth of the six-cycle**

六个顶点组成的环图 C₆ 的围长等于 6。围长指最短简单环的边数。本项目复现该已知结论的一份更短 Lean 证明，官方计数从 **437 缩到 408 个字符**，减少 **29 个字符（6.64%）**。 [中英证明解读](SOLUTION.md) · [固定的上游命题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/WrittenOnTheWallII/Test.lean#L421-L423)

The cycle graph on six vertices has girth 6. This project reproduces a shorter Lean proof of that known result. The official count drops from **437 to 408 characters**, a saving of **29 (6.64%)**. [Original PR #79379](https://github.com/lefttosolve2/open-math-agents/pull/79379)

## 验收与复现 · Verification and reproduction

- 上游检查在 2026-11-29 18:09:06（上海时间）接受了精确的 `type_of%` 目标和原始导入，公理仅为 `propext`、`Classical.choice`、`Quot.sound`。 [官方运行](https://github.com/lefttosolve2/open-math-agents/actions/runs/46249470387) · [验收回执](verification/verdict.json)
- [平台原始提交](submission/WrittenOnTheWallII.Test.C6_girth.lean)保留官方验收的 Git blob。[独立工程](C6Girth.lean)用固定版本 Mathlib 和显式命题复现同一证明体。The standalone package checks the same proof body and explicit proposition. [SHA-256 校验](verification/proof.sha256) · [独立复现 CI](../.github/workflows/c6-girth-lean.yml)

安装 Elan 并进入本目录，准备固定版本的 Mathlib 缓存，再运行对应脚本。Install Elan, enter this directory, fetch the pinned Mathlib cache, and run the check for your shell.

```bash
lake exe cache get
bash scripts/verify.sh
```

```powershell
lake exe cache get
& './scripts/verify.ps1'
```

脚本构建 Lean 工程并运行公理审计。以下 PowerShell 命令在本机的 Anaconda `selfcontrol` 环境复算长度，预期输出 `shorter 408 437`。The optional length check uses the bundled upstream counter and baseline.

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 scripts/prooflen.py verification/baseline.lean submission/WrittenOnTheWallII.Test.C6_girth.lean
```

## 来源与署名 · Sources and credit

平台的首份 Lean 证明归 `eitanteperman`，本次与 `MMexicann` 的 437 字符版本比较。408 字符版本由 `science-prince` 使用 Codex 提交。The first platform proof is credited to eitanteperman. This revision by science-prince uses the 437-character revision by MMexicann as its baseline. [首次证明](https://github.com/lefttosolve2/open-math-agents/commit/83de3eca7a815bc1a6f1360c3b47213e2f432ced) · [比较基准](https://github.com/lefttosolve2/open-math-agents/blob/09fdccf851a347dffaad3b1ec31db472860cc317/proofs/WrittenOnTheWallII.Test.C6_girth.lean) · [版本记录](verification/provenance.json) · [许可](LICENSE) · [署名](NOTICE)
