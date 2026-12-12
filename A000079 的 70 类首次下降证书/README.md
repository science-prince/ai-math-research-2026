# A000079 的 70 类首次下降证书

**2026-12-12 投稿核对。** 已通过 Lean 验证。[官方 PR #170386](https://github.com/lefttosolve2/open-math-agents/pull/170386) 的裁决为拒绝，原因是另一份同题证明已先合入官方主线。这里归档本稿和它的核验记录。

令 `T(n)=n/2`（偶数）或 `3n+1`（奇数）。对 Left to Solve 子步骤 `oeis-a000079.R1.H4.R1.H1` 指定的 70 个模 8192 余数类，Lean 验证了每一类的首次严格下降时间。24 类为 16 步，18 类为 19 步，28 类为 21 步。统一最优步数上界为 21。首次下降时的收缩不等式为 `8192*T^[k](n) ≤ 6561*n+10433`，其中 10433 是最小非负加法常数。完整 Collatz 猜想仍未解决。

This Lean development certifies the first ordinary hailstone descent and sharp constants for a fixed list of 70 residue classes. The Lean 4.33.1 audit checked the platform's exact H1 and the transitive axioms of 13 declarations. The official submission is [Left to Solve PR #170386](https://github.com/lefttosolve2/open-math-agents/pull/170386). Official status is recorded there.

采用 [固定证明](proofs/oeis-a000079.R1.H4.R1.H1.lean)、固定依赖与 [本机核验回执](verification/local-verdict.json)。[对比存档](verification/comparison.json)记录基线 PR #151872 的 79,413 个有效字符与本稿的 5,001 个字符。[独立 Python 枚举](scout/README.md) 由 Lean 的证书健全性定理逐项接回精确目标。比较和许可证保留原作者署名。

## 复现 / Reproduction

使用 Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。`libsrc/` 包含原始上游依赖。把该目录三份源码按模块顺序（statement、R1、R1.H4.R1）编译到 `LEAN_PATH`，再用 Lean 编译 [SubmissionAudit.lean](verification/SubmissionAudit.lean)。Windows 的 [`scripts/lean.ps1`](scripts/lean.ps1) 给出了本机核验所用的固定目录和共享互斥锁。也可将单文件提交置于 [上游检查器](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) 的 `proofs/` 目录，调用其 `tools/check.sh`。

用 Python 运行 `scout/verify_a000079_h1.py --check`、`scripts/build_submission.py`、`scripts/prepare_audit.py` 可复现数据、单文件证明及追加的审计命令。`scripts/verify_result.py` 还会逐字节比对 `upstream/` 中在固定版本 `9309fc7f96c242faeff80b6c57d78b9e252d5c2f` 的原始 statement 和两份 reduction，并读取 `verification/` 中的 Lean 与 lint 回执。
