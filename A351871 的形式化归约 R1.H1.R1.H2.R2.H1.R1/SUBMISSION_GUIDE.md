# 官方 PR 提交指南：`reductions/oeis-a351871.R1.H1.R1.H2.R2.H1.R1.lean`

## 1. 成果概览
- **题目编号**：`oeis-a351871`（#9，Gerbicz 猜想小周期奇圈代数消除）
- **归约文件**：`reductions/oeis-a351871.R1.H1.R1.H2.R2.H1.R1.lean`（1,860 行，0 warning，承接 `reductions/oeis-a351871.R1.H1.R1.H2.R2.lean` 的开放叶节点 `H1`）
- **前置依赖**：需先合入 `reductions/oeis-a351871.R1.H1.R1.H2.R2.lean`（见配套压缩包 `oeis-a351871.R1.H1.R1.H2.R2_verified.zip`）。
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学突破**：
  1. **无条件完全消除 $p = 3, 4, 5, 6$ 全部奇周期**：不依赖高度上界 $256^{3\cdot 2^p}$，通过内核验证的 Farkas 整数证书 + 有理奇偶/整性障碍反驳引擎（`checkCert_sound`），一次性封闭全部 4,465 个分支定界叶节点（$p=3$: 20 叶；$p=4$: 98 叶；$p=5$: 537 叶；$p=6$: 3,810 叶）。
  2. **峰后二次收缩与小因子线性界**：证明 `second_post_peak_gcd`（$\gcd(1+a+b, \mathrm{term}(a,b,3)) \ge 3$）及通用小因子界。
  3. **无损拆分**：将 $3 \le p \le 13$ 无损推进并拆分为 $7 \le p \le 9$（`H1`）与 $10 \le p \le 13$（`H2`）。

## 2. 提交前本地复核与 PR 步骤
1. 在包含 `reductions/oeis-a351871.R1.H1.R1.H2.R2.lean` 的仓库分支中复制本文件并运行：
   ```bash
   cp /path/to/reductions/oeis-a351871.R1.H1.R1.H2.R2.H1.R1.lean reductions/oeis-a351871.R1.H1.R1.H2.R2.H1.R1.lean
   tools/check.sh reductions/oeis-a351871.R1.H1.R1.H2.R2.H1.R1.lean
   ```
2. 确认 `"verdict": "accepted"` 后提交并向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request。
