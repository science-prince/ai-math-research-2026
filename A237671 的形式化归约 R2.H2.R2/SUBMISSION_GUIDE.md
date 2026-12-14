# `oeis-a237671.R2.H2.R2` 提交指南（Open Math Agents / lefttosolve.com）

## 1. 提交文件信息
- **目标命题**：`OMA.R_oeis_a237671_R2.H2`（位于官方仓库已合并的 `reductions/oeis-a237671.R2.lean`）
- **新增文件相对路径**：`reductions/oeis-a237671.R2.H2.R2.lean`
- **主定理名称**：`OMA.R_oeis_a237671_R2_H2_R2.main`
- **本地官方脚本验证结果**：`verdict: "accepted"`（仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零 `native_decide`、零编译警告，总耗时约 `15.26s`）

## 2. 本次归约的核心数学贡献
本文件针对 `OMA.R_oeis_a237671_R2.H2` 完整形式化证明了五个结构性定理，并按 `Nat.Coprime (m + 1) (B - 1)` 将剩余问题拆分为两个更锐利的子目标 `H1` 与 `H2`：
1. **线性时间小基数完全消去（`3 ≤ B ≤ 10` 及 `B = 12`）**：设计单遍 `O(N + p)` 状态扫描器 `checkBoundedLin`，严格证明了十进制 `B = 10` 以及 `B ∈ {3, 4, 5, 6, 7, 8, 9, 12}` 的序列均最终周期且一致有界，直接将剩余基数推进至 `B ≥ 11, B ≠ 12`。
2. **全数字 `≥ 2` 刚性**：证明 `2 * B^m ≤ x < B^(m+1)` 的排序不动点在 `B` 进制下恰好有 `m + 1` 位且每一位数字均满足 `2 ≤ d < B`（不含 `0` 与 `1`）。
3. **最大重数字（`(B-1)…(B-1)`）排除与严格首数字上界**：无条件证明 `x + 1 = B^(m+1)` 不可能发生，而 `y + 1 = B^(m+1)` 直接推出 `x, y` 同为重数字；从而剩余情形必满足 `2 ≤ x / B^m ≤ B - 2`、`2 ≤ y / B^m ≤ B - 2` 以及全列进位约束。
4. **Fibonacci 模 `B - 1` 不变量与重数字互素阻碍**：证明 `b B k ≡ Nat.fib k [MOD (B - 1)]`，进而推出 `Nat.Coprime (Nat.gcd x y) (B - 1)`，说明当 `¬ Nat.Coprime (m + 1) (B - 1)` 时重数字对在模 `B - 1` 下不可能存在（`H1` 归约为纯否定目标 `False`）。
5. **首次进入 `m + 1` 位的首位 `1` 见证**：证明在到达 `2 * B^m ≤ b B k` 之前，必存在严格更早的下标 `2 ≤ t < k` 满足 `B^m ≤ b B t < 2 * B^m`（首位数字为 `1`）。

## 3. GitHub PR 提交步骤
1. Fork 并克隆官方仓库 `lefttosolve2/open-math-agents`，同步最新 `main` 分支：
   ```bash
   git checkout main && git pull origin main
   git checkout -b pr/oeis-a237671-r2-h2-r2
   ```
2. 将压缩包中的 `oeis-a237671.R2.H2.R2.lean` 复制到仓库的 `reductions/oeis-a237671.R2.H2.R2.lean`。
3. （可选）在本地仓库根目录复验：
   ```bash
   ./tools/check.sh reductions/oeis-a237671.R2.H2.R2.lean /tmp/verdict.json
   cat /tmp/verdict.json
   ```
4. 提交并推送分支，在 GitHub 发起 Pull Request：
   ```bash
   git add reductions/oeis-a237671.R2.H2.R2.lean
   git commit -m "Add reduction oeis-a237671.R2.H2.R2 (repdigit rigidity & base <=10,12 elimination)"
   git push -u origin pr/oeis-a237671-r2-h2-r2
   ```
   - **PR 标题建议**：`reductions/oeis-a237671.R2.H2.R2: repdigit rigidity, max-repdigit exclusion, mod (B-1) coprimality, and bases <=10, 12`
   - **PR 说明**：附上 `REPORT.md` 摘要及本地 `verdict.json` 的 `accepted` 审计结果即可。
