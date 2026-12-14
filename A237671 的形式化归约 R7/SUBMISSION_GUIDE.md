# OEIS A237671 独立根归约 `R7` 提交指南

## 1. 文件说明
- **提交文件路径**：`reductions/oeis-a237671.R7.lean`
- **对应目标问题**：`OMA.S_oeis_a237671.main`（OEIS A237671：任意进制 $B \ge 2$ 下排序加斐波那契数列最终周期性猜想）
- **验证状态**：已通过官方 `./tools/check.sh` 内核验证（`"verdict": "accepted"`，零 `sorry`、零 `native_decide`、零自定义公理、零警告，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）。

## 2. 核心数学贡献
本归约完全独立于 `R2` 与 `R3`（仅导入 `OMAStatements.S_oeis_a237671`），无条件证明了三组普适结构定理，并将主猜想归约至两个阈值后记录长度上界子目标：

1. **精确阈值前斐波那契定律**（`b_eq_fib_of_lt`）：对所有 $B \ge 2$ 及满足 $F_k < B$ 的下标 $k$，恒有 $b(B, k) = F_k$。
2. **精确斐波那契阈值二分与四步闭式符号律**：对每个 $B \ge 3$，取唯一阈值 $m \ge 4$ 使 $F_{m-1} < B \le F_m$：
   - **斐波那契进制无限族**（$B = F_m$）：在 $k = m$ 处精确坍缩为 $b(F_m, m) = 1$，且对所有 $m \ge 6$ 有精确闭式轨线 $b(F_m, m+1) = F_{m-1} + 1$、$b(F_m, m+2) = F_{m-1} + 2$、$b(F_m, m+3) = F_m + F_{m-3} + 3$。
   - **非斐波那契进制**（$F_{m-1} < B < F_m$）：阈值处仍保持 $b(B, m) = F_m$。
3. **普适记录长度首位为 `1` 与间隔律**（`record_leading_digit_one`）：对任意 $B \ge 3$、$L \ge 1$，凡发生严格新记录位数跃迁 $B^L \le b(B, k+2)$（而 $b(B, k), b(B, k+1) < B^L$），必同时满足：
   - 新记录项首位必为 `1`（$b(B, k+2) < 2 B^L$）且位数恰为 $L + 1$；
   - 不可能连续两步刷新记录（$b(B, k+3) < B^{L+1}$）；
   - 双亲之和不被 $B$ 整除、满足加强溢出界 $B^L + B^{L-1} \le b(B, k) + b(B, k+1)$，且双亲位数均恰为 $L$。
4. **小进制精确核内认证**：对 $2 \le B \le 8$（覆盖 $F_4=3, F_5=5, F_6=8$ 及非斐波那契进制 $4, 6, 7$）通过尾递归迭代在 Lean 内核中精确认证周期。
5. **归约子目标**：
   - `H1`：斐波那契进制族 $B = F_m$（$m \ge 7$）在 $k \ge m + 3$ 后的记录长度上界；
   - `H2`：非斐波那契进制 $B \ge 9$ 在 $k \ge m$ 后的记录长度上界。

## 3. 提交至 `lefttosolve2/open-math-agents` 的步骤
1. 将 `reductions/oeis-a237671.R7.lean` 放入仓库根目录的 `reductions/` 文件夹中（若主分支已有 `R7`，请顺延编号并同步修改文件内 `namespace OMA.R_oeis_a237671_R7`）。
2. 在仓库根目录运行本地复检：
   ```bash
   ./tools/check.sh reductions/oeis-a237671.R7.lean
   ```
   确认输出包含 `"verdict": "accepted"`。
3. 发起 Pull Request：
   - **建议标题**：`Add reduction oeis-a237671.R7: Fibonacci-threshold dichotomy, post-threshold symbolic law, and leading-digit record ceiling`
   - **PR 说明**：附上本文件第 2 节的数学摘要与 `verdict.json` 验证日志即可。
