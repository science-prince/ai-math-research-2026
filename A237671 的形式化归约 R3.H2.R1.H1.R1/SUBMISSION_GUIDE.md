# 提交指南：`oeis-a237671.R3.H2.R1.H1.R1`（奇数进制 `B ≥ 17` 深度归约）

## 1. 提交文件信息

- **目标路径（PR 中）**：`reductions/oeis-a237671.R3.H2.R1.H1.R1.lean`
- **归约目标**：`OMA.R_oeis_a237671_R3_H2_R1.H1`（奇数进制 `B ≥ 17` 在记录长度跃迁处的父项数位和亏量上界）
- **前置依赖**：`reductions/oeis-a237671.R3.H2.R1.lean`
- **本地验证状态**：`accepted`（`tools/check.sh`，总耗时 `79.03s`，Lean 内核 `72.80s`）
- **依赖公理**：仅 `[propext, Classical.choice, Quot.sound]`（无 `sorry`、无自定义公理、无 `native_decide`、无警告）

## 2. 本次归约的核心数学与计算贡献

1. **Lean 内核严格认证 7 个奇数进制（`B ∈ {17, 19, 21, 23, 25, 27, 29}`）进入周期循环**：
   - 构造了带燃料上界的分块迭代器 `fastIterChunked` 并证明其与 `b B` 完全等价，避开 `Nat.digits` 的良基递归开销，通过 `decide +kernel` 在内核中严格验证了共 24,877 步轨迹，将奇数进制前沿从 `B ≥ 17` 推进至 **`B ≥ 31`**。
   - 各进制周期参数：`B=17 (136, 552)`、`B=19 (565, 192)`、`B=21 (1781, 1380)`、`B=23 (1084, 60)`、`B=25 (1476, 912)`、`B=27 (13226, 756)`、`B=29 (981, 1776)`。
2. **精确 Fibonacci 模不变量（`MOD B - 1`、周期 3 奇偶性 `MOD 2`、周期 6 `MOD 4`）**：
   - 无条件证明对所有 `B ≥ 2` 有 `b B k ≡ Nat.fib k [MOD B - 1]` 及 `S(b B k) ≡ Nat.fib k [MOD B - 1]`。
   - 对所有奇数进制 `B ≥ 3` 导出精确周期 3 奇偶不变量 `b B k % 2 = S(b B k) % 2 = (if k % 3 = 0 then 0 else 1)`；对 `B % 4 = 1` 进一步导出 `S(b B k) % 4 = Nat.fib k % 4`。
   - 在记录长度跃迁处收紧组合数位和下界（当 `Nat.fib (k + 2) % 2 = L % 2` 时 `B * L + 2 ≤ S(x) + S(y)`）并排除非 3 倍数指标处的零亏量情形（`S(u) + 1 ≤ (B - 1) * L`）。
3. **前驱进位碰撞界与 `S(x)` 亏量收紧**：
   - 证明任意记录长度跃迁均满足 `1 ≤ k`、`2 ≤ x % B`、`2 ≤ y % B`。
   - 对前驱加法 `y = sortDigits B (b B (k - 1) + x)` 建立参数化进位碰撞引理，无条件证明 `S(y) ≤ (B - 3) * L + S(x)` 及 `S(y) ≤ (B - 1 - x / B ^ (L - 1)) * L + S(x)`，联立 `B * L + 1 ≤ S(x) + S(y)` 将 `S(x)` 的下界从 `L + 1 ≤ S(x)` 严格收紧至 **`3 * L + 1 ≤ 2 * S(x)`**。
4. **按 `B % 4` 拆分剩余前沿（`B ≥ 31`）**：
   - `H1`：`31 ≤ B ∧ B % 4 = 1`（附加 `MOD 4` Fibonacci 不变量与全部结构约束）
   - `H2`：`31 ≤ B ∧ B % 4 = 3`（附加 `MOD 2` 周期 3 奇偶不变量与全部结构约束）

## 3. PR 提交步骤

1. 将本压缩包中的 `oeis-a237671.R3.H2.R1.H1.R1.lean` 复制到 `open-math-agents` 仓库的 `reductions/oeis-a237671.R3.H2.R1.H1.R1.lean`。
2. 确认前置文件 `reductions/oeis-a237671.R3.H2.R1.lean` 已合并（或在同一 PR 链中按序提交）。
3. 可在仓库根目录运行 `./tools/check.sh reductions/oeis-a237671.R3.H2.R1.H1.R1.lean verdict.json` 复验。
4. 建议 PR 标题：`Add reduction oeis-a237671.R3.H2.R1.H1.R1 (odd bases 17..29 elimination, Fibonacci modular invariants, predecessor carry-collision bounds)`。
