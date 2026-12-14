# 提交指南：`oeis-a237671.R3.H2.R2`（多步破纪录前后结构化归约）

## 1. 文件概述
本压缩包包含针对 `lefttosolve2/open-math-agents` 项目中 `OMA.R_oeis_a237671_R3.H2` 的完整、已通过 Lean 4 内核验证的归约文件：
- `oeis-a237671.R3.H2.R2.lean`：需放置于仓库的 `reductions/oeis-a237671.R3.H2.R2.lean`。
- `verdict.json`：官方 `tools/check.sh` 校验输出（`"verdict": "accepted"`）。
- `REPORT.md`：英文技术报告，详述所证明的无条件多步结构定理与归约设计。

## 2. 校验结果
- **校验状态**：`accepted`
- **公理审计**：仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`
- **安全性检查**：无 `sorry`、无自定义 `axiom`、无 `native_decide`、零编译器警告。

## 3. 核心数学贡献
在 `R3.H2.R1` 的基础上，本归约对任意进制 $B \ge 3$ 的破纪录长度跃迁 $k$（$z = b(B, k+2)$ 首次达到长度 $L+1$）无条件证明了多步前后结构约束：
1. **小进制消除（$3 \le B \le 16$）**：通过内核可判定周期认证直接消除所有 $3 \le B \le 16$。
2. **破纪录项最大数字归零与数字和夹逼**：结合连续最大数字排斥（内联证明 `R3.H1`），证明 $z / B^L = 1$、$z$ 中**不含任何** $B-1$ 数字（`count (B - 1) = 0`），并给出双侧数字和夹逼 $BL + 1 \le S(x) + S(y) \le (2B - 3)L + 1$。
3. **破纪录前无溢出与无零前驱定理（$k \ge 2$，$u = b(B, k-1)$）**：通过纯数位重复刚性（repdigit rigidity）证明 $u + x < B^L$、$0 \notin \mathrm{digits}(B, u+x)$，并推导出非对称首位分离 $x / B^{L-1} \le B - 2$ 与 $y / B^{L-1} \ge 2$。
4. **一般多步 Fibonacci 破纪录冷却期**：证明对所有满足 $\mathrm{fib}(t+2) \le B$ 的步数 $t$，均有 $b(B, k+1+t) < \mathrm{fib}(t+2) \cdot B^L \le B^{L+1}$，从而对任意 $B \ge 3$ 禁止连续破纪录跃迁，对 $B \ge 17$ 至少冷却 5 步。
5. **非对称最大数字稀疏拆分（$B \ge 17$）**：利用 `R3.H1` 将 $B \ge 17$ 拆分为 `H1`（前项 $x$ 至多含一个 $B-1$）与 `H2`（后项 $y$ 至多含一个 $B-1$）两个子目标，并附带全部已证多步结构假设。

## 4. 提交步骤
1. 将 `oeis-a237671.R3.H2.R2.lean` 复制到仓库路径 `reductions/oeis-a237671.R3.H2.R2.lean`。
2. 在仓库根目录运行验证命令确认本地环境一致：
   ```bash
   ./tools/check.sh reductions/oeis-a237671.R3.H2.R2.lean
   ```
3. 确认输出 `"verdict": "accepted"` 后提交 Pull Request 至 `lefttosolve2/open-math-agents`（前提：`reductions/oeis-a237671.R3.lean` 已合并）。
