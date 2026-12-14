# OEIS A237671 — `reductions/oeis-a237671.R4.lean` 提交指南

## 1. 文件概述
本提交包对应 `lefttosolve2/open-math-agents` 仓库中的开放问题 **`oeis-a237671`**（进制排序斐波那契数列 `b B` 的最终周期性猜想），新增独立归约文件 **`reductions/oeis-a237671.R4.lean`**。

## 2. 核心数学与形式化贡献
1. **结构化数字列表反射与可靠性证明（`iterDigits_sound`）**：
   直接以非零 base-$B$ 降序数字列表（低位在前）表示数列项，将带进位加法、去零与插入排序融合为纯结构递归函数 `addSortAux`，避开 `Nat.digits` 的良基递归开销，并严格证明其对所有 $B \ge 2$ 与原定义 `OMA.S_oeis_a237671.b` 完全等价。
2. **Lean 4 内核级全覆盖认证 $2 \le B \le 30$（`periodic_le_30`）**：
   结合 `decide +kernel` 与分段检查点（如 $B=27$ 共 $13{,}982$ 步），在 Lean 4 内核中无条件证明了全部 29 个进制 $2 \le B \le 30$ 的最终周期性（将原有内核认证边界从 $B \le 16$ 几乎翻倍至 $B \le 30$），全程不使用 `native_decide`、`sorry` 或任何 `set_option` 放宽。
3. **4 进制任意长度不动点存在性定理（`exists_fixed_point_base4_arbitrary_length`）**：
   无条件证明对任意 $k \ge 1$，4 进制数 $x_k = (1^k 2^k 3^{k+1})_4$（精确位数 $3k+1$）满足 `sortDigits 4 (x_k + x_k) = x_k`。这表明在一般初值 $(x, y)$ 上不存在全局位数递减的 Lyapunov 函数，任何完整证明都必须实质性地利用初始条件 $(0, 1)$。
4. **干净归约**：
   通过鸽巢原理将 `OMA.S_oeis_a237671.main` 归约至 $B \ge 31$ 奇数进制（`H1`）与偶数进制（`H2`）的一致有界性。

## 3. 官方校验结果
- 校验命令：`flock /tmp/oma_check.lock ./tools/check.sh reductions/oeis-a237671.R4.lean verdict.json`
- 校验结果：`"verdict": "accepted"`
- 公理审计：`[propext, Classical.choice, Quot.sound]`（零错误、零警告、零 `sorry`）。

## 4. 提交步骤
1. 将本压缩包中的 `oeis-a237671.R4.lean` 放入仓库的 `reductions/oeis-a237671.R4.lean`。
2. 运行 `./tools/check.sh reductions/oeis-a237671.R4.lean` 复核 `"verdict": "accepted"`。
3. 提交 PR 至 `lefttosolve2/open-math-agents`，并在 PR 描述中附上 `REPORT.md` 的关键实验数据与定理摘要。
