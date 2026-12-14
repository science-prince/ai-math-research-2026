# 官方 PR 提交指南：`reductions/oeis-a357961.R1.H2.R1.H2.R1.lean`

## 1. 成果概览
- **题目编号**：`oeis-a357961`（#5）
- **归约文件**：`reductions/oeis-a357961.R1.H2.R1.H2.R1.lean`（承接 `reductions/oeis-a357961.R1.H2.R1.lean` 的开放叶节点 `H2`）
- **前置依赖**：需先合入 `reductions/oeis-a357961.R1.H2.R1.lean`（见配套压缩包 `oeis-a357961.R1.H2.R1_verified.zip`）。
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：
  1. 无条件证明满射/双射性（`a_surj`）、精确孔洞-逃逸守恒 `holes_card_eq_exit_card`（$|\text{Holes}(B)| = |\text{Exits}(B)| \le \lfloor\log_2 B\rfloor$）及严格下降步的充要刻画 `a_lt_self_iff_weight_le_holes`。
  2. 证明任意无界前向轨道必经严格局部极小点 $m \ge 4$ 且永不返回 $[1, m]$（`unbounded_descent_has_escaping_local_min`），按下降前驱汉明权重奇偶性拆分为两个独立子假设。

## 2. 提交前本地复核与 PR 步骤
1. 在包含 `reductions/oeis-a357961.R1.H2.R1.lean` 的仓库分支中复制本文件并运行：
   ```bash
   cp /path/to/reductions/oeis-a357961.R1.H2.R1.H2.R1.lean reductions/oeis-a357961.R1.H2.R1.H2.R1.lean
   tools/check.sh reductions/oeis-a357961.R1.H2.R1.H2.R1.lean
   ```
2. 确认 `"verdict": "accepted"` 后提交并向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request。
