# 官方 PR 提交指南：`reductions/oeis-a397501.R1.H2.R1.H2.R1.H2.R1.lean`

## 1. 成果概览
- **题目编号**：`oeis-a397501`（#4）
- **归约文件**：`reductions/oeis-a397501.R1.H2.R1.H2.R1.H2.R1.lean`（基于官方已合入的 `reductions/oeis-a397501.R1.H2.R1.H2.R1.lean` 开放叶节点 `H2`）
- **验证状态**：官方 `tools/check.sh` 验证通过（`verdict: "accepted"`，`OMA guard: ok`，0 warning），仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无自定义 `axiom`、无 `native_decide`。
- **核心数学内容**：
  1. **镜像对分解与平衡态完全消除**：证明 `weight n T_2 = weight n T_0` 与 `2 * weight n T_AA + weight n S_A = 2 * weight n T_BB + weight n S_B`，直接消除全部平衡态 `weight n T_AA = weight n T_BB`。
  2. **两族全新联合数位投影消除**：推广至任意奇素数幂 $\ell^c$ 消除 $<10{,}000$ 内 97 个新合数行（含 $n = 221$），并无条件消除父叶最小幸存行 $n = 35$。
  3. **非对称未匹配对拆分**：将剩余非对称情形拆分为单侧未匹配（`H1`: `S_B = ∅`）与双侧非对称未匹配（`H2`）。

## 2. 提交前本地复核与 PR 步骤
```bash
cp /path/to/reductions/oeis-a397501.R1.H2.R1.H2.R1.H2.R1.lean reductions/oeis-a397501.R1.H2.R1.H2.R1.H2.R1.lean
tools/check.sh reductions/oeis-a397501.R1.H2.R1.H2.R1.H2.R1.lean
```
确认输出 `"verdict": "accepted"` 后提交并向 `lefttosolve2/open-math-agents` 的 `main` 分支发起 Pull Request。
