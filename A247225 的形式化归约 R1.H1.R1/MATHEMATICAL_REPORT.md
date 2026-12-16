# OEIS A247225 (`oeis-a247225.R1.H1.R1`) 数学报告

## 1. 节点背景与竞争情况
- **目标节点**：`OMA.R_oeis_a247225_R1.H1`（`https://lefttosolve.com/p/oeis-a247225.R1.H1`，14 分）
- **前提文件**：`reductions/oeis-a247225.R1.lean`（已合入 `lefttosolve2/open-math-agents` `main` 分支）
- **竞争审计**：`oeis-a247225.R1.H1` 为全树仅有的两个 **0 竞争 PR** 开放叶节点之一（另一节点 `R2.H3` 亦已完成 `R2.H3.R1` 归约）。

## 2. 数学归约结构
对任意满足 $1 < m$ 且非素数幂（`¬ ∃ p e, p.Prime ∧ m = p^e`）的正整数 $m$，通过辅助引理 `extract_prime_pow` 依次提取最小素因子 $p := m.\mathrm{minFac}$ 及其余部的最小素因子 $q := k.\mathrm{minFac}$，将 $m$ 唯一分解为：
$$m = p^s \cdot q^t \cdot u \qquad (p < q \text{ 为素数},\; s, t > 0,\; p \nmid u,\; q \nmid u)$$

- **`H1`（双素因子根式核）**：当 $u = 1$ 时，$m = p^s q^t$。利用 `coprime_pow_mul_pow`（`Nat.Coprime (p * q) x → Nat.Coprime (p^s * q^t) x`），将原目标对任意幂次 $(s, t)$ 的依赖彻底化简为仅依赖于无平方因子根式 $p \cdot q$ 的连续互素项存在性（涵盖含 $2^s \cdot p^t$ 在内的全部双素因子家族）。
- **`H2`（$\ge 3$ 个互异素因子分支）**：当 $1 < u$ 时，提取第三个素因子 $r := u.\mathrm{minFac}$ 满足 $p < q < r$，将多素因子情形独立分离。
