# 数学说明

令 `a₀ = 0`、`a₁ = 1`。构造第 `k + 2` 项时，选择使此前数对计数严格小于 `n` 的最小自然数 `n`。有限计数

```lean
pairCount a m n
```

统计满足 `0 ≤ i ≤ j ≤ m`、`1 ≤ j`、`a i + a j ≤ n` 的数对。固定版本的上游定义 `solutionCount x = pairCount rosen x x`。本仓库证明对所有自然数 `x`，`x ≤ solutionCount x`。

## 证明

固定 `x`，反设 `pairCount rosen x x < x`。构造中每一阶段保留之前已经确定的项；当索引上界扩大时，已有合法数对仍然合法。因此，在构造索引 `j ≤ x` 的项时，阶段性的数对计数在 `x` 处也小于 `x`。

对 `j ≥ 2`，上述事实说明 `x` 属于构造下一项时取最小值的集合，所以 `rosen j ≤ x`。对 `j = 1`，该结论由 `rosen 1 = 1` 直接得到。

现在，每个 `j ∈ Finset.Icc 1 x` 对应数对 `(0, j)`。因为 `rosen 0 = 0` 且 `rosen j ≤ x`，这些数对全部被 `pairCount rosen x x` 计入。映射 `j ↦ (0, j)` 是单射，而 `Finset.Icc 1 x` 的基数为 `x`，故计数至少为 `x`，与反设矛盾。

自然数 `x = 0` 时，上述区间为空，基数比较仍然成立。

## Lean 引理

| 引理 | 作用 |
| --- | --- |
| `OMA.rosenAux_succ_of_ne` | 新阶段在非新索引处保持原值 |
| `OMA.rosenAux_stable` | 已确定的项与最终序列相同 |
| `OMA.rosen_add_two` | 展开下一项的最小值定义 |
| `OMA.pairCount_le` | 扩大索引范围、复制原值时计数不减 |
| `OMA.le_pairCount` | 从 `j ↦ (0, j)` 的单射得到下界；本次简化的位置 |
| `OMA.solution` | 组合以上引理，证明完整目标 |

原证明及前人的简化贡献见 [PROVENANCE.md](PROVENANCE.md)。
