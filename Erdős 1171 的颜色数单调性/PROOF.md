# 颜色数单调性：中文证明

令 $\alpha=\omega_1^2$、$\beta=\omega_1\cdot\omega$，且 $j\le k$。
假设任意 $(k+1)$ 色的点对染色都满足以下结论之一：

- 颜色 0 的单色点集，其序型为 $\beta$；
- 某个非零颜色的三点单色团。

我们证明任意 $(j+1)$ 色染色也满足这个结论。

## 1. 嵌入颜色

把颜色 $0,\ldots,j$ 保值嵌入 $0,\ldots,k$。Lean 使用
`Fin.castLE (Nat.succ_le_succ hjk)`，其中 `hjk : j ≤ k`。
得到一份 $(k+1)$ 色染色，所有新增的颜色都没有被使用。

## 2. 应用已假设的结论

若得到颜色 0 的点集，原染色中同一集合仍是颜色 0，序型也不变。

若得到非零颜色的三点团，该颜色必须是原有颜色。如果是一个未使用的颜色，
团内任意两个不同顶点的点对却要求具有它，矛盾。形式化代码据此推出该点集
是 subsingleton，其基数至多 1，与基数 3 矛盾。因此原染色也有非零三点单色团。

## 3. 处理独立 universe

原 Lean 声明允许假设和结论处在不同的 universe。`OMA.transfer` 先从提升后的
序型等式取得两份 $\omega_1^2$ 的序同构，然后沿同构映射点集。
这一映射保持着色、提升后的序型和基数，恢复结论所在 universe 的对应目标。

最终定理为：

```lean
theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k :=
  fun h k => transfer (fewer h k)
```

## 4. 精简与验收

在既有证明上，颜色嵌入的界直接来自 `Nat.succ_le_succ`；
序同构直接由 `Ordinal.lift_type_eq` 给出的 `Nonempty` 见证构造，省去中间声明。
计数字符从 1905 减到 1791，满足至少 5% 和至少 20 字符的替换门槛。

官方验收于 2026-11-29 17:57:35（Asia/Shanghai）完成。
`verdict` 为 `accepted`，传递公理仅为 `propext`、`Classical.choice`、`Quot.sound`。
这是已有单调性引理的短证明贡献；它保留了假设中的 $(k+1)$ 色版本条件。
