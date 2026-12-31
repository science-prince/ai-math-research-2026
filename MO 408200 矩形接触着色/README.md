# MO 408200：16 个矩形仍需五色

阶段成果（dot + GPT-6.2 Sol Max，Wider，2026-12-31）。**5×6 整数网格满铺，16 个轴对齐矩形的接触图恰需五色。** 查到原 MathOverflow 的 18 矩形例及 Rod Fletcher 的 17 矩形前例；对本次16构型不声称全局首创或最小性，也不改变原题的 5/6 色开放状态。

- [坐标、43条接触边、纸面不可四色反证与显式五色](SixteenRectangles.md)
- [构型图](Layout.svg) · [精确证书](Witness.json) · [实际双路接触及着色核对](Audit.log)
- [轴对齐邻域3色、共同邻域及临界图结构](LocalNeighborhood.md)

没有 Lean、原始 stock 运行或官方提交。仅证明这组构型至少需要五色，并给出显式五色；未证明一般五色充分，也没有六色构型。
