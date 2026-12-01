# Erdős 151 中八顶点 Möbius 梯的二分化边界

八顶点 Möbius 梯是三角形自由图。任取二着色，至少有两条不同的单色边。删除一条边仍无法二分化；文中给出恰好删除两条边的二分化证书。因此，该图达到两条边的下界。证明范围是这个有限图。Erdős 151 主猜想及更一般的扩张分类仍待解决。

The triangle-free eight-vertex Möbius ladder requires exactly two edge deletions to become bipartite. The Lean certificate checks both the lower bound over all two-colourings and an explicit attaining pair. This is a finite result in the study of Erdős 151.

源码见 [EightVertexObstruction.lean](EightVertexObstruction.lean)。Lean 4.33.1 与 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` 的本机内核检查、公理审计和独立枚举分别见 [回执](verification/EightVertexObstruction.json)、[原始日志](verification/EightVertexObstruction.log)和[枚举结果](verification/eight-sanity.json)。在该版 Mathlib 环境下，将目录置于 `LEAN_PATH`，先用 `lake env lean -o EightVertexObstruction.olean EightVertexObstruction.lean` 构建模块，再用 `lake env lean verification/EightVertexObstructionAudit.lean` 复核公理。`lake env` 需要从具备上述依赖的 Lake 项目调用，并使用相应文件的路径。
