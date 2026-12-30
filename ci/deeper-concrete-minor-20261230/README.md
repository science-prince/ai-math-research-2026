# Final import-hoist-only correction to the shared-minor run

The new theorem source is byte-identical to the candidate in failed run
[#682/job50](https://app.circleci.com/workflow/0a1be1e5-44d2-4a00-a9ea-958421b88756/job/fd86c7a0-64c6-4f95-90eb-ac999ddc8c66),
commit e3f87a3352ad134a31ca0202b71fb1735b76157f. The original failed log
and source remain untouched. New assembled bytes preserve original
import order and all non-import bytes, with the standard Lean
`Lean.Elab.Tactic.Grind` import moved to the header. The aggregate uses
pinned standard Lean, not solely Init. The new recorded SHA-256 is
`484473f0f0da3a9516fcea751a4da4c9a477c2f879b1e6b1550fc3716cf3188d`.
The exact ConcreteRoots and ConcreteTaylor input sources, theorem
statements, archive commit, dependency pins, and timing limits are unchanged.
This is a single isolated free verification attempt, not stock.
