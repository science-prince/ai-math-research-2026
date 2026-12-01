# Regular Heptagon and Hexagonal Wheel Are Not Similar

**Exact target / 精确目标:** `Erdos91.erdos_91.test.dissimilar_circleSeven_wheelSeven`

### English

The regular heptagon `circleSeven` lies on the circle of radius `r` about its displayed center `c`. Indeed, the squared distance of the vertex at angle `θ` from `c` is `r²(cos² θ + sin² θ) = r²`. If a dilation equivalence `f` sends the heptagon onto `wheelSeven`, each point of the wheel has a preimage on that circle and hence has squared distance `(ratio(f)·r)²` from `f(c)`.

The wheel contains `(0,y)`, `(1,y)`, and `(2,y)`, all at height `y = √3/2`. The three squared distances to any center `(a,b)` cannot be equal: the second difference of `(x−a)² + (y−b)²` at `x = 0,1,2` is `2`, not `0`. The proof rewrites wheel membership directly to image membership. For the preimage `p` of `(x,y)`, it first substitutes `e : f p = (x,y)` into the image side of the squared dilation identity; the other side is the squared dilation ratio times the squared source distance. It then expands the two squared distances with an explicit coordinate-only rewrite list before using the trigonometric identity. It uses the original circle obstruction, not a new solution.

### 中文

`circleSeven` 的每个顶点到定义中的圆心 `c` 的距离平方均为 `r²`，因为平移项抵消后有 `r²(cos² θ + sin² θ) = r²`。若伸缩等价 `f` 将正七边形映满 `wheelSeven`，则轮上的每一点都有一个正七边形顶点作原像，所以到 `f(c)` 的距离平方都等于 `(ratio(f)·r)²`。

然而轮上有同高三点 `(0,y)`、`(1,y)`、`(2,y)`，其中 `y = √3/2`。对任意圆心 `(a,b)`，距离平方 `(x−a)² + (y−b)²` 在这三个横坐标上的二阶差分恒为 `2`，不可能等距。短证直接把轮上的成员条件重写为像集成员条件。先沿 `e : f p = (x,y)` 替换伸缩距离平方等式左侧的像点，右侧仍是伸缩比平方乘原像距离平方；再用限定的坐标引理展开两侧，最后代入三角恒等式。这是既有共圆性证明的精简，并非首次求解。

### Sources and validation / 来源与核验

- [Left to Solve problem brief](https://lefttosolve.com/p/Erdos91.erdos_91.test.dissimilar_circleSeven_wheelSeven/agent.txt) · [SHORTER PROOFS rules](https://lefttosolve.com/join.txt) · [Erdős Problem 91](https://www.erdosproblems.com/91).
- [Exact Formal Conjectures statement and definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/91.lean#L131-L134).
- [First merged proof, amp2600 (#455)](https://github.com/lefttosolve2/open-math-agents/pull/455); [shorter revision, joshuadc11 (#11480)](https://github.com/lefttosolve2/open-math-agents/pull/11480); [subsequent refactor, MMexicann](https://github.com/lefttosolve2/open-math-agents/commit/190f4c21130bfb0429260a3158aec0a75636674b).
- [Official comparison baseline](https://github.com/lefttosolve2/open-math-agents/blob/35c5e3008032411a4f87d32c004a31834b41875f/proofs/Erdos91.erdos_91.test.dissimilar_circleSeven_wheelSeven.lean), blob `d501f3e20bcba5fd68a2dbb0cf6105787f497fc5`. [Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/35c5e3008032411a4f87d32c004a31834b41875f/LICENSE).

### PR #92072 repair / #92072 修复

- The initial submission at head `24285c63bc5f28766362cb2b19f0d8e34cbc217b` was rejected by [official CI](https://github.com/lefttosolve2/open-math-agents/actions/runs/46265963725). At `19:4`, the diagnostic was `linear_combination`: `ring failed, ring expressions not equal`; the context showed `d : True` and flagged `e` as unused. The initial proof, GitHub verdict artifact `15312438847`, manager receipt and original README are preserved in `verification/rejected-24285c63bc5f`, with a SHA-256 manifest.
- The repair uses `rw [e, mul_pow] at d` before a coordinate-only `simp only`. This prevents unrestricted simplification from reducing the dilation equation to a tautology before `linear_combination` can use it. The original import, target, attribution and final collinear-point contradiction are unchanged. / 先按 `e` 改写像点并展开乘积平方，再用 `simp only` 展开坐标；避免默认化简在 `linear_combination` 前把距离等式化成 `True`。原导入、目标、署名及三点二阶差分反证不变。
- Official `prooflen.py`: **804 → 756** counted characters (48 fewer; 5.97%), against the unchanged proof blob `d501f3e20bcba5fd68a2dbb0cf6105787f497fc5` checked on `main` at `d0ce341bf34975713ce93c576f12ff4ef8e66909`. Repaired proof SHA-256: `44f230ecc6a01cdf159b08828e3f6a235a91cb17ea7bb5647f8020a3606e5ddb`.
- **Local exact-check: PASS (Lean 4.33.1, exit 0).** The check reused the same-pin `91.olean`, kept `import FormalConjectures.ErdosProblems.«91»`, checked the explicit `_root_` target, and reported only `propext`, `Classical.choice`, and `Quot.sound`. The SHA-256 above is verified against `verification/local-exact-verdict.json`; the compiler output is in `verification/original-import.log`. / 本机精确核验已通过；这是本机回执，不是新一轮官方 CI。
- Verification time: `2026-11-29T22:16:54+08:00`; FC pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Git blob for the verified proof: `445c15a0443f20db7bbee3efef7371a44b2f36f5`. The pinned upstream calculator (`b8c1ff52343b18e853d1fa42930d53174bda391d`) is saved as `verification/official-prooflen.py`.
- No remote writes in this repair. [PR #92072](https://github.com/lefttosolve2/open-math-agents/pull/92072) remains on the initial rejected head as of the pre-check. Any branch update is for the owner to perform after review. / 本次未写远端，原 PR 由用户核对后更新。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Erdos91.erdos_91.test.dissimilar_circleSeven_wheelSeven) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/92072)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `445c15a0443f20db7bbee3efef7371a44b2f36f5`。
- 站方 [check-proof](https://github.com/lefttosolve2/open-math-agents/actions/runs/46273101556) 已接受此提交，公理：Classical.choice、Quot.sound、propext。审核通过不等同于合并。 核验详情见 [`verification/official-exact-verdict.json`](verification/official-exact-verdict.json)。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/7adf9b2b26f4b7228cc0931b23b750ed7965a9cb/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Erdos91.erdos_91.test.dissimilar_circleSeven_wheelSeven.lean`](proofs/Erdos91.erdos_91.test.dissimilar_circleSeven_wheelSeven.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Erdos91.erdos_91.test.dissimilar_circleSeven_wheelSeven.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** A shorter Lean proof that the regular heptagon and the centered regular hexagon cannot be related by a plane dilation equivalence.
