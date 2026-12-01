# Busy Beaver Finite Indexing

**ID:** `BusyBeaver.sanity_check` · **Contribution:** shorter proof of an existing result

## Proof (English)

For a nonzero number `n` of states, the original statement says that the Busy Beaver maximum running time can be computed using only machines with symbols indexed by `Fin 2` and states by `Fin n`. This is not the statement `BusyBeaver.BB_1`.

1. A halting machine on the finite index types has a natural halting time: a witness that it halts by `k` bounds its extended-natural halting time by `(k : ℕ∞)`. The machine itself therefore supplies an original `Candidate n` with that time.
2. Conversely, relabel an arbitrary candidate's alphabet and state type by equivalences to the two `Fin` types. Each equivalence is adjusted to preserve the default element, so the blank tape and initial state correspond. The configuration map commutes with one transition, including the stopping case. Induction on the number of steps then shows that the relabeled run is the option-map of the original run. Mapping an option does not change whether it is `none`; thus both the halting predicate and the exact halting time are preserved.
3. There are finitely many transition tables on the finite index types. The two sets of halting times therefore agree after embedding the bounded natural set into `ℕ∞`, where taking the supremum commutes with that embedding.

The replacement uses direct induction on `multiStep` instead of building a semiconjugacy and unpacking its iterates. It also obtains the natural time directly from the finite upper bound and transports `IsHalting` and `haltingNumber` with the same `HaltsAfter` equivalence.

## 证明（中文）

对任意非零状态数 `n`，原命题断言忙碌海狸最大运行步数只需考察符号以 `Fin 2`、状态以 `Fin n` 编号的机器。这不是求值命题 `BusyBeaver.BB_1`。

1. 若有限编号的机器在 `k` 步内停机，则其扩展自然数停机步数不超过 `(k : ℕ∞)`，因而来自某个自然数。这台机器本身即可构造同一停机步数的 `Candidate n`。
2. 反过来，用保默认元素的双射给任意候选机器的字母表和状态重新编号，于是空白符和初始状态都被保留。验证配置映射与单步转移可交换（包括停机），再对步数归纳：新机器的运行结果恰是对旧结果做 `Option.map`。`Option.map` 保持并反映 `none`，故两台机器的停机谓词与最小停机步数相同。
3. 有限编号下的转移表只有有限种。两侧停机步数集合经自然数嵌入 `ℕ∞` 后相同，且自然数侧有界，故可把嵌入移过上确界。

本稿以 `multiStep` 的直接归纳替代半共轭与迭代展开；用有限上界直接提取自然数停机步数，并统一用 `HaltsAfter` 等价传递停机性质和停机步数。它只缩短已有 Lean 证明，不给出新的忙碌海狸数值。

## Sources and attribution / 来源与署名

- [Left to Solve problem](https://lefttosolve.com/p/BusyBeaver.sanity_check) and [pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/BusyBeaver.lean#L63-L70).
- Original proof: [Ian Qvist (`@Genbox`)](https://github.com/lefttosolve2/open-math-agents/commit/9f8efe2783c121e847d67ac04a81bd1ba5aa1c54). Earlier shortenings: [`@MMexicann`](https://github.com/lefttosolve2/open-math-agents/commit/36a989d0b352bbb3ad5f7885029f8bb5a0138198) and [`@thatoneguy006`](https://github.com/lefttosolve2/open-math-agents/commit/058d89208a7830fa1b6360c98ff1eca027c8ef4b).
- [Compared upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/f54da6598e81aeda25b926a57f7863dffd77d48b/proofs/BusyBeaver.sanity_check.lean); proof license: [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification / 核验

- Upstream `prooflen.py` (comments and whitespace excluded): **2539 → 2293** characters, **246** fewer (**9.69%**).
- Local original-import, root-target, and kernel-axiom check: no verdict at the time of filing.
- [Official PR #92879](https://github.com/lefttosolve2/open-math-agents/pull/92879) was filed under coordinator approval for the exact proof digest, in `official-check-first` mode. Head: `3e88fe03efc19c2b30397a2b1dfd76a8be95e0b0`. [Official `check-proof`](https://github.com/lefttosolve2/open-math-agents/actions/runs/46266845871): `queued` as of 2026-11-29 21:21:45 +08:00; PR creation is not a proof acceptance.

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/BusyBeaver.sanity_check) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/92879)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `9105697bd3bd8f2f4ca1425006b15c49a8016429`。
- 站方 [check-proof](https://github.com/lefttosolve2/open-math-agents/actions/runs/46266845871) 已接受此提交，公理：Classical.choice、Quot.sound、propext。审核通过不等同于合并。 核验详情见 [`verification/official-exact-verdict.json`](verification/official-exact-verdict.json)。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/a036576a377614ec2992a376bfc5e29ce8abf088/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/BusyBeaver.sanity_check.lean`](proofs/BusyBeaver.sanity_check.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/BusyBeaver.sanity_check.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Shortens the finite relabelling proof by inducting directly on runs and simplifying the finite halting-time transport.
