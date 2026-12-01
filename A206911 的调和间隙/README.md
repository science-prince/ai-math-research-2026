# A206911：调和部分和排名的相邻差只取 2 或 3

**2026-12-01 发布更新。** 调和排名间隙的 1683 字符短证。 已提交至[上游 PR #170672](https://github.com/lefttosolve2/open-math-agents/pull/170672)，待官方验收。

## 原题与之前的证明

[OEIS A206911](https://oeis.org/A206911) 记录调和级数部分和与 $\log(1+k)$ 合并排序时的排名。[Formal Conjectures 的定义](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/206911.lean) 采用 $a(n)=n+\lfloor e^{H_n}-1\rfloor$（Lean 中对取整结果取 `Int.toNat`）。精确目标 [`OeisA206911.conjecture_1`](https://lefttosolve.com/p/OeisA206911.conjecture_1) 只要求对每个 $n\ge 1$，$a(n+1)-a(n)$ 属于 $\{2,3\}$。

[Genbox（#10）](https://github.com/lefttosolve2/open-math-agents/pull/10) 提交了首解；对照的 [joshuadc11 短证（#13176）](https://github.com/lefttosolve2/open-math-agents/pull/13176) 通过归纳建立 $e^{H_n}\le 2n$，并用高次幂比较核验归纳起点。

## 改进与数学原理

令 $E_n=e^{H_n}$。利用 Mathlib 已证明的 $H_n-\log n$ 在正下标上递减，新证明直接得到 $E_n/n$ 不增。由 Formal Conjectures 已核验的 $a(5)=13$ 可读出 $\lfloor E_5-1\rfloor=8$，故 $E_5<10$。于是对 $n\ge5$ 有 $E_n/n\le2$，且 $E_{n+1}\le(n+1)E_n/n\le E_n+2$。这替代了从头构造的归纳和高次幂比较。

下界利用 $E_n\ge n+1$（由 $H_n\ge\log(n+1)$）以及 $e^t\ge1+t$；代入 $t=1/(n+1)$ 得 $E_{n+1}\ge E_n+1$。取整后的增量为 1 或 2，加上下标本身的增量 1 即得结论。$1\le n<5$ 用 Formal Conjectures 中的精确小值处理，不依赖浮点计算。

## 验证与许可

提交文件为 [`proofs/OeisA206911.conjecture_1.lean`](proofs/OeisA206911.conjecture_1.lean)。使用原 import 和精确的 `type_of%`，保留原命题的下标范围；字符计数采用 `tools/prooflen.py`。`verification/` 保存原 import 编译、根命名空间 guard、公理审计和投稿状态，不把本地验证当作站方审核。

这是已有结果的短证明，不是新解。Lean 文件依 [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0) 发布，保留已有作者署名；其余来源见 [上游 NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE)。

### 本地检查与投稿状态

- 对照[核对时的上游 main](https://github.com/lefttosolve2/open-math-agents/blob/8b65c2b2e1ed9f96906929c4b43e00bf711b055f/proofs/OeisA206911.conjecture_1.lean)：2139 → 1683 个有效字符，减少 456 个（21.32%）。
- [本地验证回执](verification/local-exact-verdict.json)：Lean 4.33.1 原 import、精确 `_root_` guard 与公理审计通过；仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
- 发布工具在创建 PR 前检测到 [MMexicann 的同题开放 PR #96859](https://github.com/lefttosolve2/open-math-agents/pull/96859)，它修改同一个 Lean 文件但不是本稿。当时未创建本题的 WZMStudio PR；参见[发布阻塞记录](verification/submission-blocked.json)。如改为可投稿，应重新比较最新 main 的字符门槛。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/OeisA206911.conjecture_1)。本稿最初在个人研究库存档；已有[其他作者的同题 PR](https://github.com/lefttosolve2/open-math-agents/pull/96859)，当时未在 Left to Solve 开 PR。下述 Lean 检查是本地证据。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `8502789e36e9e9e1294e4e7fe8f9c30f9bd333ae`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/8b65c2b2e1ed9f96906929c4b43e00bf711b055f/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/OeisA206911.conjecture_1.lean`](proofs/OeisA206911.conjecture_1.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/OeisA206911.conjecture_1.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Bound the upper gap through the monotonicity of exp(H_n)/n and recover the starting bound at n=5 from the existing exact sequence term, replacing the custom induction and power comparison.
