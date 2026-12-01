# 一状态忙海狸：BB(1) = 1

**Left to Solve ID：** `BusyBeaver.BB_1` · **贡献类型：**既有结果的实质短证明，不是开放问题的新解。

## 原题与以前的证明

- [题页](https://lefttosolve.com/p/BusyBeaver.BB_1) · [题目 brief](https://lefttosolve.com/p/BusyBeaver.BB_1/agent.txt) · [固定版本的 Lean 原题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/BusyBeaver.lean#L74)（`BusyBeaver.BB_1`）。
- [比较基线](https://github.com/lefttosolve2/open-math-agents/blob/476ce4c3e9d4425445db9d3b2302a7358f6ddc3b/proofs/BusyBeaver.BB_1.lean)：[MMexicann，#35665](https://github.com/lefttosolve2/open-math-agents/pull/35665)；更早有 [eitanteperman，#241](https://github.com/lefttosolve2/open-math-agents/pull/241) 和 [Abubakar2105，#14286](https://github.com/lefttosolve2/open-math-agents/pull/14286)。
- [Lean 证明](proofs/BusyBeaver.BB_1.lean)保留原 imports 和 `type_of%` 目标；本地的基线快照、brief 及公开 PR 记录在 `verification/`。

## 数学方法

在原题的步数约定下，`BB 1` 是空白带上所有二符号、一状态、会停机的机器的最大停机步数。令唯一的工作状态为默认状态。读到空白时，机器若没有指令或指令指定停机，至多一步即停。否则它总回到同一个状态并向同一方向移动；因为从不回头，下一格始终是空白。对步数归纳可证执行一直不退出，与候选机器确实会停机矛盾。让首条指令指定停机，则能达到一步。

**相对基线的变化：**保留空白带归纳，但用 `Candidate.M_isHalting` 直接取停机时刻反驳持续运行，不再先证明 `haltingNumber = ⊤` 再排除等于有限值。前两个终止分支共用一个 `sInf_le` 上界。
## 验证与复现

- 站方 `tools/prooflen.py` 的有效字符数（排除注释和空白）见 [meta.json](meta.json) 与 [prooflen.txt](verification/prooflen.txt)。
- 当前状态：已通过静态 lint 与长度门；最终稿的原 import、根命名空间校验和内核公理核验尚无通过回执。早期编译诊断保存在 `verification/attempts/`，不视为站方判决。
- Lean 4.33.1；Formal Conjectures 固定为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib 固定为 `0df444a360eaa60ab8c11dca51a86af692955474`。
也可按 [Left to Solve 的独立验证说明](https://github.com/lefttosolve2/open-math-agents/blob/476ce4c3e9d4425445db9d3b2302a7358f6ddc3b/VERIFY.md)，在独立环境中使用官方 `tools/check.sh` 检查单文件。根命名空间校验行与 `#print axioms` 只附于本地核验副本，不混入站方投稿文件。

## 许可

改写证明使用 Apache License 2.0，保留先前证明归属；见 [LICENSE](LICENSE) 与 [NOTICE](NOTICE)。Formal Conjectures 中的 Lean 原题归 The Formal Conjectures Authors 所有（Apache-2.0）。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/BusyBeaver.BB_1) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/98704)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `14927cd4859b7574e436adc07f91c948c4932a63`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/179a58a7582f71bd5e1001af1ebdd874be46347f/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/BusyBeaver.BB_1.lean`](proofs/BusyBeaver.BB_1.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/BusyBeaver.BB_1.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Use the known halting witness of an admissible candidate directly to rule out a perpetually blank reading direction. The two remaining transitions share a single halting-time bound rather than treating the infinite halting number separately.
