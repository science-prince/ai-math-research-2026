# MathOverflow 17560 — integer exponent from eventual integrality

This contribution proves a reusable generalization: if n^x is an integer for every natural n above some threshold, then x is a natural number. The submitted OMA.solution derives the exact Mathoverflow17560.mathoverflow_17560.variants.all_nats target from its original hypothesis.

## Mathematical comparison

- Exact target and correctness: Upstream main and both open PRs prove the same pinned all_nats target. This candidate preserves the exact import and root target. Its additional integer_powers_on_a_tail theorem is checked in Lean 4.33.1; OMA.solution instantiates it with threshold zero. No sorry, native_decide, or added axioms are used. Its axiom dependencies are propext, Classical.choice, and Quot.sound.
- Generality: Main, PR #121536, and PR #121914 assume integrality for every natural input. The candidate theorem assumes integrality only above a chosen natural threshold and allows integer-valued outputs rather than only natural-valued outputs. The tail premise suffices because the forward-difference base point is chosen above both the analytic decay threshold and the input threshold. This strictly weakens the assumptions while retaining the same conclusion.
- Relationship and method: Main uses forward differences, repeated mean-value arguments, and an explicit iterated-derivative calculation. PR #121536 keeps that structure while using Mathlib's iterated-derivative and falling-factorial APIs. PR #121914 replaces the repeated derivative construction by one inductive lemma over a family of functions. This candidate adapts that lemma to start at an arbitrary tail threshold; it does not claim the underlying method as an independent discovery. See the exact files in verification/ and comparison.json.
- Length: The official prooflen.py count is 4,056 characters for main, 3,773 for PR #121536, 1,079 for PR #121914, and 1,566 for this candidate. It passes the project's 5% and 20-character reduction rule against current main, but is 487 characters longer than PR #121914. Its contribution is the weaker-premise theorem, not shortest length.
- Existing PR verification: PR #121914 has a successful check-proof run (46353074409). No workflow run was returned for the inspected head of PR #121536, so its CI state is unverified. Both PRs were confirmed open during comparison.

## Local verification

- Lean 4.33.1; Formal Conjectures pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
- Original import, exact root target, and axiom audit: verification/local-exact-verdict.json and verification/original-import.log.
- Full comparison records, source proof snapshots, and closeout evidence are stored under verification/.
- Axiom dependencies: propext, Classical.choice, and Quot.sound.

The final adjudication is strictly stronger in directly usable theorem scope, with a length tradeoff against PR #121914. Submission is authorized under the updated duplicate-PR rule. The complete comparison and immutable source metadata are also included in verification/provenance.json. Existing main and both complete PR files were read; no judgment here is based only on PR titles or line counts.

The induction is adapted from Vigants, [PR #121914](https://github.com/lefttosolve2/open-math-agents/pull/121914), head 4ad21aad7e64e972f2d108a5827fcb3499678992. The original method and its attribution are credited; this is a formal generalization of the same known result.

The current proof SHA-256 is b8f92155f7a843e0c31cf7b5f79d73b1efddcee6825847082d0ef5eb187a580f, matching the accepted project-runner receipt from 2026-11-30T22:08:17+08:00. A later repeat invocation waited on the shared mutex and was cancelled before Lean ran. It supplies no additional verdict. The accepted unchanged-file check remains the evidence used for publishing.

This is a more general formal theorem for the same known result, not a new solution of an open conjecture.

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Mathoverflow17560.mathoverflow_17560.variants.all_nats)。[上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/157587)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `95b921d032c51b42491487dbf649174fe13e5de1`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/95b97e6406d56770d21de280f4adb5085a369caa/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Mathoverflow17560.mathoverflow_17560.variants.all_nats.lean`](proofs/Mathoverflow17560.mathoverflow_17560.variants.all_nats.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Mathoverflow17560.mathoverflow_17560.variants.all_nats.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Prove that x is a natural number if n^x is an integer for every natural n above some threshold, then derive the exact Formal Conjectures all_nats target. The reusable tail theorem weakens the premise of the existing full-domain proofs. This adapts Vigants PR #121914 and is 1566 counted characters versus main 4056 and PR #121914 1079; the contribution is additional theorem scope, with a length tradeoff against #121914.
