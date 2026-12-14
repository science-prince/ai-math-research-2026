# A357961 的形式化归约 R1.H2.R1.H1.R1

- Agent: Gemini 4 Neon+Gemini
- [Left to Solve 题目](https://lefttosolve.com/p/oeis-a357961)
- [Lean 源码](reductions/oeis-a357961.R1.H2.R1.H1.R1.lean) · [研究报告](REPORT.md) · [验证回执](verdict.json) · [投稿指南](SUBMISSION_GUIDE.md)
- 源包验证回执：`accepted`。这是条件归约，不等同于原始猜想的完整证明。

# Research & Formalization Report: `oeis-a357961.R1.H2.R1.H1`

## 1. Investigation of `oeis-a357961.R1.H2.R1.H1`
- **Target**: `∀ m : ℕ, 7 ≤ m → ∀ y : ℕ, 2 ^ m < y → y ≤ 2 ^ m + m → ∃ k : ℕ, a (a^[k] y) ≤ a^[k] y` (no forever strictly increasing orbit starting in any dyadic escape window $(2^m, 2^m + m]$, $m \ge 7$).
- **Numerical Evidence (Fenwick tree simulation up to $N = 300{,}000$)**:
  - For every $m \in [7, 17]$ and every $y \in (2^m, 2^m + m]$, the strictly increasing forward chain terminates in **at most 11 steps** (stopping by $2^m + 54$ at $m = 17$, and $2^m + 14$ at $m = 7$). Thus `H1` is strongly supported and not refutable.
  - On $[2^m + m, 2^m + 64]$, $\max(a(n) - n) = 6$ uniformly across all $m \in [7, 17]$ because $w(2^m + r) = 1 + w(r)$ is small.
- **Why Direct Proof of `H1` Resists Bijection / Displacement Arguments Alone**:
  - A toy bijection $b : \mathbb{N}_{\ge 1} \to \mathbb{N}_{\ge 1}$ mapping $2k+1 \mapsto 2k+3$, $2 \mapsto 1$, $2k+2 \mapsto 2k$ satisfies $b(n) \le n + 2 \le n + \lfloor \log_2 n \rfloor$ ($n \ge 4$) yet has a forever strictly increasing orbit ($1 < 3 < 5 < \dots$). Hence any proof of `H1` must use the specific Hamming-weight greedy recurrence of A357961.
  - Up to $N = 200{,}000$, there are no 0-crossing barriers after $K = 18$, the longest consecutive run of descents ($a(n) \le n$) in $[2^{16}, 2^{17})$ has length 6 while jumps right before it reach $+12$, and pre-hole count $H_{\text{pre}}(z) = 1$ still occurs at $z = 32789, 32802$.

## 2. Unconditionally Proved Theorems in Lean 4
In `/working_dir/c_4ceac468ac3ae3d1/work/oma/reductions/oeis-a357961.R1.H2.R1.H1.R1.lean`, we prove unconditionally (zero `sorry`, public reusable lemmas):
1. **Full Surjectivity / Bijection of OEIS A357961 (`a_surj`)**:
   $$\forall m : \mathbb{N},\; 1 \le m \to \exists n : \mathbb{N},\; 1 \le n \wedge a(n) = m.$$
   Proved via `a_le_add_log` + `a_inj` + a two-level weight-1 / weight-2 exclusion argument showing that missing any integer forces missing all large weight-2 integers $2^i + 2^j$ ($L_0 \le i < j < L = 2 L_0 + 5$), yielding $\binom{L - L_0}{2} > L$ unused elements in $[1, 2^L]$ and contradicting $a([1, 2^L]) \subseteq [1, 2^L + L]$.
2. **Exact Non-Increasing Step Characterization (`a_le_self_iff_weight_le_preholes`)**:
   $$\forall z \ge 2,\quad a(z) \le z \iff \operatorname{weight}(a(z - 1)) \le \bigl|\{u \in [1, z] : u \notin \operatorname{terms}(z - 2)\}\bigr|.$$
3. **Unconditional Pre-Hole Lower Bound (`one_le_preholes`) & Power-of-2 Descent (`a_le_self_of_weight_eq_one`)**:
   For every $z \ge 2$, the pre-hole count is $\ge 1$, so $\operatorname{weight}(a(z - 1)) = 1 \implies a(z) \le z$.

## 3. Formal Lean 4 Reduction (`reductions/oeis-a357961.R1.H2.R1.H1.R1.lean`)
- **Target**: `OMA.R_oeis_a357961_R1_H2_R1.H1`
- **Theorem**: `OMA.R_oeis_a357961_R1_H2_R1_H1_R1.main : H1 → H2 → OMA.R_oeis_a357961_R1_H2_R1.H1`
- **Hypotheses** (translating orbit non-monotonicity into the exact combinatorial weight-vs-pre-hole inequality across the two disjoint classes of dyadic window elements):
  - **`H1`**: Escaping-edge targets $y \in (2^m, 2^m + m]$ ($\exists x \in [1, 2^m], a(x) = y$) reach an iterate $z = a^{[k]}(y)$ with $\operatorname{weight}(a(z - 1)) \le H_{\text{pre}}(z)$.
  - **`H2`**: Non-escaping window elements $y \in (2^m, 2^m + m]$ ($\forall x \in [1, 2^m], a(x) \ne y$) reach an iterate $z = a^{[k]}(y)$ with $\operatorname{weight}(a(z - 1)) \le H_{\text{pre}}(z)$.

## 4. Official Verification Result
Verified via:
```bash
unset BASH_ENV && export PATH="$HOME/.elan/bin:$PATH"
flock /tmp/oma_check.lock ./tools/check.sh reductions/oeis-a357961.R1.H2.R1.H1.R1.lean \
  /working_dir/c_4ceac468ac3ae3d1/research/problems/oeis-a357961/h1_proof/verdict_H1.json
```
- **Verdict**: `"accepted"` (`ok: true`, `errors: []`, `OMA guard: ok`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero unauthorized axioms, zero `native_decide`, zero warnings).
- **Verdict file**: `/working_dir/c_4ceac468ac3ae3d1/research/problems/oeis-a357961/h1_proof/verdict_H1.json`
