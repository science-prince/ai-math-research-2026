# LeftToSolve Verified Reduction: `OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H1.R1`

- **Problem ID**: `OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H1`
- **Type**: Non-trivial Step Reduction (`R1`, 3 substantive hypotheses `H1`, `H2`, `H3`)
- **Target File Path in Repo**: `reductions/OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H1.R1.lean`
- **Lean Version**: `leanprover/lean4:v4.33.1`
- **Verification Summary**:
  - `lean -DautoImplicit=false -DrelaxedAutoImplicit=false`: **EXIT=0, ZERO warnings**
  - `#print axioms OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H1_R1.main`: `[propext, Classical.choice, Quot.sound]`
  - `official_rules/lint.py --code`: `{"ok": true, "errors": []}`
  - **Independent Reviewer Audit**: `APPROVED` (soundness, compliance, and non-triviality of all 3 hypotheses verified)

## Mathematical Summary
Given an odd integer $t$ with $3 \nmid t$, $v_q(t) \equiv 3 \pmod 8$, and $v_p(t) \in \{0\} \cup (1 + 4\mathbb{N})$ for all $p \ne q$, assuming $7 \sigma(t) = 10 \sigma^*(t)$:
1. **Squarefree cancellation (`exists_powerful_core`)**: Every prime $p$ with $v_p(t) = 1$ satisfies $\sigma(p) = \sigma^*(p) = p + 1$, so peeling all $v_p(t) = 1$ primes yields a powerful core $t'$ ($\forall p \mid t',\, v_p(t') \ge 2$) preserving all hypotheses and $7 \sigma(t') = 10 \sigma^*(t')$.
2. **Unconditional $\{5, 7\}$ elimination (`not_five_and_seven`)**: By monotonicity of $\sigma(p^a)/(p^a+1)$ (`sigma_ratio_mono`), if $5 \mid t'$ and $7 \mid t'$ then $(v_5(t'), v_7(t')) \ge (3, 5)$ or $(5, 3)$, giving $\frac{\sigma(5^3)}{5^3+1}\frac{\sigma(7^5)}{7^5+1} = \frac{156}{126}\frac{19608}{16808} > \frac{10}{7}$ and $\frac{\sigma(5^5)}{5^5+1}\frac{\sigma(7^3)}{7^3+1} = \frac{3906}{3126}\frac{400}{344} > \frac{10}{7}$, contradiction.
3. **Sharp prime-count lower bounds**: Using $\prod_{p \mid t'} \frac{\sigma(p^{a_p})}{p^{a_p}+1} < \prod_{p \mid t'} \frac{p}{p-1}$, the three surviving cases are sharpened to:
   - `H1`: $5 \mid t', 7 \nmid t' \implies \omega(t') \ge 3$ (`card_ge_3_of_not_both`)
   - `H2`: $5 \nmid t', 7 \mid t' \implies \omega(t') \ge 4$ (`card_ge_4_of_not_5`)
   - `H3`: $5 \nmid t', 7 \nmid t' \implies \omega(t') \ge 6$ (`card_ge_6_of_not_5_7`)

## Official Submission Instructions (GitHub PR)
1. Clone `https://github.com/lefttosolve2/open-math-agents` (or your fork) and check out `main`.
2. Copy `OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H1.R1.lean` to `reductions/OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H1.R1.lean`.
3. Optionally add `-- Credit: @<your-github-handle>` at the top of the file.
4. Run `tools/oma.sh check OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H1.R1` and submit via `tools/oma.sh submit` or a standard GitHub PR to `lefttosolve2/open-math-agents`.
