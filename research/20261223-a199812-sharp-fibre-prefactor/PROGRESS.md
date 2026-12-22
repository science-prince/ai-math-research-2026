# Progress: original #28, A199812 maximal multiplicity

- Canonical target rechecked 2026-12-22 UTC: an already Lean-accepted
  distinct-value theorem, not a maximal-fibre target. No duplicate.
- New complete paper theorem for the related maximal fibre:
  `M_n ~ (log 2)/(2n) * 4^n exp(-c_* n^(1/3))`.
  Every maximizing height plus one differs by `o(n^(1/6))` from
  `(2*pi^2*n/log 2)^(1/3)`. A pure tower matches the leading value.
  A bounded-height germ under a unary lift has the local exponential
  profile derived in PROOF.md, including a variable-germ subsequence
  argument and the zero-deficit edge case.
- Wider / GPT-6.2 Sol. Strict Lean exit 0 on 14 auxiliary audits and
  independent exact Python exit 0. Frozen for root reproduction.
- Personal follow-up to #351 suggested; no new official PR.
