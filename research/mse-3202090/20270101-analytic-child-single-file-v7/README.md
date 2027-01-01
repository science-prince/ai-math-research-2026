# Analytic child: one locally verified, Mathlib-only Lean source file

The analytical child of the conditional reduction [official PR #429511](https://github.com/lefttosolve2/open-math-agents/pull/429511) has a standalone local packaging result. It is **not** an official stock verdict or an official child solution submission. The official verdict archived at `f8ebc3c9d00679d672b5f5732ebca53c0b631c95` belongs to the parent conditional reduction only.

In [the exact single source file](AnalyticBoundMathlibOnlyV7.lean), 49 previously checked local mathematical modules are combined while importing only six Mathlib modules. The conclusion is the exact analytic child:

```lean
∀ p q m : ℕ, p.Prime → q.Prime → Odd q → q < p → 14 ≤ m → m % 2 = 0 →
  p ^ 3 = q ^ m + (p - q) → q < 205379000
```

Source 738,283 bytes, SHA-256 `fa6fa56937a05747e9daa5af5b59f000bcfbd4037cdebf9f5e9a178960855ee4`. The unmodified original code linter accepted the source as code; real pinned Lean compiled it with EXIT0 in 239.053 s. A separately compiled `AnalyticV7TypedReceipt` explicitly restated the full type and audited `OMA.solution` and the independent alias; EXIT0 in 25.3907 s and only `propext, Classical.choice, Quot.sound` in both declarations. The source's several warnings are kept in its actual log. The full umbrella Mathlib import check and individual official child stock check are distinct and are not part of this evidence.

Elaboration work made core typeclasses and norms explicit, restricted a local numeral instance to fields and numerals at least two, and normalized both sides of the two small phase induction arguments. The separate Mathlib audit of those phase identities is included. No trusted checker was adjusted. The whole exact parent leaf has its independent earlier Lean proof at `f9fad3eef3a51706474f04a85a2d43ecc613a7f4`.
