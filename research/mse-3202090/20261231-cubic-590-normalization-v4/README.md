# Cubic 590 NormalizedBudget V4: locally bounded repair, no new CI

The original #762 failure is immutable at `b0f9863df53065e6fbedeef71eff21395ea36c53`; its original concrete source, complete raw error stream and accepted prerequisite ledger remain unchanged. This V4 keeps all 21 original declaration headers (including private auxiliaries), all four imports, all seven existing named audits, and all numerical constants unchanged. It adds only a private row-rational sublemma. The previously accepted B1 TangentPotential V2 source remains exactly SHA-256 `e9f41b5a905d26bede4149d9c86d3835f6e28f4bbe093c5a1f49d396438f9ab6`.

| Actual prior diagnostic | Root change |
|---|---|
| L53: Fin numeral terms differ after rewriting | `rowUpper_endpoint_repr` proves exact named endpoints in Rat first via explicit `Fin.ext`; the real layer casts this completed equality. |
| L61, L62, L63: invalid calc/mismatched implicit add target, and dependent final equality | State the debt inequality explicitly, use `add_le_add (le_refl _) hdebt` with the common term fixed, then a fully specified calc and final equality. |
| L166: no progress from `convert`/`ring` | Replace with typed multiplication identity and pinned `div_mul_cancel₀`, then the precomputed monotonicity `east`. |
| L195: grouping the product is not defeq | Cast under explicitly written grouping matching the Int theorem, then use `mul_assoc` to replace the local product definition. |
| L210, L222: inferred divided term and wrong factor orientation | Type the divided result; use pinned `le_div_iff₀'`, which expects coefficient-times-value, exactly the supplied hypotheses. |

The local fixture with five exact audits uses the same actual `Cubic590Numeric` and `Cubic590DiscreteTangentRows` bodies for the rational row result plus four generic ordered-field obligations. All five local audits are standard or axiom-free and stock Lean 4.33.1 exited zero in 11.200s. Two real fixture diagnostics (EXIT1) are preserved. Reproduce fixture $i by concatenating the common prefix and the corresponding suffix byte-for-byte; hashes are in the verdict JSON. Filtering only imports (to one combined Init import) and old `#print axioms` commands did not change prior definitions/proofs. V4 standalone **concrete Mathlib has not run**; no `.olean` is claimed for it; the 590 analytic chain remains incomplete.

If authorized later, the exact minimal real replay is 16 modules /132 named audits, ending at this module without fetching/building the 33 later sources or the old aggregate. It uses 4 Mathlib cache roots, not the full closure's 6. #762 to this exact gate was 163s /51 credits; a prospective hard 210–240s /70–80 credit cap is enough for startup variance without running any downstream proof. This is a scope note only, no new runner or trigger.
