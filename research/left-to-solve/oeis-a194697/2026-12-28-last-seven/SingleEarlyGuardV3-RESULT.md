# Exact horizontal form of the single early guard

At t=2h−7 with h≥4, every actual normalized lower-half live tip has parity x−v≡h−4 (mod 2) and x−v<h, hence x−v≤h−2. This makes the right-window's second diagonal inequality automatic whenever t−x≤24. Mathematically, window membership for such live tips is iff t−x≤24; therefore the only unproved spatial guard in the independent wide dyadic method is absence of tips with x≤2h−32 at time 2h−7. That bound in particular implies x<t, allowing a direct match to the older accepted oblique wing/pocket dichotomy for nonfront tips. No all-clock velocity premise is used in this dimension reduction.

Append the exact SingleEarlyGuardV3-X file to the exact SingleEarlyGuardV1 with no separator. Pinned Lean 4.33.1 `--trust=0 -j1 --stdin -DwarningAsError=true` EXIT0 in 7.376 s with 16 standard-only audits. This refines the existing single-cut theorem; the far guard remains open here. Prefix does not use the complete legacy input module.
