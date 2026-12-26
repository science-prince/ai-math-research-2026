# A023393 V769/V773: strict acute polygon and squared-radius envelopes

This is reusable formal infrastructure for the continuous arc lower bounds in V771, not a full proof of the V771 leaf corpus or a stock checker submission.

**V769**: squared-radius concavity on the low coordinate when p≤y²−4, obtained from reciprocal Jensen for the raw cap and monotonicity of that raw cap up to sqrt(y²−4). The square-root Jensen step and antitone composition are verified. It combines with the V772 real log-tangent for fixed endpoint p to avoid any unproved raw-y second derivative rule. Strict EXIT 0, 11.152535 s, RSS 2,216,444 KiB, nine audited standard-only declarations.

**V773**: partition an acute squared-radius polygon defined by x in [a,b], y in [c,d], s≤x+y into top and clipped bottom edges, then interpolate vertically. At most five corners suffice, some may coalesce. The exact product minimum from the same five corners pins a fixed lower denominator. The fixed-denominator angular cap then has a rigorous lower comparison against the true sqrt denominator and transfers an arbitrary corner-certified affine lower envelope to the full polygon. Strict EXIT 0, 6.429100 s, RSS 2,214,300 KiB, five audited standard-only declarations. This is the continuous transfer for the 36 acute-polygon arc appearances; the theorem does not claim their literal corner tables are integrated here.

Both files checked separately under pinned Lean 4.33.1 and Mathlib, trust 0 and warnings as errors, no sorry, native_decide or added axioms. Each printed proof uses only propext, Classical.choice and Quot.sound. Reproduce with verify-strict.py poly or verify-strict.py low from the workspace root. These results are independent of the higher V601 exact official checker.
