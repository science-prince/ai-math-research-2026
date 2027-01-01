# Original checker feasibility only

The previous archive is a complete exact local Lean proof. This is a separate, **unsubmitted** prototype for the real official two-to-four-step reduction mechanism. It separates a substantive analytic bound on a hypothetical smaller prime from an exact finite prime-grid exclusion. Its 11,782-byte source contains no custom imports.

At official base e7e408922d9e8bba260a8a9dbd436a6ade78fe9f, the unchanged original linter passed on the exact nested target and its two hypotheses. The earlier sparse checkout lacked the secondary catalogue and returned "unknown target"; retaining that separate preflight prevents misrepresenting it as a proof result.

The unchanged original `tools/check.sh` (blob d399e72ec239fd59ca92b7bc720d42580d471c12) was started locally, but stopped in the dependency build: the official ancestor imports the full Mathlib umbrella and the local pinned cache is incomplete. No checker verdict JSON exists. The stopped-session record is **neither rejection nor acceptance of the mathematical candidate**. Original-code lint accepted an analytic source probe's allowed commands; that only checks syntax policy, not Lean elaboration. Nothing here was sent as an official PR.
