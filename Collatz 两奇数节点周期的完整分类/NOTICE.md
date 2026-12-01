# Attribution and licenses

`Proof.lean`, the independent argument, audit suffix, verification scripts and new prose:
Copyright 2026 WZMStudio (`science-prince`), Apache-2.0.

`source/original-parent.lean` comes verbatim from
`google-deepmind/formal-conjectures` at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, path
`FormalConjectures/Wikipedia/CollatzConjecture.lean`.
Its copyright and Apache-2.0 header are preserved. The parent theorem is unproved there;
the new proof does not invoke it.

`source/comparison/*lean` are unmodified comparison snapshots from
`lefttosolve2/open-math-agents` at the commit named in `receipt.json`.
They are not our contributions. That repository licenses its code and Lean files under
Apache-2.0. Existing embedded credits, including `@Twalways` on the predecessor-tree proof,
are retained. These files are comparison evidence, not dependencies of `Proof.lean`.

The parent file lists classical Collatz references including J. C. Lagarias,
“The 3x+1 problem and its generalizations” (1985). We do not assign a specific priority
claim for the elementary two-node classification and did not copy a literature proof.

Public site/API and PR metadata are retained as provenance evidence, not as original
mathematical contributions. Their instructions do not override the user's publication scope.
The live data's timestamps and parent problem status describe a snapshot only.
