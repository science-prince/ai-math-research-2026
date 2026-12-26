# Exact fifteenth H2 window verified locally

Strict Lean 4.33.1 proves `WiderH2Segment14901.covered`, all 512 original comparisons n = 14,901…15,412. The original frozen packed source is unchanged. An independent integer calculation also checks the 16 input words, six original residual rows and 3,472 coprime probes.

Single CPU, trust 0. EXIT 0 in 66.159 seconds, with peak RSS 3,789,996 KiB and no warnings, errors or guard. The only audited axioms are propext, Classical.choice and Quot.sound. The local compiled .olean is 836,280 B, SHA-256 `5886df3409a0170525d97c61f7e64f4c625f79b18a2537c9f09e2ba083505fc2`.

Total strict local coverage is 10,912 contiguous indices n = 4,501…15,412 and one disjoint comparison n = 29,204: 10,913 distinct indices of 27,004. This adds exactly 512. These are local Lean results, not official H2 acceptance or a completed H2 proof.
