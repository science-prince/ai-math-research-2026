# OEIS A288760: exact quotient intersection and union of large marks

**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

Among distinct sixth-step quotient outputs, Lean exactly proves double-marked 25,422,148 and marked-at-either-end 129,780,146. Source hashes match the independently replayed 520 prerequisites, and all 149 additional modules independently pass strict compilation and leanchecker. Independent C++ reproduced all 31,343 residual ratio classes and the total. Including zero, the quotient total is 129,780,147 plus the positive neutral quotient count; 42,326,483 for that complement is a target only. Numerator marks may overlap the additive witnesses, so never add this union to the existing lower bound. Not a stock OMA verdict or a complete proof.

Outer SHA-256: `ebabf26b13ea3b36a28d1dfe300ab9d7789252643841cacdb608c89734e20932`. Inner SHA-256: `9228b4231edcf57ceef048faedfeb147bc4a34c71b5b2f61ef85cce8c4b05c04`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` then run `sh batch.sh $(cat allfiles.txt)` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
