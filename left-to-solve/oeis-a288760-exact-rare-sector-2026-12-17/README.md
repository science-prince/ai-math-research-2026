# OEIS A288760: exact sixth-layer rare denominator sector

**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

The actual standalone Rat recursion proves the complete fifth-layer count 37,761 and exact sixth-layer sector with denominator sharing a factor with M7: 2,378,817, of which 984,305 inside the inclusive height box and 1,394,512 outside. All 61 Lean modules and an independent Fraction reconstruction replayed. Complement equivalences have residual targets, not solutions. This sector overlaps PR #266 and cannot be added. No stock OMA bridge yet.

Outer SHA-256: `6937153959a093a746e7d67a62ff4b00130a75144ffa803d16aeb34f676cea7a`. Inner SHA-256: `0d2bb50d55454f4bd38d5d4cfed0f682900449ab053465ec76fe533a721a1634`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` then run `sh batch.sh $(cat allfiles.txt)` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
