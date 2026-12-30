# Hybrid cubic kernel block through q = 1537

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. This strictly kernel-checked block extends the earlier 42-slot Lean range by **22 grid slots and eight prime-like bases**; its range was already covered mathematically by the portable larger replay. This is not an official proof or a full finite-range kernel sweep.

• Exact input grid: q=25+24j, 0≤j<64; first 25, last 1537, next grid point 1561. 23 prime-like bases are retained; the other 41 positions have checked proper positive divisor witnesses. Both even exponent classes 2/4 modulo 6 are initially included. The certified prefix and full suffix lift to modulus 55,440; zero surviving classes excludes all compatible positive exponents, not just exponents up to 55,440.

• The checked seed retains every prime-like base according to the literal proper-divisor witnesses. The certified cached prefix, exact sparse bit positions, and new well-formed scalar tail compose to a true block certificate. The faster tail computes the local power with reduced integer exponents; its equality to the earlier oracle uses explicit proved Fermat periodicity and zero-residue skips.

• An independent JavaScript BFS and DFS replay has both streams zero. It re-generates the exact seed and cubic masks, and reports all intermediate class/base counts. This archive does not count a larger 256- or 1024-slot range as complete Lean coverage.

```sh
set -o pipefail
python3 replay.py | lean --stdin
node CubicHybridLarger64Independent.js
node CubicHybridLarger64Independent.js --dump-lean
```

The actual Lean process used the official 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, exited 0 in 20.801 seconds, and has 12 standard-only or axiom-free audits; `#time` on the last Boolean declaration was 11 ms, not the total process time. The generator only truncates dependencies after the required declarations and removes historical audit directives; its exact compact source hash and entire stdin hash are checked.

SHA-256:

- `CubicHybridLarger64.lean`: `729bec067445ac42ecab643e4aa50b6ee27a61b2e2c5687aa85581117ed3649b`.
- `CubicHybridLarger64.actual.log`: `01d3edfc2f83a4810840658eb8a3dc6dac1c1d2fcf42a81d91f560eb8e8af4c4`.
- `CubicHybridLarger64Independent.js`: `abdb4042cefd9e57d19483cffadf3e806e3266659105e73ef4d35760c44130b0`.
- `CubicHybridLarger64Independent.actual.log`: `d69e5bc3a54795eb6f48e54a205ad8bcd09bd444515496406a778fcd73c988bc`.
- `stdin64`: `5f6d93a88efbd2c309e8f02e11ecdf51a2261ae18da5119d99d13984a67387b4`.
- `compact dependency`: `5b5451a379bd019f687fc00b7792bdb4d5af84deb925412668c9730e9f67b800`.
