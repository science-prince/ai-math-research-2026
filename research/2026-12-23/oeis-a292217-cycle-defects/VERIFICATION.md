# Verification

Toolchain: Lean 4.33.1, Linux x86_64, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Actual strict run, exit 0, on Core.lean via standard input with --threads=1 --trust=0 -DwarningAsError=true. No external imports beyond Lean. LEAN.log is the checker output; all 32 printed declarations are independent of axioms or use a subset of propext, Classical.choice and Quot.sound. The finite residue rows use kernel decide. No admission or native evaluation is used to prove the core.

A separate python3 -I -B replay.py run completed with exit 0. It uses only the Python standard library, integer/rational arithmetic, and no network or writes. The independent parts are:

- Enumerate actual vertex residues and group by edge labels and sum; independently enumerate each edge vector and its admissible roots by the cyclic linear recurrence. The two full histograms agree for 163,464 tuples on each side, including odd/even and both unit and nonunit moduli.
- Check 404 CRT density/ratio-class fixtures and 100,000 exact prime-power valuation comparisons.
- Compute modular Borho tables both by inversion and by cross-multiplication, for 2, 3, 5 and 7. Verify all four edge sums and the sum identity in the direct version. Independently reconstruct and check the three published cycles from factored base parameters.
- Compare every proper-divisor sum through 8,500,000 between harmonic divisor summation and linear prime-power Euler sieving. Check all contained cycles by both functional-graph walks and indegree peeling. Seven cycles of length at least 3; three pass mod 10. No claim about cycles whose minimum is inside but whose maximum is outside.

Reproduce after materializing the packet with bash replay.sh /path/to/lean. The two check components were run successfully using their exact source bytes; SHA256SUMS binds these to the narrative and expected logs. The full asymptotic argument is paper-only. Neither this archive nor the arithmetic log is an official Lean verdict.
