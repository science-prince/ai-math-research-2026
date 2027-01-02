# Carry-free arithmetic periodic transport

For a mask truncated to `D` bits, `u + 2^D*u = u ||| (u <<< D)` because
`u < 2^D`. The arithmetic recurrence starts at `seed % 2^ell`.
Truncating and right shifting likewise equals division by a power
of 2 followed by its specified power-of-two remainder. The exact
generic identities `arithTile_eq`, `shiftedArith_eq`, and
`shiftedArith_spec` are proved, not assumed from timed examples.

- Initial generic standalone audit, three old clipped quad seeds,
  and two synthetic scale digest checks: EXIT0. The first process
  records integer-second elapsed time; it mixes all commands.
- Strict two-child replay uses identical r, J=576, width=32768,
  fuel, two literal seeds (same proved 65 and 16835 packets),
  and two independently computed remainders 542496581 and 674326309
  modulo 1000000007. The only mathematical change in the compared
  commands is which equivalent transport computes the checked word.
  Original 1.112072 s EXIT0, arithmetic 1.168908 s EXIT0 wall time.
  Process times include the same common proof prefix. Profiler
  records are included; they are not interpreted as end-to-end
  finite-sieve costs. No measured speed gain is claimed.
- Initial comparison's old child had an unqualified namespace;
  it exited 1 before either old arithmetic comparison, preserved
  as a diagnostic only. The fixed children above both succeeded.
- Generic agreement can reuse a correctness theorem across any
  windows; it does not validate an entire union, compositeness
  mask, prime residue tail or occupied grid interval. Fully
  excluded finite Lean coverage is still the old 576 contiguous
  grid lanes. No external compute or range sweep.
