# Bivariate Taylor and a sharper bound for the even cubic leaf

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. This is a mathematical strengthening with two independent exact arithmetic replays, not an official submission and not a complete Lean proof.

[Bivariate750CubicClosure.md](Bivariate750CubicClosure.md) proves **q < 421,875,000** for a hypothetical solution to the exact cubic equation with odd primes p>q and even m≥14, without an upper hypothesis on m. It uses the established ideal-free cubic unit construction and previously audited nonzero-minor selection and denominator/norm lemmas. It adds distinct-pair bivariate Taylor support and a strict polynomial-weight estimate using the actual selected grid columns. No analogous bound is claimed for the noncubic sibling or the original full problem.

The previously audited [portable dual replay through one billion](../20261230-low-base-dual-portability/) covers the whole smaller theoretical interval. No new prime-base sweep is claimed. The [complete exact leaf certificate index](../20261230-complete-cubic-leaf-proof/) documents the modular bridge and previously known odd branch.

```sh
python3 Bivariate750Exact.py
node Bivariate750Independent.js
```

The two actual exit-zero log files replay the strict constants independently: exact rational factorial Taylor terms in Python versus 50-digit directed integer intervals in JavaScript. The strict final comparison is `10.9571 < 10.980589025`. File SHA-256:

- `Bivariate750CubicClosure.md`: `c0468ab3cb260d1a38193ad6f3dcff070dd34e990d7780b6fb9122c6022b05fa`.
- `Bivariate750Exact.py`: `847bb91a9651cb461a3d49838ea396df6eea27b81a24c9e7715e275a515fc0d9`.
- `Bivariate750Independent.js`: `fca837dd2b8d3ae4f0ea016fe8f4f495aeb8e830084ced1f662062518f85f12b`.
- `Bivariate750Exact.actual.log`: `96e645be4847e3ed7295987b0f8985bbb4b2db10d83799f6a87d466ae35dbfde`.
- `Bivariate750Independent.actual.log`: `4bbfade0ad8dc4faff9a69357f76a4acbcb36303f7e7d0cefaf2e7091a76088f`.
