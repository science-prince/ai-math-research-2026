# Exact dual survey and compact tails for the remaining finite grid

Scope: the (q=25+24j) grid, (m\bmod6\in\{2,4\}), and (1{,}920\le j<8{,}557{,}458). The upper endpoint was separately formally proved from the new analytic cutoff (q<590^3=205{,}379{,}000); the first 1,920 grid lanes were separately kernel-excluded. This archive itself is **external arithmetic/engineering**, not a Lean acceptance of the remaining range. Previous broader external sweeps in personal PR #457 are credited: this is a more compact and independently verified route for an eventual official Lean certificate, not the first paper-plus-computation disposition.

## Necessary condition and exact sweep

For each auxiliary prime (ellle5000), let (I_\ell=\{a^3-a\bmod\ell\}). A solution requires (q^m-q\bmod\ell\in I_\ell). At a fixed coarse phase (m\equiv e\pmod D), (q^m\bmod\ell) ranges over all its (h) possible values with (h=\operatorname{ord}_\ell(q^D)). The scan checks **all** (h) possibilities when (h\le3), and conservatively keeps the phase otherwise, including the zero-base case. It combines the same actual exponent across every auxiliary test, not independently choosing inconsistent phases.

The first implementation sieves the (q=25+24j) grid by exact divisor congruences, constructs the order via factorization of (ell-1), then filters phases 120→360→2520. The independent implementation uses an ordinary full-integer Eratosthenes sieve, forms cubic images by the recurrence (F(x+1)-F(x)=3x(x+1)), and computes (h\le3) directly from (q^D,(q^D)^2,(q^D)^3), checking powers with the explicitly shifted exponent and going directly to D=2520. Since both smaller master moduli divide 2520, any phase rejected by a tested smaller local period is also rejected by the tested finer period. These are different exact code paths, not a repeated copy of the same sweep.

| Stage | q lanes | Exponent phase classes |
|---|---:|---:|
| All residual q-grid positions | 8,555,538 | — |
| Prime q lanes (both sieves) | 1,418,461 | — |
| Coarse D=120 | 52,179 | 85,914 |
| D=360 | 19,937 | 32,637 |
| D=2520 (both implementations) | 870 | 1,024 |

The complete final residual TSVs were byte-identical (SHA-256 `d0ed0d74b3e31ce031a0945dc8a1c525489e4bf82a29179bb7d13a1dc1a66ebf`). Actual single-process run times 3.76614 and 4.22367 seconds, including all tables and both algebraic and primal sieve work. One TSV is stored because the other is identical.

## Every listed residual covered externally

For each pair ((q,e)), the tail chooses a refinement (g) of (m/D). For every (b\pmod g), a witness ((\ell,h)) verifies (g\mid h, q^{Dh}\equiv1\pmod\ell) and excludes all (h/g) lifts (e+D(b+gi)). The Python producer found all 1,024 certificates (1,732 branches, largest modulus 6,997; zero missing). A separate C++ literal audit verified every one of the 2,359 modular lifts against every residue (a\pmod\ell), for 4,323,701 direct comparisons. It also checked that exactly all independent sweep rows were present with each refinement branch once. This covers the remaining grid **externally**, on the above assumptions. It neither advances Lean finite coverage beyond 1,920 lanes nor satisfies the official checker.

Reproduce: compile each C++ source with `g++ -O3 -std=c++20`; run `grid_survey 1920 8555538 first.tsv`, `direct_crosscheck second.tsv`, then `cmp first.tsv second.tsv`. Generate `cover.json` with `python3 cover_residual.py first.tsv cover.json`, flatten with `python3 flatten_tail.py cover.json > tails.tsv`, then run `audit_tails second.tsv tails.tsv`. All computation was local, with no CircleCI or Colab job or credits.
