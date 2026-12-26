# Lower radial shell, exact angular-certificate reuse (V842–V850 and V854)

This is a reproducible intermediate stage for the exact original reduction
oeis-a023393.R1.H2.R2.H1.R1.H4.R1.H1 (lowest count-seven radial shell), not a
full local or official proof of that obligation or unrestricted disk packing.

* Prior V837/V838 kernel theorem gives the exact radial precondition under the
  original physical hypotheses and r6<3.500: r6>3.330 and r1<2.358≤r2.
* V841 independent exact arithmetic excludes all 647 radial cells with 642 shared
  boundary cuts and 581,251 partial orders. It is complete computational evidence,
  not in its entirety a Lean-kernel proof.
* V842 encodes those closures as ordered insertion certificates (1,653,995 A–P
  digits). Each positive signed cycle contradicts feasible angle differences.
* V848 tests 324 literal trace shapes, obtaining 356 checked equal-tape minimum
  families before pruning dominated families. All 647 original cells now use 308
  angular witnesses, 1,653,995→921,280 digits (44.30% fewer). Physical cells are
  not merged. If A is componentwise weaker than B, any feasible order for B
  satisfies A. The matrix and Part transfer lemmas passed the strict kernel;
  that is not a claim that all 308 computational witnesses have passed the kernel.
* V854 proves the 53-digit shared certificate and all 18 physical adapters of
  family 27. Seven modules passed; all 19 axiom audits are conventional only.
* Conservative stopped trials are preserved separately: largest original stream
  and two larger splitting arrangements hit the existing cap. On a fixed 641-digit
  subtree the literal-integer, explicit Node and packed-numeral versions all passed;
  the String-rfl variant stopped on depth. Packed was compact, not fastest.
  The first direct arithmetic proof draft has a mechanical elaboration error.
* The V847 wrapper/full source plan remains source-only. No official PR is proposed
  from this checkpoint. Full physical Lean coverage at this point is 18/647.

EXACT-DATA.zlib.base64.json packages exact proof data and source staging plans.
Base64-decode and zlib-decompress each data field and verify the raw size and hash.
