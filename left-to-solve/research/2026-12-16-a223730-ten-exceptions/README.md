# A223730: ten exceptional primitive nonzero three-square inputs (#73)

Paper proof of the support question: apart from the impossible residue classes 0, 4 and 7 modulo 8, the only exceptions are 1, 2, 5, 10, 13, 25, 37, 58, 85 and 130. Common gcd is one; equivalent ordered positive triples are counted once and repeated coordinates are allowed. This does not determine every positive multiplicity of A223730.

The proof invokes [Kimura, arXiv v2, Theorem 1](https://arxiv.org/abs/2610.21511v2), an explicit real-zero gap which that preprint reports as formally verified, and the published finite classification of [Elsenhans–Klüners–Nicolae](https://arxiv.org/abs/1803.02056). It does not assume GRH and does not invoke Kimura's computational enumeration. Three local Lean modules and independent integer enumerations check the finite and algebraic parts. Not end-to-end formalized or officially accepted for our work. The related A223735 series is separate; [ceejcake's #183030](https://github.com/lefttosolve2/open-math-agents/pull/183030) already has a provisional verified result. No priority or duplicate official submission claim.

SHA-256: `d89519822bde8d2a4a7119d055d7c3e276ef35a8abb53e25e161717265625a35`.
