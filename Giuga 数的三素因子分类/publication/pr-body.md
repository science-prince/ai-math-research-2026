This adds an independently written Lean 4.33.1 proof that ordered primes `p < q < r` satisfy `p | qr-1`, `q | pr-1`, and `r | pq-1` if and only if `(p,q,r)=(2,3,5)`, together with the product-30 corollary. The argument classifies all three-prime local Giuga candidates without a search bound.

This is a formalization of a classical elementary result. It does not prove the Agoh–Giuga conjecture or the platform's 1000-digit root target, and makes no priority claim. The derivation was recorded before reading existing proof bodies. Current-main/PR comparison coverage and API failures are documented.

Local validation: Lean 4.33.1 exit 0, exact expanded root guard, and transitive axioms restricted to `propext`, `Classical.choice`, `Quot.sound`. Proof SHA256: `c5b21c0bfa323d6e1019ddc518ce7bfdbdce5a903ad45bc4b17f00188aac354a`. The project includes the dependency lock, raw accepted/rejected logs, source provenance, hashes, and an independent Linux CI audit.

Only `problems/giuga-three-prime-factor-classification/` and its dedicated workflow are added. Publication is personal-repository-only as requested; there is no official Left to Solve submission.
