# Existing work and scope

The selected parent is `PerfectNumbers.odd_perfect_number_conjecture`, from the live
`find a proof` pool. The goal here is a single independent subtheorem, not a registered
solution of that open conjecture. The initial source-pool label naming the Euler-form
corollary was corrected because the catalogue deliberately omits that already formalized result.

## Euler's classical theorem and AlphaProof

The pinned `FormalConjectures/Wikipedia/PerfectNumbers.lean` attributes a formal proof
of the odd-perfect-number Euler form to **AlphaProof**. The immutable linked source is
`mzhorvath1/formal-conjectures@7deed78f7babe2ae9ea13969a8dfa26854982407`.
`google-deepmind/formal-conjectures` PR **3850**, authored by **mzhorvath1**, is merged;
its description says it adds the formal-proof link and tag. Metadata and the referenced
source are archived alongside this note. The current FC main source was also retrieved.

This existing result is fully acknowledged. Our independently constructed proof is
not submitted as a new proof of an unsolved Euler theorem or as a shorter proof.
The published interface instead characterizes **all odd integers** by an **equivalence**:
`sigma(n) % 4 = 2 ↔ EulerShape n`, with the original primality, residue and nondivisibility
guards retained. In particular n=5 has the shape and divisor sum 6, but is not perfect.
The exact existing Euler theorem is a corollary, checked against its original root type.
The same argument supplies the complete odd-divisor-sum/square criterion.

## Left to Solve main

Snapshot: `3af3da9552547f642d14bb2898d7a39a2e6744c6`, dated 2026-12-01.

* `PerfectNumbers.odd_perfect_number_conjecture.R1`, credited to **GaloGordon**,
  reduces the conjecture to three least-prime-factor conditions. It does not give the
  present divisor-sum equivalence.
* `...R2`, credited to **marcusbuffett**, separates Sylvester's nondivisibility-by-105
  theorem from the still-open remaining cases.
* `...R2.H1`, credited to **swaymun**, proves the 105 obstruction. Its helper
  `sq_dvd_of_odd_perfect` forces a prime congruent to 3 modulo 4 to occur at least twice.
  This is a related local obstruction, not the complete arbitrary-odd-n characterization.

The three exact main files and their immutable blob/hash receipts are retained.
These main proofs were read after our core theorem had passed Lean. They were not copied.

## Related broader PR: 164002

The broader search also located `lefttosolve2/open-math-agents` PR **164002** by
**tarnhold**, head `8471baf8a28d25b275ba0136e83cb6468ae4ec9a`, open/unmerged when read.
Its 950-line OEIS A345005 reduction contains a private
`euler_decomp_of_sigma_mod4_eq_two` lemma for arbitrary odd integers. That is already
the same mathematical **forward implication**, with extra positivity, parity, and
coprimality guards. Its overall file also proves further odd-perfect-number facts,
including Touchard's congruence; this task does not compete with those results.

The author's PR body reports a local accepted check; the checks API returned no check
runs at the inspected head. We do not promote that author report into an independently
verified result. Its actual statement and implementation are nevertheless prior-art
evidence and are fully acknowledged. The PR metadata, patch, and check response are saved.
It was read after our complete equivalence and exact Euler corollary had passed Lean.

Accordingly, the contribution is **not a new forward decomposition**. It is a separately
proved public `iff` interface, a reverse construction with every guard explicit, a public
odd/square criterion, and checked original-import/root/axiom artifacts. This fulfils the
complete-independent-interface scope; no claim of beating the broader PR is made.

## Search limits and provenance

The recursive main-tree response was truncated; the retrieved named files are concrete
evidence, not an exhaustive survey. Narrow PR searches and a broader sigma/mod-four
search are saved. The latter includes unrelated results; no absence-of-prior-art inference
is drawn from it. The linked AlphaProof result is the directly relevant completed PR evidence;
PR 164002 additionally supplies broader forward-decomposition prior art.
No global novelty, first formalization, minimal length, or completion of the original open
conjecture is asserted. This deliverable is a complete independently verified classical
interface and a strict extension of the stated perfect-number-only Euler corollary.

The original statements, archived comparison files, and Mathlib infrastructure retain
their authorship and Apache-2.0 licensing. `Proof.lean` was written independently in this task.
