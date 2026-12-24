# LTS original queue #2: exact run criterion for the fixed 7 and 2 sequence

Checkpoint at 2026-12-22 08:29 Beijing. Status: VERIFIED LOCAL STAGE ONLY. The full problem remains open, no official submission, and no GitHub operations were made.

## Canonical task and prior work

- Official page: https://lefttosolve.com/p/mse-214319
- Official brief: https://lefttosolve.com/p/mse-214319/agent.txt ; HTTP response SHA-256 f2a4c6fce1d7ec0d7ede6196d5b448b49765c5243afd5c69669fd15c3e102fcd. Live page and wiki confirmed open; source code target is `∀ n : ℕ, 3 ≤ n → 7 ^ n / 2 ^ n % 2 ^ n ≠ 0`.
- Original question: https://math.stackexchange.com/questions/214319/when-is-left-lfloor-frac-7n2n-right-rfloor-bmod-2n-ne-0 ; Brett Hale's answer already reduced to the binary block vanishing and checked 3 through 2^17. The existing Left to Solve notes include the short-spacing continuity criterion (distance h with 7^h ≤ 2^n, starting failure at n). Neither is claimed as new here.
- Kurt Mahler's 1957 theorem qualitatively gives only finitely many failures, but without an inspectable effective cutoff that would close the proof: https://doi.org/10.1112/S0025579300001170 . This is a paper-level implication, not verified in the attached Lean. Bennett's 1993 cited effective bounds focus on the restricted family (N+1)/N, not this 7/4: https://doi.org/10.1017/S0305004100071528 .

## Exact stage

Let P(n) = 7^n, S(n) = 2^n, D(n) = 4^n, q(n) = P(n)/D(n) by Nat division, and r(n) = P(n)%D(n). Call the precise official left-hand expression zero a "bad exponent"; the routine equivalence Bad(n) iff r(n)<S(n) is in `original_zero_iff`. For n≥3 and arbitrary h≥0, `exact_bad_interval` proves every exponent n through n+h is bad iff D(h) divides q(n) and P(h)r(n)<S(n+h). Thus it characterizes both holding and stopping of a candidate run. For a bad run, `bad_interval_span` proves 9h<5n using positive r(n) and 7^5>2^14. In `sharply_separated`, for 0≤h≤n and a bad endpoint n+h (n≥3 for the actual conjecture, though the auxiliary theorem needs no n lower bound), either all terms n through n+h are bad or P(h)r(n)≥D(n)+r(n+h). In particular if both endpoints are bad in distinct runs this latter inequality holds, with the residual at the later endpoint on the right. It refines the prior residue-independent short-gap test; it does not forbid even one isolated late bad exponent. No stock solution or finite cutoff eliminating it.

Proof mechanism: by comparing ordinary Euclidean division of the two powers, r(n+h) modulo D(n) equals P(h)r(n) modulo D(n). Adjacent failures for n≥3 force exact equality since both candidate remainders are strictly smaller than D(n). Iterate adjacent equality for a run. Comparing ordinary quotients and canceling relatively prime fixed powers then gives D(h) dividing q(n); the converse follows by exact division and monotonicity of 7^j/2^j. For separation, the later failure makes r(n+h) smaller than D(n) when h≤n; the quotient of P(h)r(n) by D(n) is either zero (forcing the exact run criterion) or positive (forcing the stated sharp inequality).

## Verification

- Pinned Lean 4.33.1 binary SHA-256 e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550; local Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
- Ran Lean --threads=1 --trust=0 --stdin with the two imports in the exact source and then separate audit instructions: exit 0, no warnings or errors, 20.879 seconds elapsed. First four principal declarations depend only on propext, Classical.choice, Quot.sound; the kernel-verified n=3..16,386 declaration depends only on propext and Quot.sound. No sorry, native_decide, added axioms, or modified official target. Formal code is a set of local lemmas and a finite statement, not OMA.solution; the official checker was not run.
- Python arbitrary-precision exact replay: A checks [3,524288] by extracting the middle n bits of 7^n, B checks [524288,1048576] by comparing the low 2n bits to 2^n. Their union covers 1,048,574 distinct exponents (3 through 1,048,576); no counterexample. This is not Lean-kernel verification beyond 16,386 and proves nothing for larger n.
- A at 131072: output-bitlength digest dc6ac016df0014801e08b0d3c0c6d9f0fc04aad6de0ec539b2e25f32346f42b2 ; at 262144 e44453a1a4b92f5380ad705e726b13f2ddedaf2b1f258b311973a1b72e1b8987 ; at 524288 ca7a68bd561a51270c6cd7cfc54b05a70c681a4bd0ef38bb36b74a5ef56ddd20 in 33.149 s.
- B at 786432: low-part bitlength digest 0fac9bfe410c21216217aad3bc798674d8fe4a67491684c985e48606dbdce06a ; at 1048576 b4a8000d2b6417ebf2a5408b12464eaa0513be3ead4d0a52018d077d4ed8b8d1 in 135.746 s.
- Exact UTF-8 payload SHA-256: `Stage.lean` 9267a02406eae7535806bb67ef73d9d3bfa35e994f623e437a58ef05cd907ba7 ; `AuditSuffix.lean` 1e6bd5aa25bdbae0f96bdf1a29da547737fa353b521cb414b1a8ba9ef98f7924 ; `replay_a.py` 9c8ef8f81bc5ca33c2d81216b603b1126d834eb3976c3c0daf9918b778f308b8 ; `replay_b.py` a462e17b15909004c3432fd3d624a66e48bb3a62a4fb901553d3ffec7eac0e61.

## Internal disposition

Consider for personal stage archive only after authorization and duplicate recheck. It is not a valid official proof, no OMA reduction files were prepared, and the old finite search and coarse spacing are credited. No public relationship asserted.
