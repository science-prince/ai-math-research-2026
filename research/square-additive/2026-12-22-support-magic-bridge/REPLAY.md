# Reproduction and scope

* Scope: staged additive-combinatoric reduction for mse-3099983.R1.H1, not an official submission or a solution.
* Environment: Node.js v24.24.0; Lean 4.33.1 (release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), no Mathlib required for the auxiliary file.
* Run `node verify.js 19 ap4` for the full exact 4-AP-free search and BigInt replay. The default is identical. It needs no network and overwrites no files. The in-memory exact state table can be large; on constrained machines first use `node verify.js 17 ap4`.
* Optionally run `node verify.js 17 five-patterns` for the second forbidden-pattern variant.
* Run `lean --threads=1 --trust=0 SixteenSupport.lean` (or stdin from that file) to compile the five independent integer arithmetic lemmas and finite control examples. Rational arithmetic cases use the same linear lemmas after multiplying values by a common positive denominator. The standard Lean axioms are listed in the output. The example computations use kernel reduction through `decide`; they do not use native decisions.
* Enumeration and its finite coverage argument are in JavaScript and PROOF.md. They are not checked by Lean. No Lean declaration asserts the 16/17 classification or proves the official source task.
* The prior subcase assumed a generic 4-label core; the new evidence is exhaustive over projected equality spaces under the 4-AP-free condition up to the specified support counts.
