# Scoped 750 Mathlib adapters: one new accepted module, not the final bound

The single authorized [CircleCI #726/job56](https://app.circleci.com/workflow/2d6116ed-28dc-4b4b-af9e-0a7bd4c767e4/job/d1bbf4c6-4cd7-45ed-9f2f-2f9b2203c0d3) used the
[exact frozen commit](https://github.com/science-prince/ai-math-research-2026/tree/77c3df672a5eda5f768791ec3e98a6791def3d21/ci/deeper-750-20261231)
and stopped at the first failure, elapsed **3m01s**. There was no
retry, finite q sweep, official stock check, or official submission.

| New scoped module | Actual exit | Elapsed | Axiom evidence |
|---|---:|---:|---|
| Cubic750YoungProduct | **0** | **4.881367696s** | 4 named audits, all only standard axioms, no sorryAx |
| Cubic750RealMoments | **1** | **4.618445561s** | column_moments has one standard-only audit in a failed module; row_moments has sorryAx from the failed cast tactic |
| CubicPlain750Endpoint | not started | n/a | no result |

Eight already accepted prerequisite modules replayed with success.
There were 19 Lean stages planned, 10 begun, 9 succeeded including
the new Young module, 1 failed, and 9 not begun (including Endpoint).
The exact previously frozen Young source is
`31b15d2380e84c4da73fdc1aa35e5ad7d67dc40d692e42e7d828b6cb0a422d09`.
The complete kernel proof now includes `product_discount`, which
failed in the previous #723 run. The algebraic and analytic remainder
of the 750 route was not proved by this job.

In RealMoments line 111 the displayed pattern has real `1` while
the actual goal retains `↑(1:Int)`. `Int.cast_one` is the exact
special-case lemma from pinned Mathlib. The one-line V3 draft adds
it to that simp list without altering a statement. It was **not
run**. No complete RealMoments theorem module is claimed based on
its individual column audit.

The verified even analytic upper bound is still `q < 592704000`.
Exact Lean finite coverage remains 576 initial q-grid slots. The
scoped job did not include a final `q_upper_even_750` theorem.

The [official downloaded step transcript](logs/CircleCI-step-raw.download.log)
retains 77,392 bytes and SHA-256 `19ff08c6b16d57b26b8711708d5f011de8b9d5d04801a9d901be03019bc41413`.
Per-stage logs were extracted without dropping progress CRs from that
transcript, apart from the CRLF imposed by the browser download path.
The successfully verified Young and failed RealMoments logs were
separately cross-checked byte-for-byte against their original artifact
views. See [full file digests](SHA256-by-file.txt),
[actual stage receipts](logs/status.txt), and [platform links](artifact-links.md).
Pinned partial Mathlib cache hydration actually passed in 72.086537205s
in the ephemeral job; no cache was saved. Docker time estimates
about 60 credits from the worker duration at 20/min, not an itemized
billing assertion.
