# Proof history

One candidate was selected and reserved before the independent proof was written.
`draft-01.log` records genuine type/interface errors in the first attempt;
`draft-02.log` records the corrected proof compiling successfully. These are
historical exploratory checks, not final-byte receipts.

The first full exact audit passed. Afterwards a documentation comment was made
precise (the other root is below the middle coordinate only outside the seeds),
and the same heartbeat budget used locally was made explicit within Proof.lean
for standalone Lake builds. This changed its bytes. A single new mutex job was
queued for the resulting final input. No old SHA is used to certify the new
source. `verification/local-exact-verdict.json` and its final logs must match
every delivered proof/audit/dependency input hash.

The coordinator explicitly flagged the temporary mismatch while that job was
pending; completed_count remained zero. The pre-change receipt and logs are
retained in the local work directory under `pre-comment-*`, but are excluded
from the release package to avoid confusion.

The Node receipt parser was smoke-tested against local logs. That output was
renamed `local-checker-smoke.json` and is excluded from the release package;
it is not evidence of a remote CI run. A real CI receipt is accepted only from
the GitHub Actions run for the actual published commit.
