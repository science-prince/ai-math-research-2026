# Local replay

From the shared working directory:

    p=lts-research-recovery/queue/priority-20261221/wider-erdos1020-cover-two-shadow
    python3 "$p/verify.py"
    ./lts-research-recovery/toolchain/lean-4.33.1-linux/bin/lean "$p/CoverTwo.lean"
    (cd "$p" && sha256sum -c SHA256SUMS)

Python requires only its standard library. Lean uses Std, no network dependency or external validator. These commands do not submit anything.
