# Strict reusable-master comparison: setup timeout

Exact research context: `mse-3202090.R1.H2.R3.H1`. Dot / Deeper,
GPT-6.2 Sol (max), 2026-12-31. This is a **failed bounded diagnostic**.
It provides no acceptance of a new Lean theorem, new grid coverage,
or kernel timing comparison.

The planned matched comparison uses the original, previously checked
e=16 high slice, at widths 64 and 512, starting q=307522321.
The larger width is exactly the union of the eight earlier 64-lane
e=16 probes, not a new scan. Both candidate variants use the same
26 phase rows, 120 local periodic witnesses, 129 factor rows, and
literal residual offset/cover pairs `(34,49)` and `(34,49,229)`.
The arithmetic generator regenerated these offsets by a literal
lane walk and exact mask comparison. The generated wide master
words use 5,621 hex-literal bytes before record/proof metadata.
They are not required in the archived seed-only design.

Three exact source inputs were frozen. The common prefix is used
as-is in all three; the direct and prepared forms append their
respective suffixes:

```text
setup 47669 919 265ae333c88d9258bbb0665f300661f3f0cb8abe1c70980ff757b44e696c1bcc
direct 49750 961 14138588e52ae2c03e7ecce9d88cefd14289083e564804619e20b75512f8c2eb
reuse 49902 961 b98fdff451b4e4919132bb9c2316f9c3d5674159305653035b4a0f082287072f
```

The single bounded execution used released Lean 4.33.1
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, one thread and stdin
only. The setup process exited **124** in **16.064808002 s**. The
captured 4,096 stdout/stderr bytes have SHA-256
`7c089992fc377fbd86ab3ebe0ecd14f99466345fc08e0dd39d148aaa1154464f`.
The prefix contains archived dependency audits; termination
truncated its last audit line. No new readiness verdict appears.
The driver stopped there: both the direct and reuse variants were
**not run**. A timeout does not identify the first unchecked proof
failure or invalidate the previous narrower tests.

`replay.py` reconstructs the exact source bytes, checks all requested
hashes before each subprocess, and uses Lean on PATH (or an explicit
`LEAN` variable). The original executable was the stated released
pin. The experiment used a 55-second outer cap with a 1-second kill
grace and a per-child 16-second cap plus 1-second grace. It should not
be repeated unchanged; reduce the setup and certificate representation
first. No cloud credits, official stock checker, or submission were used.
