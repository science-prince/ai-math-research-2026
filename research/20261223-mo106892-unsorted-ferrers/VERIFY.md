# Reproduction

- Lean 4.33.1 release, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; no Mathlib required. The observed kernel entry was `lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean`, exit 0. Sixty named audits in LEAN.log reported only propext, Classical.choice, Quot.sound or no axioms. No added axiom, sorry, or native_decide.
- Exact Python replay was observed with `python3 -I -B - < replay.py`, exit 0. It compares Boolean-product intervals with independent total orders of labelled occurrences for n=1,2,3, separately enumerates numeric tuples on several finite domain sizes, checks every n=1 and n=2 rule, verifies 74,056 numeric min-max comparisons, tests the realized 3-index counterexample, and constructs 127 sharpness witnesses up to n=128. The count 122,190 is realized triple signatures at n=3, not number of rules.
- After materializing this packet, run `bash replay.sh /absolute/path/to/lean`. The script checks SHA-256 first, actually runs the tools, and compares both logs byte-for-byte.
- No stock checker execution was performed. Standalone mathematical text and supporting Lean/replay files are a personal research stage.
