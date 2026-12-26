# V762: Lean-checked sextic gate corpus for first-band leaves

V760 excluded the first high radial band of the normalized seven-saturated-outer-pair A023393 geometry by a mathematical/exact computer-assisted proof. This follow-up formalizes its deduplicated rational-to-real cosine-gate corpus only. It does not formalize the geometric domain, coverage or radius-to-row linkage in Lean, and is neither a whole-band Lean proof nor an official proof.

The exact replay keeps the same fixed circulation for each of 42 leaves and recomputes all 5,752 product vertices and 98,792 signed-angle uses. It changes only the conservative cosine gate from degree 14 to the degree 6 lower polynomial already established in V748; Machin upper pi and integer root checks are unchanged. There are precisely 166 distinct positive rational caps requested by the replay and their verified degree-6 ticks are all positive. Of the 166, 56 ticks decreased, maximum single loss 258 ticks, exact total loss 3,071 across the deduplicated cap set. All 42 leaves still have a positive weighted minimum (smallest unscaled margin 1,694 ticks). None was discarded or redesigned.

The 166 gate rows in `degree6-exact-actual.json` are sorted and byte-matched to the literal Lean corpus at packet assembly. The Lean source is the existing exact V748 witness followed by the gate list, a kernel reduction check for the whole list, and a theorem giving each listed row's real cosine comparison. Pinned local Lean 4.33.1, Formal Conjectures 9097e2f…, Mathlib 0df444a…, trust 0, warnings-as-errors; EXIT 0 in 12.145348 s, 1,559,724 KiB reported peak. The new all-certified declaration depends only on propext, the cardinality declaration uses no axioms, and the generic real cosine implication uses only propext, Classical.choice, Quot.sound.

To independently regenerate the immediate data (run from the original math project root and supply V760's exact certificate file on stdin):

```sh
PYTHONDONTWRITEBYTECODE=1 python degree6-dedup-replay.py < first-band-certificates.json
```

Future Lean work: check each radius recipe's integer inputs/cross products against the corresponding gate row, verify fixed signed integer circulations and coverage, then connect the exact first-band continuous domain. No official submission has been made for this packet.
