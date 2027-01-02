# Verified full 645³ analytic chain (stock Lean kernel, not finite/H1)

[CircleCI #757, job 64 passed](https://app.circleci.com/pipelines/github/science-prince/ai-math-research-2026/757/workflows/be5219f7-3915-4097-a013-4834b211a2e6/jobs/64/artifacts), active Git commit `ab3d872f3b7cd544334dac17505f263f185b9afa`, exact frozen plan `20d0637b53956e16cc39bfd877af7161ea6df7dc`. One approved run, main command EXIT0 in 5m07s; provider job 5m13s. All 41 independent modules built as nonempty .olean files in the same worker, with 707 named-source audits and final artifact-size checks. The marked terminal theorem was `Cubic645FullAnalytic.q_upper_even_645`: EXIT0 in 5.827337290s, 838,016 .olean bytes, and an independently matched raw `#print axioms` declaration of exactly [propext, Classical.choice, Quot.sound]. No sorryAx or nonstandard axiom entered the passed proof chain.

```lean
theorem q_upper_even_645 (p q m : Nat)
    (hp : p.Prime) (hq : q.Prime) (oq : Odd q) (qp : q<p)
    (hm : 14≤m) (even : m%2=0) (eqn : p^3=q^m+(p-q)) :
    q<268336125
```

The quantified variables and assumptions (including Nat subtraction in the displayed equation) are byte-identical to the prior [verified 840³ proof](../20261231-cubic-plain840-full-analytic/CubicPlain840FullAnalytic.lean) except for the theorem name and strict numerical conclusion. Since q<p, the displayed equality is equivalent to the usual p³−p=qᵐ−q. The bound shrinks by 54.7268% from 592,704,000 to 268,336,125. The coarse q grid drops from 24,695,999 to 11,180,671 slots; 576 old Lean verified slots remain unchanged, leaving 11,180,095 unverified grid slots. No new finite certificate, full exact H1, Lean stock leaf/submission, or official action is claimed. The previous dual computation is separate, not Lean proof coverage.

The five **first-time** accepted modules are GeometryBudget V4 (5 audits), Terminal (1), RootScales V2 (5), Gamma V2 (1), and FullAnalytic V2 (1). The other 36 modules are replays. Exact accepted source copies and raw artifacts for those five are retained; the immutable freeze identifies the other sources and exact staged aggregate. The browser-read worker [module-status.json](https://output.circle-artifacts.com/output/job/555016b4-1fc8-463b-b828-d8e7a30f7b81/artifacts/0/ci/deeper-645-geometry-first-20261231/verdicts/modules/module-status.json) independently contained 41 EXIT0 accepted rows, 707 named audit entries, zero extra axioms, and exactly the target name in the final row (57,314 bytes, SHA-256 `b5e8eddfa199fbda194ef8994017017b287e371990e965f6fc3acd96bab2b74f`). The compact 41 exact status rows from the unmodified main raw file are archived here. The five individual raw streams match their actual worker bytes and SHA-256 values.

Free-plan account usage observed before and after was 5,655→5,760/30,000: organization-level +105, 24,240 remaining at observation, not an itemized charge. No paid use or persistent cache. Reproduce only with the reviewed runner plus its exact pinned commits; previous failure logs remain in their own archives.
