# Fresh all-phase exclusion of (q) grid lanes 896–1919

Independent released Lean 4.33.1 proves the exact theorem `CubicScoped1024.next1024_after896`: every (q=25+24(896+j)), (j<1024), with no nontrivial factorization, is impossible in (p^3+q=q^m+p) for the allowed (m\bmod6\) phases 2 and 4. This genuinely new interval is (21{,}529\le q\le46{,}081) on the q grid, with 285 prime and 739 composite lanes. Combining with the separate established prefix gives **1,920 consecutive lanes, including 570 prime lanes**. This is not the entire finite theorem.

## Modular proof that avoids the prior failed monolith

The original direct single-file computation of this same packet hit its 100-second wall before any accepted output. It is kept as a separate failed exact transcript. The successful replay combines the prior compact grouped Lean verifier with the sound periodic proper-factor mask and generic sparse coset bridge. The interval uses only 45 shared factor/residue seeds; no per-lane factor array is needed by the successful proof. The original Python fixture keeps the explicit factors for independent checking.

Exactly 82 auxiliary periods give 299 grouped records encoding 1,656 distinct claims and 1,847 lifted tests. After the sound composite and periodic phase masks, the kernel verifies exactly 21 coarse prime/phase pairs remain. The final tail check verifies all 65 fine branches and excludes them. Independent literal Python check verified all 11,400 prime-phase pairs, direct factors, and windows.

| Module | Actual wall seconds | Named standard audits |
|---|---:|---:|
| ScopedBridge | 1.606526130 | 13 |
| ScopedPack1024 | 42.175622003 | 82 |
| ScopedCandidate1024 | 13.008931153 | 1 |
| ScopedTerminal1024 | 7.136370614 | 2 |

All four standalone `.olean` builds EXIT0; source, log and object hashes appear in the receipt. The 63.9274499 s total excludes the already compiled GroupVerified dependency; it is **not** the cost of a large full-box proof. To replay, compile `GroupVerified.lean` from [the earlier exact grouped verifier](https://github.com/science-prince/ai-math-research-2026/commit/52ff1eaec3308a3461057da226bbecbf778f4a5d), set LEAN_PATH to the build directory, then compile these four modules in order, one thread. Released Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. No CI/Colab work, official submission, or full finite claim.
