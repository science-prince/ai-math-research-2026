# Sources and scope / 来源与范围

Checked on 2026-12-01 (Asia/Shanghai).

The exact problem is the equality between the range of consecutive-prime
gaps and the set consisting of 1 and all positive even integers. This
requires one occurrence of every positive even gap. It does not itself
assert infinitely many occurrences of each gap.

- [OEIS A004277](https://oeis.org/A004277): the prime-gap description is
  stated as a conjectural description of this sequence.
- [Kourbatov and Wolf, arXiv:2002.02115v4](https://arxiv.org/html/2002.02115v4):
  Section 4, Conjecture 5 separates the existence of a first occurrence
  from infinitely many occurrences. Neither finite certification here
  nor the range statement is a proof of the latter.
- [Left to Solve exact problem](https://lefttosolve.com/p/oeis-a004277):
  `OMA.S_oeis_a004277.main`; its merged reduction R1 separates gaps at 100.
- [Original R1 H1](https://github.com/lefttosolve2/open-math-agents/blob/acbc019d7793b39a45a1fa7b7c6d19d0a94a047e/proofs/oeis-a004277.R1.H1.lean):
  the original 50 witnesses are retained. The contribution is a shorter
  H1 proof and separate finite computation, not discovery of these gaps.
- [Competing H1 short proof, PR 126581](https://github.com/lefttosolve2/open-math-agents/pull/126581):
  inspected at head `852ad40e3dfb693e0820aa305130d92446af0880`.
- [Pending R2, PR 130391](https://github.com/lefttosolve2/open-math-agents/pull/130391):
  inspected at head `364dde4082813a0da209a6f72f16be7f770355dd`. Its
  86,100-byte source contains a claimed finite proof through 252 and
  retains the universal tail above 252 as a hypothesis. We did not
  compile or audit that submission. Our bound 128 is not claimed as a
  new mathematical or formal range record.

An initial independent scout could not retrieve R2 because GitHub returned
429/502 errors. The parent subsequently retrieved the immutable Git ref
and read its definitions, `H1_holds`, and final reduction. This resolves
the missing-source caveat in the local scout report, but does not supply
a kernel verdict on R2.

Statement attribution: `@unserus`. R1 attribution: `@PieLord757`. Original
finite certificate authors retain their credit under the repository's
Apache-2.0 license and NOTICE. No independent discovery of the original
50 witness primes is claimed. The additional 14 pairs were recomputed
by two complete sieve implementations; the values are not claimed new.

本次没有证明原全称猜想，也没有证明它与“每种偶间隔无穷多次出现”
等价。CRT 可以制造指定长度的内部合数区间，但仍缺两个端点同时
为素数的存在性结论。一般有界素数间隔定理也不能直接指定每一个
精确偶间隔。详细独立尝试保存在本地 `analysis/ATTEMPTS.md`；未编译
的 Lean 草稿不被列作已验证成果。
