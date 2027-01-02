# MSE-3202090: common-exponent phase CRT packets

Scope: HALF-OPEN (25+24j<645^3=268336125), (0\le j<11180671). This is a personal research-stage archive, not a proof of the official leaf nor an official submission. Analytic bound archive: a0b7b66066657938e4d32e94af1399ca9b1c95e4. Earlier independently kernel-excluded grid coverage stays exactly 576 slots, (j<576), through (q=13825). No new q-range scan, no cloud experiment. This change proves unconditional modular rejection of specified classes and their transfer, not primality nor exclusion of all remaining q,m.

## Actual stock local kernel
- V3 Lean 4.33.1 standalone `import Init`, `--stdin --threads=1`. Exact source SHA-256 `6ff8eb2b23c04c24cbb05afc430de0f312792e3ce7cf5fc6ba50bf0f65b2af5a`; complete captured stdout/stderr in `V3.stdout.log`: EXIT=0, 34.623 s, no nonstandard axiom.
- `pair65_no_even` handles (q=8,57\pmod {65}) for **all even m** directly. In the 8 case mod5 forces (m=2\pmod 4) but mod13 forces (m=0\pmod 4); in the 57 case these are reversed. On the q grid these are (j=2,23\pmod{65}).
- For three and four moduli, the same actual (m\bmod 120) must be kept by every table. Forty phases meet the known necessary (m\bmod 6\in\{2,4\}). Every row explicitly includes **all finer lifts** in the tested local power period (120 for 5,7,13 and 360 for 37, so up to 3 lifts). Tables are recomputed by the kernel, not trusted from a producer. `joint_good_bit` does not assume a unique lift or equate different local lift indices. `joint_transfer_sound` converts any true marked bit into absence of a solution in the original equation using common phase/CRT, with unused unsupported cycles kept.
- `pairPacketReady`, `triplePacketReady`, `quadPacketReady` prove respectively 2/122/854 marked **j residue classes** have no common phase. `no_aux_modulus_equals_marked_q` independently checks each marked class gives a nonzero residue mod every indicated auxiliary modulus. The modular soundness proof actually needs no (q\ne r): its period test incorporates the zero-residue case, not cancellation or Fermat on zero.
- Old q-only survivor fixture counts `[20,12,33,6]`, then additional pair eliminations `[1,0,4,0]`, triple `[3,1,4,0]`, quad `[5,2,5,0]`. The four marked q-only joint clips use exactly old ((0,128),(128,128),(256,256),(512,64)) grid windows. No claim of a newly complete phase/prime window or end-to-end runtime from the tiny compile evaluations. `old_576_fixture.json` gives explicit q values; the lists are confined to the old verified windows.
- V1 EXIT1, 34.599 s (larger source prefix; four errors), V2 EXIT1, 21.626 s (two final integration errors); neither counted. Their exact sources and raw logs are preserved.

## Independent finite-interval CRT count (not a Lean enumeration or proof of the integer population)
`crt_net_count.py` counts disjoint arithmetic progressions on the still-uncovered interval `576 <= j < 11180671`, conditioned on the **same previously counted** exact q-only necessary constraints on auxiliary moduli 5..53, 71,73,137 (not all twenty available additional q masks). Base upper-count 1,965,741. Every q in this counting interval is at least 13,849, larger than every wheel prime, so no prime-equals-wheel exception is needed here. The exception is not discarded from the abstract Lean proof. None of these counts are the count of remaining primes or equations.
| Extra phase packet | Period | Marked classes | Net additional drops | Necessary-condition q-grid upper |
| --- | ---: | ---: | ---: | ---: |
| 5,13 | 65 | 2 | 109,204 | 1,856,537 |
| 5,13,37 | 2405 | 122 | 190,343 | 1,775,398 |
| 5,7,13,37 | 16835 | 854 | 266,437 | 1,699,304 |
All rows are alternatives relative to the same baseline, not summed. Several high-modulus branches are singletons, tested by their exact congruences; this does not scan the complete q grid.

An exploratory, separate `conditional65_count.py` uses the 5 and 13 phase sets at each allowed q mod65 as an anchor, requiring each selected r to intersect that shared set. It returns 1,605,419 (net 360,322), conditional on the same q-only upper population. **This additional family is not yet a kernel-certified packet**. It does not enforce mutual compatibility across all arbitrary remaining r, and it is not a full search.
