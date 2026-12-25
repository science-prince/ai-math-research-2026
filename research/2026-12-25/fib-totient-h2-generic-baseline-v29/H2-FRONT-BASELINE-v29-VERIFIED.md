# Generic baseline Fibonacci totient certificate V29

Strict Lean EXIT0 for exact source SHA 2f831708351609739bd77cb19093da507ed4f1a5c0d124302e982f09afca22be, with 100 standard-only audits, wall 35.221s, peak 3204944KiB. Raw log SHA bbef9f2fd88751712abe6d1004cb19b1086a0bb6e663729d9ac5ae2e0c8d99d9. No placeholders or external proof evaluation oracle.

`WiderFrontBaseline.cheap_sound` proves any baseline certificate for an n in the H2 range is a true inequality of the two adjacent totients. It connects the exact small-prime table to the rank/parity-based lower Euler bound, the upper Euler bound from included factors, and the adjacent Fibonacci ratio to check only small integer products; it is valid in either comparison direction. This validation includes actual n4501, n4502 (reverse) and n31504 (endpoint). The arithmetic classifier's 15,958 baseline successes are not yet verified as one full Lean batch, and H2 is not complete.
