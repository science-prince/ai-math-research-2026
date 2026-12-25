# Fibonacci exact small-prime front, V28

Strict local Lean EXIT0, 17.455s and 2853892KiB peak, SHA 1aa0b425d4ca07ad58e911e8ca0bc9d8d64257d3e93626ada908bfee0725a9ee. Raw log SHA afd876305070b335d058cb55ac17d4032a5e515e1bdcca8a3bbe44d25ede4095, 37 standard-only audited declarations. This ports the already verified exact 168 prime rank table into the stock Mathlib Fibonacci and prime-factor interface. The theorem `WiderFrontBridge.front_eq` holds for every positive m: the actual prime factors of (F_m) at most 1001 are exactly the finite set obtained by filtering the fixed table by rank divisibility. This does not require finding or evaluating (F_m) to compute the small-prime front. No need to infer all prime factors.

Concrete computed fronts agree with independent integer divisibility: m4501 [13], 4502 [], 4531 [], 4532 [3,43,89,199,307,619]. This is a reusable exact generic input for the ordinary sparse/rank-dyadic inequality proof, not the inequalities' stock verdict.
