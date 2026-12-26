# H2 four true residual comparisons using the faster ratio-growth basis, V24

Verified exact statement `(Nat.fib n).totient ≠ (Nat.fib (n+1)).totient` at **n = 4964, 4969, 5144, 5225**, plus the generic reusable adapter, strict EXIT0. No dependency on the unproved old batch; the previously verified V22 generalized ratio/power bridge is preserved.

For each row, Lean separately certifies both explicit prime lists, the small LCM gcd, coverage of remaining AP candidates by the gcd wheel, and the strict ratio-product margin. No placeholders or external evaluation oracle. All **80** named audits use only the allowed base axioms. The completely separate V23 diagnostic accepted the same 16 data gates but failed final assembly due to the Boolean local lemma name; V24 corrects that shared adapter and rechecks every exact conclusion.

Local strict run: 21.156s, guarded single core, start available 7084896 KiB, aggregate peak 3237444 KiB, minimum available 6494624 KiB. Exact source SHA `e825bbbc2dd94dbaf779f7da891af5351a4d66657d97258bde51f053d21c67fe`, raw SHA `c4ad3d38055cb61649c38abb7bdcad6f7309b354fbb97eafd80d58487dc014fc`.

The generator is pinned to the verified V22 source, the original 454 rows' trimmed table, and the independently reproduced list of 263 remaining after the optional numeric wheeled method. This adds four individually formalized higher-cutoff rows (seven together with n4531,4543,4549); it is not a stock H2 result for all 27,004 adjacent pairs.
