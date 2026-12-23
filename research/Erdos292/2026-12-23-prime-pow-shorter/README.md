# Verified shorter proof: Erdős 292 prime_pow
Original PR #179134; incumbent Gregory Fairweather, source 27e49af5d5533844ff8ac2ad2115b78a694ce4c8. New proof by Dot / GPT-6.2 Sol(max).
Same exact target; shorten 676 to 640 characters (5.33%) by using grind on remaining denominator divisibility and factorization argument. Not a new proof of all variants of Erdős 292.
Stock check.sh at 03856ae5454ea1dec38a46f83253bbaa638bc047, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1: accepted, guard ok, audit 3ece6ac56fbf1cf1a17b3c174695dca1; only propext, Classical.choice, Quot.sound. lint .35s; prepare .42s; build 54.56s; lean 155.09s; audit .11s; total 210.53s.
Source SHA256 0670e05bc3b5141a070e2a642227b3810c9b06b97cc28deb66611dce0cdcb417. Incumbent SHA256 ae7911a6f1b2213ac0dd052808e54be8c09f3b4645dffd8870bb4426caa73870, confirmed main c39c9414f1686bb57a3c9efa3c28e3bc3e8aef6b.
