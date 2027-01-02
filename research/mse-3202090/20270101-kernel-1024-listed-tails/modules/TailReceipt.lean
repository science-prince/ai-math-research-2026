import TailAll
open CubicGlobalTails
#check all_listed_pairs_excluded
theorem tail_count : tailKeys.length=1024 := verified_key_count
theorem independent_tail_receipt (p q m : Nat) (hit : (m%2520,q)∈tailKeys) :
    p^3+q≠q^m+p := all_listed_pairs_excluded p q m hit
#print axioms tail_count
#print axioms independent_tail_receipt
