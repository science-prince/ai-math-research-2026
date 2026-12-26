import FibECPP.Core
namespace Fib67Check
set_option maxRecDepth 60000
set_option maxHeartbeats 2500000
private theorem small_3 : Nat.Prime 3 := by
  apply checkedLucas 3 2 [(2, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact Nat.prime_two
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide +kernel
private theorem small_5 : Nat.Prime 5 := by
  apply checkedLucas 5 2 [(2, 2)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact Nat.prime_two
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide +kernel
private theorem small_7 : Nat.Prime 7 := by
  apply checkedLucas 7 3 [(2, 1), (3, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
private theorem small_13 : Nat.Prime 13 := by
  apply checkedLucas 13 2 [(2, 2), (3, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
private theorem small_17 : Nat.Prime 17 := by
  apply checkedLucas 17 3 [(2, 4)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact Nat.prime_two
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide +kernel
private theorem small_29 : Nat.Prime 29 := by
  apply checkedLucas 29 2 [(2, 2), (7, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_7
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
private theorem small_37 : Nat.Prime 37 := by
  apply checkedLucas 37 2 [(2, 2), (3, 2)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
private theorem small_163 : Nat.Prime 163 := by
  apply checkedLucas 163 2 [(2, 1), (3, 4)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
private theorem small_50177 : Nat.Prime 50177 := by
  apply checkedLucas 50177 3 [(2, 10), (7, 2)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_7
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
private theorem small_658140211 : Nat.Prime 658140211 := by
  apply checkedLucas 658140211 3 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (163, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
    · rw [h]; exact small_5
    · rw [h]; exact small_7
    · rw [h]; exact small_13
    · rw [h]; exact small_17
    · rw [h]; exact small_29
    · rw [h]; exact small_163
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
private theorem small_1558476019649 : Nat.Prime 1558476019649 := by
  apply checkedLucas 1558476019649 6 [(2, 6), (37, 1), (658140211, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_37
    · rw [h]; exact small_658140211
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
private theorem small_4222781166848105143 : Nat.Prime 4222781166848105143 := by
  apply checkedLucas 4222781166848105143 3 [(2, 1), (3, 3), (50177, 1), (1558476019649, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
    · rw [h]; exact small_50177
    · rw [h]; exact small_1558476019649
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
theorem terminalPrime : Nat.Prime 4222781166848105143 := small_4222781166848105143
#print axioms terminalPrime
end Fib67Check
