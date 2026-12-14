import Sieve
open F22 R19
namespace VerifiedTen
def iter (m : Nat) : Nat → Nat
| 0 => 2 % m
| k+1 => (iter m k)^5 % m

theorem iter_def (m k : Nat) : iter m k = 2^(5^k) % m := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter, ih, ← Nat.pow_mod, ← Nat.pow_mul, Nat.pow_succ 5]

theorem necessary (k : Nat) (hp : Pr (M k)) (h : 2 < M k) :
    iter (M k) k = 32 % (M k) := by
  have h2 : ¬ M k ∣ 2 := fun hd => Nat.not_le_of_gt h (Nat.le_of_dvd (by decide) hd)
  have he := fermat hp h2
  have a : 5^k=(M k-1)*4+5 := by rw [rep];omega
  rw [iter_def, a, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2^(M k-1)), he, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1<M k), Nat.one_mul, Nat.mod_mod]
end VerifiedTen
