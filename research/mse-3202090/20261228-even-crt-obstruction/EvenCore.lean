import Lean.Elab.Tactic.Omega

namespace CubicEven

theorem cube_mod_three (a : Nat) : a^3%3 = a%3 := by
  rw [Nat.pow_mod]
  have ha : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  rcases ha with h|h|h <;> rw [h] <;> decide

theorem square_mod_three (a : Nat) (ha : a%3 ≠ 0) : a^2%3 = 1 := by
  rw [Nat.pow_mod]
  have h : a%3 = 1 ∨ a%3 = 2 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem oddSquare_mod_eight (a : Nat) (ha : a%2 = 1) : a^2%8 = 1 := by
  rw [Nat.pow_mod]
  have h8 : (a%8)%2 = 1 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 8)).trans ha
  have h : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem evenPower_mod_three (q s : Nat) (hq : q%3 ≠ 0) :
    q^(2*s)%3 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, square_mod_three q hq, Nat.one_pow]

theorem evenPower_mod_eight (q s : Nat) (hq : q%2 = 1) :
    q^(2*s)%8 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, oddSquare_mod_eight q hq, Nat.one_pow]

theorem oddCube_mod_eight (p : Nat) (hp : p%2 = 1) :
    p^3%8 = p%8 := by
  rw [show 3=2+1 by decide, Nat.pow_succ, Nat.mul_mod, oddSquare_mod_eight p hp]
  simp only [Nat.one_mul, Nat.mod_mod]

theorem even_requires_q_one_mod24 (p q s : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hqn : q%3 ≠ 0) (he : p^3+q = q^(2*s)+p) : q%24=1 := by
  have h3 := congrArg (· % 3) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), cube_mod_three, evenPower_mod_three q s hqn] at h3
  have a3 : q%3=1 := by omega
  have h8 := congrArg (· % 8) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), oddCube_mod_eight p hp, evenPower_mod_eight q s hq] at h8
  have a8 : q%8=1 := by omega
  rw [← Nat.mod_mod_of_dvd q (by decide : 3 ∣ 24)] at a3
  rw [← Nat.mod_mod_of_dvd q (by decide : 8 ∣ 24)] at a8
  omega

theorem even_requires_q_one_mod24_of_prime (p q s : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hprimediv : 3 ∣ q → q=3) (he : p^3+q = q^(2*s)+p) : q%24=1 := by
  have h8 := congrArg (· % 8) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), oddCube_mod_eight p hp, evenPower_mod_eight q s hq] at h8
  have a8 : q%8=1 := by omega
  have hqn : q%3 ≠ 0 := by
    intro hz
    have h := hprimediv (Nat.dvd_iff_mod_eq_zero.mpr hz)
    rw [h] at a8
    contradiction
  exact even_requires_q_one_mod24 p q s hp hq hqn he

theorem twoPower_not_zero_mod3 (d : Nat) :
    2^d%3=1 ∨ 2^d%3=2 := by
  induction d with
  | zero => exact Or.inl (by decide)
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h|h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h])

theorem fermat_shape_excluded (p q s d : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hprimediv : 3 ∣ q → q=3) (he : p^3+q=q^(2*s)+p) (shape : q=2^d+1) : False := by
  have h := even_requires_q_one_mod24_of_prime p q s hp hq hprimediv he
  have h3 := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 24)
  rw [h] at h3
  have a3 : q%3=1 := h3.symm
  rw [shape, Nat.add_mod] at a3
  rcases twoPower_not_zero_mod3 d with H|H <;> rw [H] at a3 <;> contradiction

#print axioms even_requires_q_one_mod24_of_prime
#print axioms fermat_shape_excluded

end CubicEven
