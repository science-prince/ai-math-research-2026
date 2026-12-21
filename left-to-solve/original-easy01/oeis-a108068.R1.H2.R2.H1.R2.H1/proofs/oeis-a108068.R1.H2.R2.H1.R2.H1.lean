import OMAReductions.R_oeis_a108068_R1_H2_R2_H1_R2

-- Proof of step oeis-a108068.R1.H2.R2.H1.R2.H1
-- Exact converse of `OMA.R_oeis_a108068_R1_H2_R2.binomial_step`.

theorem OMA.solution : OMA.R_oeis_a108068_R1_H2_R2_H1_R2.H1 := by
  intro a b c d _ hac _ hdb hlen hcho
  have h1 : (b - d).factorial * b.choose (b - d) = (c - a).factorial * c.choose (c - a) := by
    have hmul := congrArg ((b - d).factorial * ·) hcho
    rw [← mul_assoc, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hlen.le] at hmul
    exact hmul
  have h2 : (d + 1).ascFactorial (b - d) = (a + 1).ascFactorial (c - a) := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.add_sub_of_le hdb.le, Nat.add_sub_of_le hac.le]
    exact h1
  have h3 := congrArg (fun x => a.factorial * d.factorial * x) h2
  rw [mul_assoc, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hdb.le,
    mul_right_comm, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hac.le] at h3
  exact h3
