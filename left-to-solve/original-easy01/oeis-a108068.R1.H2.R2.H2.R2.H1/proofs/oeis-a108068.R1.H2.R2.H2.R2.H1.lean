import OMAReductions.R_oeis_a108068_R1_H2_R2_H2_R2

-- Proof of OMA.R_oeis_a108068_R1_H2_R2_H2_R2.H1:
-- Converse of OMA.R_oeis_a108068_R1_H2_R2.binomial_step.

theorem OMA.solution : OMA.R_oeis_a108068_R1_H2_R2_H2_R2.H1 := by
  intro a b c d _ha hac _hcd hdb hlen hch
  have h1 :
      (b - d).factorial * b.choose (b - d) = (c - a).factorial * c.choose (c - a) := by
    calc (b - d).factorial * b.choose (b - d)
        = (b - d).factorial *
            ((b - d + 1).ascFactorial (c - a - (b - d)) * c.choose (c - a)) := by
          rw [hch]
      _ = ((b - d).factorial * (b - d + 1).ascFactorial (c - a - (b - d))) *
            c.choose (c - a) := by
          rw [mul_assoc]
      _ = (b - d + (c - a - (b - d))).factorial * c.choose (c - a) := by
          rw [Nat.factorial_mul_ascFactorial]
      _ = (c - a).factorial * c.choose (c - a) := by
          rw [Nat.add_sub_of_le hlen.le]
  have hex : (d + 1).ascFactorial (b - d) = (a + 1).ascFactorial (c - a) := by
    have hL := Nat.ascFactorial_eq_factorial_mul_choose d (b - d)
    have hR := Nat.ascFactorial_eq_factorial_mul_choose a (c - a)
    rw [Nat.add_sub_of_le hdb.le] at hL
    rw [Nat.add_sub_of_le hac.le] at hR
    rw [hL, hR, h1]
  calc a.factorial * b.factorial
      = a.factorial * (d + (b - d)).factorial := by
        rw [Nat.add_sub_of_le hdb.le]
    _ = a.factorial * (d.factorial * (d + 1).ascFactorial (b - d)) := by
        rw [Nat.factorial_mul_ascFactorial]
    _ = d.factorial * (a.factorial * (d + 1).ascFactorial (b - d)) := by
        ring
    _ = d.factorial * (a.factorial * (a + 1).ascFactorial (c - a)) := by
        rw [hex]
    _ = d.factorial * (a + (c - a)).factorial := by
        rw [Nat.factorial_mul_ascFactorial]
    _ = c.factorial * d.factorial := by
        rw [Nat.add_sub_of_le hac.le, mul_comm]
