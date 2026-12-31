import Init

namespace Green61Audit

-- If the two CRT representatives are below P and their sum is congruent
-- to a target of at least P, the integer quotient never needs to borrow.
theorem nonnegativeCarry (P s a b : Int) (_hP : 0<P) (hs : P≤s)
    (_ha : 0≤a) (_hb : 0≤b) (haP : a<P) (hbP : b<P)
    (hqr : (s-a-b)%P=0) : 0≤s-a-b := by
  by_cases ok : 0≤s-a-b
  · exact ok
  · have hlow : 0 ≤ s-a-b+P := by omega
    have hhi : s-a-b+P<P := by omega
    rw [← Int.add_emod_right (s-a-b) P,
      Int.emod_eq_of_lt hlow hhi] at hqr
    omega

theorem quotientBound (P V q : Nat) (hP : 0<P) (h : P*q≤V) : q≤V/P := by
  exact (Nat.le_div_iff_mul_le hP).2 (by rwa [Nat.mul_comm])

theorem highIndexBound (q U t : Nat) (h : q≤U) : q/t≤U/t :=
  Nat.div_le_div_right h

theorem twoDigits (P t q a b : Nat) :
    (a+P*t*(q/t))+(b+P*(q%t))=a+b+P*q := by
  have hq : t*(q/t)+q%t=q := by rw [Nat.add_comm, Nat.mod_add_div]
  calc
    (a+P*t*(q/t))+(b+P*(q%t)) = a+b+P*(t*(q/t)+q%t) := by
      simp only [Nat.mul_add,Nat.mul_assoc]
      omega
    _ = a+b+P*q := by rw [hq]

-- One step of multiplicative partition: multiply the smaller side by w.
theorem balanceStep (x y w H : Nat) (hxy : x≤y) (hy : y≤H*x)
    (hw : w≤H) (hw0 : 1≤w) : x*w≤H*y ∧ y≤H*(x*w) := by
  constructor
  · calc
      x*w ≤ y*w := Nat.mul_le_mul_right w hxy
      _ ≤ y*H := Nat.mul_le_mul_left y hw
      _ = H*y := Nat.mul_comm _ _
  · refine Nat.le_trans hy (Nat.mul_le_mul_left H ?_)
    have z := Nat.mul_le_mul_left x hw0
    simpa using z

#print axioms nonnegativeCarry
#print axioms quotientBound
#print axioms highIndexBound
#print axioms twoDigits
#print axioms balanceStep

end Green61Audit
