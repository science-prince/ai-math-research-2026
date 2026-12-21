import Std

namespace JohnsonFullSymmetry

-- Arithmetic behind the free color-kernel proof.
theorem factor_both_lt (p a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a*b ≤ 2*p-2) : a < p ∧ b < p := by
  have h1 := Nat.mul_le_mul_left a hb
  have h2 := Nat.mul_le_mul_right b ha
  omega

theorem nonregular_factor_small (p a b : Nat) (hp : 2 ≤ p) (hb : 2 ≤ b)
    (h : a*b = 2*p-2) : a < p := by
  have h1 := Nat.mul_le_mul_left a hb
  omega

theorem not_regular_fixed_count (p : Nat) (hp : 5 ≤ p) :
    ¬ (p-2) ∣ (2*p-2) := by
  intro h
  have h2 : (p-2) ∣ (p-2)*2 := ⟨2, rfl⟩
  have h3 := Nat.dvd_sub h h2
  have he : (2*p-2)-(p-2)*2 = 2 := by omega
  rw [he] at h3
  have h4 := Nat.le_of_dvd (by decide : 0 < 2) h3
  omega

-- The first eight transitive degree-17 groups in Hulpke's classification.
def smallOrders : List Nat := [17,34,68,136,272,4080,8160,16320]
theorem no_degree_18 (g : Nat) (hg : g ∈ smallOrders) : ¬ 18 ∣ g := by
  have h : ∀ x ∈ smallOrders, x % 18 ≠ 0 := by decide
  intro hd
  exact (h g hg) (Nat.mod_eq_zero_of_dvd hd)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n
theorem no_degree_19 : ¬ 19 ∣ fact 17 := by decide
theorem jordan_size_gap : fact 17 < fact 20 / 2 := by decide

-- m_4 on F17 has four length-four cycles and the origin fixed.
def cycles : List (List Nat) := [[1,4,16,13],[2,8,15,9],[3,12,14,5],[6,7,11,10]]
def cycleOK (c : List Nat) : Bool :=
  c.length == 4 && (List.zip c (c.drop 1 ++ c.take 1)).all (fun (u,v) => (4*u)%17==v)
theorem multiplier_four_certificate :
    cycles.all cycleOK = true ∧
    cycles.length = 4 ∧
    cycles.flatten.length = 16 ∧
    ((List.range 16).all fun i => cycles.flatten.contains (i+1)) = true ∧
    (4^2)%17 = 16 ∧ (4^4)%17 = 1 := by decide

theorem sylow_count_unique (p c : Nat) (hp : 1 < p)
    (hd : c ∣ p-1) (hm : c % p = 1) : c = 1 := by
  have h := Nat.le_of_dvd (by omega : 0 < p-1) hd
  have hlt : c < p := by omega
  rwa [Nat.mod_eq_of_lt hlt] at hm

-- A point-fixer preserving every factor of a complete matching partition is trivial.
theorem matching_stabilizer_free {V I : Type} (E : I → V → V → Prop)
    (covers : ∀ x y, x ≠ y → ∃ i, E i x y)
    (matching : ∀ i x y z, E i x y → E i x z → y=z)
    (g : V → V)
    (preserve : ∀ i x y, E i x y → E i (g x) (g y))
    (x : V) (hx : g x=x) : ∀ y, g y=y := by
  intro y
  classical
  by_cases h : x=y
  · subst y
    exact hx
  · obtain ⟨i, hi⟩ := covers x y h
    have H := preserve i x y hi
    rw [hx] at H
    exact matching i x (g y) y H hi

end JohnsonFullSymmetry

#print axioms JohnsonFullSymmetry.factor_both_lt
#print axioms JohnsonFullSymmetry.nonregular_factor_small
#print axioms JohnsonFullSymmetry.not_regular_fixed_count
#print axioms JohnsonFullSymmetry.no_degree_18
#print axioms JohnsonFullSymmetry.no_degree_19
#print axioms JohnsonFullSymmetry.jordan_size_gap
#print axioms JohnsonFullSymmetry.multiplier_four_certificate
#print axioms JohnsonFullSymmetry.sylow_count_unique
#print axioms JohnsonFullSymmetry.matching_stabilizer_free
