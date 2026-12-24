import Std
namespace GolfBiplane
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem mod3_two_square :
    ∀ a b : Fin 3, (b.val*b.val)%3 = (2*(a.val*a.val))%3 →
      a.val = 0 ∧ b.val = 0 := by decide

theorem mod3_square_zero : ∀ a : Fin 3, (a.val*a.val)%3 = 0 → a.val = 0 := by decide

theorem triple_sq (a : Nat) : (3*a)*(3*a) = 9*(a*a) := by
  rw [Nat.mul_mul_mul_comm]

theorem mod3_all_zero (x y z : Nat) (h : z*z = 6*(x*x)+2*(y*y)) :
    x%3 = 0 ∧ y%3 = 0 ∧ z%3 = 0 := by
  have hr := congrArg (· % 3) h
  have h6 : (6*(x*x)) % 3 = 0 := by omega
  rw [Nat.add_mod, h6, Nat.zero_add, Nat.mod_mod] at hr
  have hmod : ((z%3)*(z%3))%3 = (2*((y%3)*(y%3)))%3 := by
    rw [← Nat.mul_mod z z 3]
    calc
      z*z%3 = (2*(y*y))%3 := hr
      _ = ((2%3)*((y*y)%3))%3 := Nat.mul_mod _ _ _
      _ = ((2%3)*((y%3)*(y%3)%3))%3 :=
        congrArg (fun n : Nat => ((2%3)*n)%3) (Nat.mul_mod y y 3)
      _ = (2*((y%3)*(y%3)))%3 := (Nat.mul_mod _ _ _).symm
  have hzero := mod3_two_square ⟨y%3,Nat.mod_lt _ (by decide)⟩ ⟨z%3,Nat.mod_lt _ (by decide)⟩ hmod
  have hy : y%3 = 0 := hzero.1
  have hz : z%3 = 0 := hzero.2
  have ey : y = 3*(y/3) := by omega
  have ez : z = 3*(z/3) := by omega
  have eys : y*y=9*((y/3)*(y/3)) :=
    (congrArg (fun a : Nat => a*a) ey).trans (triple_sq _)
  have ezs : z*z=9*((z/3)*(z/3)) :=
    (congrArg (fun a : Nat => a*a) ez).trans (triple_sq _)
  rw [eys,ezs] at h
  have hx3 : (x*x)%3 = 0 := by omega
  have hx3' : ((x%3)*(x%3))%3 = 0 := by rw [← Nat.mul_mod]; exact hx3
  exact ⟨mod3_square_zero ⟨x%3,Nat.mod_lt _ (by decide)⟩ hx3',hy,hz⟩

theorem no_biplane29_equation_nat (x y z : Nat) (h : z*z = 6*(x*x)+2*(y*y)) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  generalize hn : x+y+z = n
  induction n using Nat.strongRecOn generalizing x y z with
  | ind n ih =>
    by_cases hn0 : n = 0
    · omega
    obtain ⟨hx,hy,hz⟩ := mod3_all_zero x y z h
    have ex : x = 3*(x/3) := by omega
    have ey : y = 3*(y/3) := by omega
    have ez : z = 3*(z/3) := by omega
    have exs := (congrArg (fun a : Nat => a*a) ex).trans (triple_sq _)
    have eys := (congrArg (fun a : Nat => a*a) ey).trans (triple_sq _)
    have ezs := (congrArg (fun a : Nat => a*a) ez).trans (triple_sq _)
    rw [exs,eys,ezs] at h
    have hrec : (z/3)*(z/3) = 6*((x/3)*(x/3))+2*((y/3)*(y/3)) := by omega
    obtain ⟨ha,hb,hc⟩ := ih (x/3+y/3+z/3) (by omega) (x/3) (y/3) (z/3) hrec rfl
    omega

theorem no_biplane29_equation (x y z : Int) (h : z*z = 6*(x*x)+2*(y*y)) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hn : z.natAbs*z.natAbs = 6*(x.natAbs*x.natAbs)+2*(y.natAbs*y.natAbs) := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add, Int.natCast_mul]
    have hs (a : Int) : (↑a.natAbs : Int) * ↑a.natAbs = a*a := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    simp only [hs]
    exact h
  obtain ⟨hx,hy,hz⟩ := no_biplane29_equation_nat _ _ _ hn
  exact ⟨Int.natAbs_eq_zero.mp hx,Int.natAbs_eq_zero.mp hy,Int.natAbs_eq_zero.mp hz⟩

/-- Player p encodes (p / 7, p % 7). -/
def groupOf (t p : Nat) : Nat := (p%7+t*(p/7))%7

theorem seven_groups_of_six :
    ∀ t a : Fin 7, (List.range 42).countP (fun p => groupOf t.val p == a.val) = 6 := by
  decide

theorem players_never_repeat :
    ∀ p q : Fin 42, p ≠ q →
      (List.range 7).countP (fun t => groupOf t p.val == groupOf t q.val) ≤ 1 := by
  decide

theorem counting_upper (r : Nat) (h : r*5 ≤ 41) : r ≤ 8 := by omega

theorem form22_nonsquare (x : Nat) : x*x ≠ 5 := by
  intro h
  have hx : x ≤ 2 := by
    by_cases hs : x ≤ 2
    · exact hs
    · have h3 : 3 ≤ x := by omega
      have hh := Nat.mul_le_mul h3 h3
      omega
  have hx3 : x < 3 := Nat.lt_succ_of_le hx
  exact (show ∀ a : Fin 3, a.val*a.val ≠ 5 from by decide) ⟨x,hx3⟩ h

/-- The independent cycle-lattice proof would require this square. -/
theorem lattice_det_nonsquare (x : Nat) : x*x ≠ 8^15 := by
  intro h
  have hv : x*x = 35184372088832 := h
  by_cases hx : x ≤ 5931641
  · have hh := Nat.mul_le_mul hx hx
    omega
  · have h2 : 5931642 ≤ x := by omega
    have hh := Nat.mul_le_mul h2 h2
    omega

#print axioms lattice_det_nonsquare
#print axioms mod3_two_square
#print axioms mod3_square_zero
#print axioms triple_sq
#print axioms mod3_all_zero
#print axioms no_biplane29_equation_nat
#print axioms no_biplane29_equation
#print axioms seven_groups_of_six
#print axioms players_never_repeat
#print axioms counting_upper
#print axioms form22_nonsquare
end GolfBiplane
