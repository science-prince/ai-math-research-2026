import Lean

namespace A029790PeriodicGrid

/-- The least integer at least a in the r mod g congruence class. -/
def gridPoint (a g r : Nat) : Nat := a + (r+g-a%g)%g

theorem gridPoint_spec (a g r : Nat) (hg : 0 < g) (hr : r < g) :
    a ≤ gridPoint a g r ∧ gridPoint a g r < a+g ∧ gridPoint a g r % g = r := by
  have hm := Nat.mod_lt a hg
  have hm' := Nat.mod_lt (r+g-a%g) hg
  have he : a%g+(r+g-a%g) = r+g := by omega
  unfold gridPoint
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod a g, he, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- A full equally spaced orbit with step g at most one tenth of D
meets every decimal decile of the representatives modulo D. -/
theorem everyDecile (D g r t : Nat) (hg : 0 < g) (hr : r < g) (hD : 10*g ≤ D)
    (ht : t < 10) : ∃ x < D, x%g = r ∧ 10*x/D = t := by
  let a := (t*D+9)/10
  let x := gridPoint a g r
  obtain ⟨ha, hb, hc⟩ := gridPoint_spec a g r hg hr
  change a ≤ x at ha
  change x < a+g at hb
  change x%g = r at hc
  have a₀ : t*D ≤ 10*a := by dsimp only [a]; omega
  have a₁ : 10*a ≤ t*D+9 := by dsimp only [a]; omega
  have hmul : (t+1)*D = t*D+D := by rw [Nat.add_mul, Nat.one_mul]
  have l : t*D ≤ 10*x := by omega
  have u : 10*x < (t+1)*D := by rw [hmul]; omega
  have z : (t+1)*D ≤ 10*D :=
    Nat.mul_le_mul_right D (by omega)
  refine ⟨x, ?_, hc, Nat.div_eq_of_lt_le l u⟩
  omega

/-- In a signed decimal carry recurrence, the digit at an edge is the
decimal decile of the *next* nonnegative residue representative. -/
theorem digitOfCarry (D u v digit : Nat) (hu : u < D)
    (hstep : 10*v = u+D*digit) : 10*v/D = digit := by
  rw [hstep, Nat.mul_comm D digit]
  have hl : digit*D ≤ u+digit*D := by omega
  have hr : u+digit*D < (digit+1)*D := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.div_eq_of_lt_le hl hr

/-- An orbit that covers an entire sufficiently fine residue grid must
emit all ten digits. Class membership, not just the count of visits,
is needed for the premise. -/
theorem periodicOrbitAllDigits (D g r : Nat) (u emit : Nat → Nat) (hg : 0 < g)
    (hr : r < g) (hD : 10*g ≤ D) (hsize : ∀ k, u k < D)
    (hstep : ∀ k, 10*u (k+1) = u k + D*emit k)
    (covers : ∀ x < D, x%g = r → ∃ k, u (k+1) = x) :
    ∀ t < 10, ∃ k, emit k = t := by
  intro t ht
  obtain ⟨x,hx,hm,hd⟩ := everyDecile D g r t hg hr hD ht
  obtain ⟨k,hk⟩ := covers x hx hm
  refine ⟨k,?_⟩
  have he := digitOfCarry D (u k) (u (k+1)) (emit k) (hsize k) (hstep k)
  rw [hk, hd] at he
  omega

#print axioms A029790PeriodicGrid.gridPoint_spec
#print axioms A029790PeriodicGrid.everyDecile
#print axioms A029790PeriodicGrid.digitOfCarry
#print axioms A029790PeriodicGrid.periodicOrbitAllDigits

/-- Factor a phase through an exactly h-point residue grid. -/
theorem phaseDigit (g h r j : Nat) (hg : 0 < g) :
    10*(r+g*j)/(h*g) = ((10*r/g)+10*j)/h := by
  rw [Nat.mul_comm h g, ← Nat.div_div_eq_div_mul, Nat.mul_add, Nat.mul_left_comm 10 g j,
    Nat.add_mul_div_left _ _ hg]

private theorem gridMember (g h r j : Nat) (_hg : 0 < g) (hr : r < g) (hj : j < h) :
    r+g*j < h*g ∧ (r+g*j)%g = r := by
  have hu : (j+1)*g ≤ h*g := Nat.mul_le_mul_right g (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j g] at hu
  refine ⟨by omega,?_⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem phaseLt (g r : Nat) (hg : 0 < g) (hr : r < g) : 10*r/g < 10 :=
  (Nat.div_lt_iff_lt_mul hg).mpr (Nat.mul_lt_mul_of_pos_left hr (by decide))

theorem ninePhases :
    ∀ t a b : Fin 10, a ≠ b → ∃ j : Fin 9,
      (t.val+10*j.val)/9 = a.val ∨ (t.val+10*j.val)/9 = b.val := by decide +kernel

/-- At least nine equally spaced orbit representatives force a hit in any
two distinct decimal digits, although nine need not hit a prescribed single digit. -/
theorem gridHitsTwoDigits (g h r a b : Nat) (hg : 0 < g) (hr : r < g)
    (hh : 9 ≤ h) (ha : a < 10) (hb : b < 10) (hab : a ≠ b) :
    ∃ x < h*g, x%g = r ∧ (10*x/(h*g)=a ∨ 10*x/(h*g)=b) := by
  by_cases hbig : 10 ≤ h
  · have hD : 10*g ≤ h*g := Nat.mul_le_mul_right g hbig
    obtain ⟨x,hx,hmod,hd⟩ := everyDecile (h*g) g r a hg hr hD ha
    exact ⟨x,hx,hmod,Or.inl hd⟩
  · have he : h = 9 := by omega
    subst h
    let t : Fin 10 := ⟨10*r/g, phaseLt g r hg hr⟩
    let fa : Fin 10 := ⟨a,ha⟩
    let fb : Fin 10 := ⟨b,hb⟩
    have hne : fa ≠ fb := fun h => hab (congrArg Fin.val h)
    obtain ⟨j,hj⟩ := ninePhases t fa fb hne
    obtain ⟨hx,hrx⟩ := gridMember g 9 r j.val hg hr j.isLt
    refine ⟨r+g*j.val, hx, hrx, ?_⟩
    rw [phaseDigit g 9 r j.val hg]
    exact hj

def noSeven : List (Nat × Nat) := [(0,8),(1,2),(2,7),(3,8),(5,7),(6,8),(7,8)]

theorem sevenPhases :
    ∀ t a b : Fin 10, (a.val,b.val) ∈ noSeven → ∃ j : Fin 7,
      (t.val+10*j.val)/7 = a.val ∨ (t.val+10*j.val)/7 = b.val := by decide +kernel

theorem gridSevenHitsRestrictedPairs (g r a b : Nat) (hg : 0 < g) (hr : r < g)
    (ha : a < 10) (hb : b < 10) (hab : (a,b) ∈ noSeven) :
    ∃ x < 7*g, x%g = r ∧ (10*x/(7*g)=a ∨ 10*x/(7*g)=b) := by
  let t : Fin 10 := ⟨10*r/g, phaseLt g r hg hr⟩
  let fa : Fin 10 := ⟨a,ha⟩
  let fb : Fin 10 := ⟨b,hb⟩
  obtain ⟨j,hj⟩ := sevenPhases t fa fb hab
  obtain ⟨hx,hrx⟩ := gridMember g 7 r j.val hg hr j.isLt
  refine ⟨r+g*j.val, hx, hrx, ?_⟩
  rw [phaseDigit g 7 r j.val hg]
  exact hj

/-- A rational numerator orbit is supplied as the explicit grid-covering
premise, typically by the order of a prime-power multiplier. -/
theorem periodicOrbitHitsTwo (g h r a b : Nat) (u emit : Nat → Nat)
    (hg : 0 < g) (hr : r < g) (hh : 9 ≤ h)
    (ha : a < 10) (hb : b < 10) (hab : a ≠ b)
    (hsize : ∀ k, u k < h*g)
    (hstep : ∀ k, 10*u (k+1) = u k + (h*g)*emit k)
    (covers : ∀ x < h*g, x%g = r → ∃ k, u (k+1) = x) :
    ∃ k, emit k = a ∨ emit k = b := by
  obtain ⟨x,hx,hm,hd⟩ := gridHitsTwoDigits g h r a b hg hr hh ha hb hab
  obtain ⟨k,hk⟩ := covers x hx hm
  have he := digitOfCarry (h*g) (u k) (u (k+1)) (emit k) (hsize k) (hstep k)
  rw [hk] at he
  rw [he] at hd
  exact ⟨k,hd⟩

theorem periodicOrbitSeven (g r a b : Nat) (u emit : Nat → Nat)
    (hg : 0 < g) (hr : r < g) (ha : a < 10) (hb : b < 10)
    (hab : (a,b) ∈ noSeven) (hsize : ∀ k, u k < 7*g)
    (hstep : ∀ k, 10*u (k+1) = u k + (7*g)*emit k)
    (covers : ∀ x < 7*g, x%g = r → ∃ k, u (k+1) = x) :
    ∃ k, emit k = a ∨ emit k = b := by
  obtain ⟨x,hx,hm,hd⟩ := gridSevenHitsRestrictedPairs g r a b hg hr ha hb hab
  obtain ⟨k,hk⟩ := covers x hx hm
  have he := digitOfCarry (7*g) (u k) (u (k+1)) (emit k) (hsize k) (hstep k)
  rw [hk] at he
  rw [he] at hd
  exact ⟨k,hd⟩

#print axioms A029790PeriodicGrid.phaseDigit
#print axioms A029790PeriodicGrid.ninePhases
#print axioms A029790PeriodicGrid.gridHitsTwoDigits
#print axioms A029790PeriodicGrid.sevenPhases
#print axioms A029790PeriodicGrid.gridSevenHitsRestrictedPairs
#print axioms A029790PeriodicGrid.periodicOrbitHitsTwo
#print axioms A029790PeriodicGrid.periodicOrbitSeven

end A029790PeriodicGrid
