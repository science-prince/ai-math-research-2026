import Lean

namespace WiderOddSingleton

def orbit (next : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => next (orbit next i n)

theorem orbit_ge (next : Nat → Nat) (gt : ∀ x, x<next x) (i n : Nat) :
    i+n≤orbit next i n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have e := gt (orbit next i n)
    simp only [orbit]; omega

theorem orbit_residue (t next : Nat → Nat) (s i n : Nat)
    (same : ∀ x, t (next x)%s=t x%s) :
    t (orbit next i n)%s=t i%s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [orbit,same,ih]

theorem orbit_cover (t next : Nat → Nat) (s i j : Nat)
    (gt : ∀ x, x<next x)
    (same : ∀ x, t (next x)%s=t x%s)
    (minimal : ∀ x y, x<y → y<next x → t y%s≠t x%s)
    (ij : i≤j) (res : t j%s=t i%s) :
    ∃ n, orbit next i n=j := by
  have go : ∀ n, j<orbit next i n → ∃ k, orbit next i k=j := by
    intro n
    induction n with
    | zero => intro h; simp [orbit] at h; omega
    | succ n ih =>
      intro h
      by_cases g : j<orbit next i n
      · exact ih g
      by_cases e : orbit next i n=j
      · exact ⟨n,e⟩
      have ne := minimal (orbit next i n) j (by omega) (by simpa only [orbit] using h)
      exact False.elim (ne (res.trans (orbit_residue t next s i n same).symm))
  have h := orbit_ge next gt i (j+1)
  exact go (j+1) (by omega)

theorem all_visit_even (t next : Nat → Nat) (s i : Nat)
    (twice : ∀ x, t (next (next x))%(2*s)=t x%(2*s))
    (first : t (next i)%(2*s)=t i%(2*s)) :
    ∀ n, t (orbit next i n)%(2*s)=t i%(2*s) := by
  have p : ∀ n,
      t (orbit next i n)%(2*s)=t i%(2*s) ∧
      t (orbit next i (n+1))%(2*s)=t i%(2*s) := by
    intro n
    induction n with
    | zero => exact ⟨rfl,first⟩
    | succ n ih =>
      exact ⟨ih.2, (twice (orbit next i n)).trans ih.1⟩
  exact fun n => (p n).1

def units (t : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => units t i n + if t (i+n+1)=t (i+n)+1 then 1 else 0

theorem units_mono (t : Nat → Nat) (i a b : Nat) (h : a≤b) :
    units t i a≤units t i b := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a=b+1
    · subst a; exact Nat.le_refl _
    have hh := ih (by omega)
    simp only [units]
    split <;> omega

theorem units_upper (t : Nat → Nat) (i n : Nat) :
    units t i (n+1)≤units t i n+1 := by
  simp only [units]; split <;> omega

theorem units_unbounded (t : Nat → Nat) (i : Nat)
    (cofinal : ∀ x,∃ y≥x,t (y+1)=t y+1) :
    ∀ k,∃ n, k≤units t i n := by
  intro k
  induction k with
  | zero => exact ⟨0,by simp [units]⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨y,hy,ey⟩ := cofinal (i+n)
    let j := y-i
    have eq : i+j=y := by unfold j; omega
    have h := units_mono t i n j (by unfold j; omega)
    have e : units t i (j+1)=units t i j+1 := by simp [units,eq,ey]
    exact ⟨j+1,by omega⟩

theorem units_exact (t : Nat → Nat) (i k : Nat)
    (cofinal : ∀ x,∃ y≥x,t (y+1)=t y+1) :
    ∃ n, units t i n=k := by
  obtain ⟨a,h⟩ := units_unbounded t i cofinal k
  induction a with
  | zero => simp [units] at h; exact ⟨0,by simp [units]; omega⟩
  | succ a ih =>
    by_cases e : k≤units t i a
    · exact ih e
    have q := units_upper t i a
    exact ⟨a+1,by omega⟩

theorem distance_formula (t : Nat → Nat) (i s n : Nat) (_hs : 0<s)
    (step : ∀ x,t (x+1)=t x+1 ∨ t (x+1)=t x+2*s) :
    ∃ w, t (i+n)=t i+units t i n+(2*s)*w := by
  induction n with
  | zero => exact ⟨0,by simp [units]⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    rcases step (i+n) with u | u
    · have e : units t i (n+1)=units t i n+1 := by simp [units,u]
      refine ⟨w,?_⟩
      rw [show i+(n+1)=i+n+1 by omega,u,e,hw]
      omega
    · have ne : t (i+n+1)≠t (i+n)+1 := by omega
      have e : units t i (n+1)=units t i n := by simp [units,ne]
      refine ⟨w+1,?_⟩
      rw [show i+(n+1)=i+n+1 by omega,u,e,hw,Nat.mul_succ]
      omega

/-- Infinitely many horizontal advances and one vertical double step are
incompatible with constant parity on every residue-return orbit. -/
theorem mixed_gap_contradiction
    (t next : Nat → Nat) (s i : Nat) (hs : 0<s)
    (step : ∀ x,t (x+1)=t x+1 ∨ t (x+1)=t x+2*s)
    (cofinal : ∀ x,∃ y≥x,t (y+1)=t y+1)
    (long : t (i+1)=t i+2*s)
    (gt : ∀ x,x<next x)
    (same : ∀ x,t (next x)%s=t x%s)
    (minimal : ∀ x y,x<y → y<next x → t y%s≠t x%s)
    (twice : ∀ x,t (next (next x))%(2*s)=t x%(2*s)) : False := by
  have e0 : t (i+1)%s=t i%s := by
    rw [long, Nat.add_mul_mod_self_right]
  have e1 : next i=i+1 := by
    by_cases h : next i=i+1
    · exact h
    exact False.elim (minimal i (i+1) (by omega) (by have g:=gt i; omega) e0)
  have first : t (next i)%(2*s)=t i%(2*s) := by rw [e1,long,Nat.add_mod]; simp
  obtain ⟨n,hn⟩ := units_exact t i s cofinal
  obtain ⟨w,hw⟩ := distance_formula t i s n hs step
  rw [hn] at hw
  have res : t (i+n)%s=t i%s := by
    rw [hw,show 2*s*w=s*(2*w) by rw [Nat.mul_comm 2 s,Nat.mul_assoc],
        Nat.add_mul_mod_self_left,Nat.add_mod]
    simp
  obtain ⟨r,rr⟩ := orbit_cover t next s i (i+n) gt same minimal (by omega) res
  have eq := all_visit_even t next s i twice first r
  rw [rr,hw,Nat.add_mul_mod_self_left] at eq
  have hm : s<2*s := by omega
  have l := Nat.mod_lt (t i) (by omega : 0<2*s)
  rw [Nat.add_mod,Nat.mod_eq_of_lt hm] at eq
  by_cases h : t i%(2*s)+s<2*s
  · rw [Nat.mod_eq_of_lt h] at eq; omega
  have h2 : t i%(2*s)+s<2*s+2*s := by omega
  have q : (t i%(2*s)+s)%(2*s)=t i%(2*s)+s-2*s := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [q] at eq
  omega

end WiderOddSingleton

#print axioms WiderOddSingleton.orbit_cover
#print axioms WiderOddSingleton.all_visit_even
#print axioms WiderOddSingleton.units_unbounded
#print axioms WiderOddSingleton.units_exact
#print axioms WiderOddSingleton.distance_formula
#print axioms WiderOddSingleton.mixed_gap_contradiction
