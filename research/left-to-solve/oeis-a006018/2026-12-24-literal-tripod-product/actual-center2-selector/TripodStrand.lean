
import Lean
set_option warningAsError true
set_option maxHeartbeats 300000

namespace TripodStrand

def Long (g : Int → Int) (s x : Int) : Prop := g x = x+s

def Menu (g f : Int → Int) (s x : Int) : Prop :=
  g x = x-s ∨ g x = f x ∨ g x = x+s

theorem recurrence {g f : Int → Int} {s x : Int}
    (hs : 0 < s) (lo : x-s < f x) (hi : f x < x+s)
    (invG : ∀ z, g (g z) = z) (invF : f (f x) = x)
    (atX : Menu g f s x) (atF : Menu g f s (f x))
    (used : Long g s x → g (f x) < x) :
    Long g s x ↔ Long g s (f x-s) ∧ ¬ Long g s (x-s) := by
  unfold Long at *
  constructor
  · intro h
    have hu := used h
    have e : g (f x) = f x-s := by
      rcases atF with a | b | c
      · exact a
      · rw [b,invF] at hu
        omega
      · omega
    have back := invG (f x)
    rw [e] at back
    refine ⟨by omega,?_⟩
    intro y
    have y' : g (x-s) = x := by omega
    have v := invG (x-s)
    rw [y'] at v
    omega
  · rintro ⟨a,b⟩
    rcases atX with u | v | w
    · have back := invG x
      rw [u] at back
      exact False.elim (b (by omega))
    · have a' : g (f x-s) = f x := by omega
      have n := congrArg g a'
      rw [invG] at n
      have e : g (f x)=x := by rw [←v,invG]
      omega
    · exact w

theorem row_preemption {g f : Int → Int} {s x : Int}
    (inv : ∀ z, g (g z) = z) (bound : f x < x+s)
    (mex : ∀ y < g x, y=f x → ∃ z < x, g z=y)
    (h : Long g s x) : g (f x) < x := by
  have e : g x = x+s := h
  obtain ⟨z,hz,hz'⟩ := mex (f x) (e.symm ▸ bound) rfl
  have b := inv z
  rw [hz'] at b
  exact b.symm ▸ hz

theorem no_restart {g f : Int → Int} {s x : Int}
    (h : Long g s x ↔ Long g s (f x-s) ∧ ¬ Long g s (x-s))
    (dead : ¬ Long g s (f x-s)) : ¬ Long g s x :=
  fun h' => dead ((h.mp h').1)

theorem kill_from_preserved_history {g f : Int → Int} {s x : Int}
    (h : Long g s x ↔ Long g s (f x-s) ∧ ¬ Long g s (x-s))
    (other_live : Long g s (x-s)) : ¬ Long g s x :=
  fun h' => (h.mp h').2 other_live

def Legal2 (C : Nat → Nat → Nat) (i j v : Nat) : Prop :=
  (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)

def Border2 (i : Nat) : Nat := if i=0 then 2 else if i=2 then 0 else i

def Spec2 (C : Nat → Nat → Nat) : Prop :=
  (∀ i, C 0 i = Border2 i ∧ C i 0 = Border2 i) ∧
    ∀ i j, 0 < i → 0 < j →
      Legal2 C i j (C i j) ∧ ∀ v, Legal2 C i j v → C i j ≤ v

theorem center2_first_cells {C : Nat → Nat → Nat} (h : Spec2 C) :
    C 1 1 = 0 ∧ C 1 2 = 2 := by
  have c10 : C 1 0 = 1 := by exact (h.1 1).2
  have c01 : C 0 1 = 1 := by exact (h.1 1).1
  have c02 : C 0 2 = 0 := by exact (h.1 2).1
  have high11 := (h.2 1 1 (by decide) (by decide)).2 0
  have good0 : Legal2 C 1 1 0 := by
    constructor
    · intro a ha
      have e : a=0 := by omega
      rw [e,c01]; decide
    · intro b hb
      have e : b=0 := by omega
      rw [e,c10]; decide
  have c11 : C 1 1 = 0 := by have t := high11 good0; omega
  have high12 := (h.2 1 2 (by decide) (by decide)).2 2
  have good2 : Legal2 C 1 2 2 := by
    constructor
    · intro a ha
      have e : a=0 := by omega
      rw [e,c02]; decide
    · intro b hb
      have e : b=0 ∨ b=1 := by omega
      rcases e with e | e
      · rw [e,c10]; decide
      · rw [e,c11]; decide
  have no0 := (h.2 1 2 (by decide) (by decide)).1.1 0 (by decide)
  rw [c02] at no0
  have no1 := (h.2 1 2 (by decide) (by decide)).1.2 0 (by decide)
  rw [c10] at no1
  have bound := high12 good2
  exact ⟨c11,by omega⟩

theorem column_injective_past_zero {C : Nat → Nat → Nat} (h : Spec2 C)
    {j a b : Nat} (hj : 0 < j) (e : C a j = C b j) : a=b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact False.elim ((h.2 b j (by omega) hj).1.1 a lt e)
  · exact eq
  · exact False.elim ((h.2 a j (by omega) hj).1.1 b gt e.symm)

theorem center2_fixed_incidences {C : Nat → Nat → Nat} (h : Spec2 C)
    {i j : Nat} (hi : 0 < i) :
    C i j = j ↔ (i=1 ∧ j=2) ∨ (i=2 ∧ j=0) := by
  have c12 := (center2_first_cells h).2
  constructor
  · intro eq
    by_cases z : j=0
    · subst j
      rw [(h.1 i).2] at eq
      unfold Border2 at eq
      have nz : i≠0 := by omega
      by_cases two : i=2
      · exact Or.inr ⟨two,rfl⟩
      · rw [if_neg nz,if_neg two] at eq
        omega
    · by_cases t : j=2
      · subst j
        have e : C i 2 = C 1 2 := eq.trans c12.symm
        exact Or.inl ⟨column_injective_past_zero h (by decide) e,rfl⟩
      · have h0 : C 0 j=j := by rw [(h.1 j).1]; simp [Border2,z,t]
        have e := column_injective_past_zero h (by omega : 0<j) (eq.trans h0.symm)
        omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact c12
    · exact (h.1 2).2

theorem prefix_crossing_parity (cut fixed inside across : Nat)
    (count : cut = fixed + 2*inside + across) : (fixed+across)%2=cut%2 := by omega

def Triangle : Nat → Nat
  | 0 => 0
  | n+1 => Triangle n + (n+1)

theorem triangle_twice (H : Nat) : 2 * Triangle H = H*(H+1) := by
  induction H with
  | zero => rfl
  | succ n ih =>
    change 2*(Triangle n+(n+1))=(n+1)*(n+1+1)
    calc
      2*(Triangle n+(n+1)) = n*(n+1)+2*(n+1) := by rw [Nat.mul_add,ih]
      _ = (n+2)*(n+1) := (Nat.add_mul _ _ _).symm
      _ = (n+1)*(n+1+1) := Nat.mul_comm _ _

theorem center2_possible_band_radius (H cut paired : Nat)
    (counts : 2*H*cut = 2+2*paired+Triangle H) : H%4=0 ∨ H%4=3 := by
  rw [Nat.mul_assoc] at counts
  have lt : H%4 < 4 := Nat.mod_lt _ (by decide)
  have h0 : (2*Triangle H)%4=0 := by omega
  rw [triangle_twice,Nat.mul_mod H (H+1) 4,Nat.add_mod H 1 4] at h0
  have ne1 : H%4≠1 := by intro e; rw [e] at h0; omega
  have ne2 : H%4≠2 := by intro e; rw [e] at h0; omega
  omega

theorem target_triangle_even (k : Nat) : Triangle (4*k+3)%2=0 := by
  have h := congrArg (fun x : Nat => x%4) (triangle_twice (4*k+3))
  have z : (4*k+3)%4=3 := by omega
  have w : (4*k+3+1)%4=0 := by omega
  rw [Nat.mul_mod (4*k+3) (4*k+3+1) 4,z,w] at h
  omega

theorem surviving_strand_parity (actual ideal plus minus : Nat)
    (signed : actual+minus=ideal+plus) :
    (plus+minus)%2=(actual+ideal)%2 := by omega

theorem target_even_survivors (cut actual ideal plus minus prior k paired : Nat)
    (earlier : 2*(4*k+3)*cut = cut + 2 + 2*paired + prior)
    (full : prior+ideal=Triangle (4*k+3))
    (rowParity : actual%2=cut%2)
    (signed : actual+minus=ideal+plus)
    : (plus+minus)%2=0 := by
  rw [Nat.mul_assoc] at earlier
  have ht := target_triangle_even k
  have h1 := surviving_strand_parity actual ideal plus minus signed
  omega

#print axioms recurrence
#print axioms row_preemption
#print axioms no_restart
#print axioms kill_from_preserved_history
#print axioms center2_first_cells
#print axioms center2_fixed_incidences
#print axioms prefix_crossing_parity
#print axioms triangle_twice
#print axioms center2_possible_band_radius
#print axioms target_triangle_even
#print axioms surviving_strand_parity
#print axioms target_even_survivors

end TripodStrand
