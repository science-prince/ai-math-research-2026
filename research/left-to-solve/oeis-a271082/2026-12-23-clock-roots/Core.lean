
import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

namespace CollatzClock
def remE (s z : Int) : List (Int × Int) → Int
  | [] => -s
  | (t, _) :: tail => s*z^tail.length + remE (s*t) z tail
def quo (x s z : Int) : List (Int × Int) → Int
  | [] => 0
  | (t,y) :: tail => s*x*z^tail.length + quo y (s*t) z tail
def stopped (x : Int) : List (Int × Int) → Prop
  | [] => x = 1
  | (t,y) :: tail => t*y = 3*x+1 ∧ stopped y tail

theorem quotient_factor (x s z : Int) (steps : List (Int × Int))
    (h : stopped x steps) :
    s*x*z^steps.length + remE s z steps = (z-3)*quo x s z steps := by
  induction steps generalizing x s with
  | nil =>
    simp [stopped] at h
    simp [h, remE, quo]
    omega
  | cons ent tail ih =>
    rcases ent with ⟨t,y⟩
    simp only [stopped] at h
    have hh := ih y (s*t) h.2
    simp only [List.length_cons, Int.pow_succ, remE, quo]
    grind

theorem bound_expansion (x : Nat) :
    (3*x+1)^6 * x + (1701*x^5 + 1890*x^4 + 945*x^3 + 252*x^2 + 35*x + 2)
      = x*(3*x)^6 + 2*(3*x+1)^6 := by
  grind

def mult (n : Nat) : Nat :=
  if n%9 = 1 then 256 else if n%9 = 2 then 128 else if n%9 = 4 then 64
  else if n%9 = 5 then 512 else if n%9 = 7 then 16 else 32

def prev (n : Nat) : Nat := (mult n*n-1)/3

theorem prev_basic (n : Nat) (hp : 0<n) (hn : n%3 ≠ 0) :
    mult n*n = 3*prev n+1 ∧ prev n%2=1 ∧ prev n%3=1 ∧ 5*n≤prev n := by
  unfold prev mult
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega


theorem positive_growth_step (x : Nat) (hx : 2 ≤ x) :
    (3*x+1)^6*(x-2) ≤ (3*x)^6*x := by
  let p := (3*x+1)^6
  let q := 1701*x^5 + 1890*x^4 + 945*x^3 + 252*x^2 + 35*x + 2
  have he : p*x + q = (3*x)^6*x + p*2 := by
    have he := bound_expansion x
    simpa [p, q, Nat.mul_comm] using he
  have h1 : p*(x-2)+p*2=p*x := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hx]
  change p*(x-2) ≤ (3*x)^6*x
  omega

theorem cross_le (x y : Nat) (hxy : y ≤ x) :
    (3*x+1)*(3*y) ≤ (3*y+1)*(3*x) := by
  have e1 : (3*x+1)*(3*y)= (3*x)*(3*y)+3*y := by grind
  have e2 : (3*y+1)*(3*x)= (3*x)*(3*y)+3*x := by grind
  omega

theorem uniform_step (x y : Nat) (hy : 2 < y) (hxy : y ≤ x) :
    (3*x+1)^6*(y-2) ≤ (3*x)^6*y := by
  have e : (3*x+1)^6*(3*y)^6 ≤ (3*y+1)^6*(3*x)^6 := by
    simpa only [← Nat.mul_pow] using Nat.pow_le_pow_left (cross_le x y hxy) 6
  have h1 := Nat.mul_le_mul_right (y-2) e
  have h2 := Nat.mul_le_mul_left ((3*x)^6) (positive_growth_step y (by omega))
  have hm : 0 < (3*y)^6 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right (c := (3*y)^6) _ hm
  calc
    _ = ((3*x+1)^6*(3*y)^6) * (y-2) := by grind
    _ ≤ ((3*y+1)^6*(3*x)^6) * (y-2) := h1
    _ = (3*x)^6*((3*y+1)^6*(y-2)) := by grind
    _ ≤ (3*x)^6*((3*y)^6*y) := h2
    _ = _ := by grind

def prodFromZero (u : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => u k * prodFromZero u k

theorem sixth_product_bound (xs : Nat → Nat) (k : Nat)
    (hs : ∀ j, j<k → 2*j+3 ≤ xs j) :
    prodFromZero (fun j => (3*xs j+1)^6) k ≤
      prodFromZero (fun j => (3*xs j)^6) k * (2*k+1) := by
  induction k with
  | zero => simp [prodFromZero]
  | succ k ih =>
    have hi := ih (fun j hj => hs j (by omega))
    have hh := uniform_step (xs k) (2*k+3) (by omega) (hs k (by omega))
    simp only [prodFromZero]
    let u := prodFromZero (fun j => (3*xs j+1)^6) k
    let v := prodFromZero (fun j => (3*xs j)^6) k
    let a := (3*xs k+1)^6
    let b := (3*xs k)^6
    change a*u ≤ (b*v)*(2*(k+1)+1)
    have h1 : a*(2*k+1) ≤ b*(2*k+3) := by
      have he : 2*k+3-2=2*k+1 := by omega
      simpa [a,b,he] using hh
    calc
      a*u ≤ a*(v*(2*k+1)) := Nat.mul_le_mul_left a hi
      _ = (a*(2*k+1))*v := by grind
      _ ≤ (b*(2*k+3))*v := Nat.mul_le_mul_right v h1
      _ = _ := by grind

def expPick (n : Nat) : Nat :=
  if n%9=1 then 8 else if n%9=2 then 7 else if n%9=4 then 6
  else if n%9=5 then 9 else if n%9=7 then 4 else 5

theorem mult_pow (n : Nat) : mult n=2^expPick n := by
  by_cases h1 : n%9=1
  · simp [mult, expPick, *]
  by_cases h2 : n%9=2
  · simp [mult, expPick, *]
  by_cases h4 : n%9=4
  · simp [mult, expPick, *]
  by_cases h5 : n%9=5
  · simp [mult, expPick, *]
  by_cases h7 : n%9=7
  · simp [mult, expPick, *]
  · simp [mult, expPick, *]

theorem expPick_positive (n : Nat) : 4 ≤ expPick n := by
  unfold expPick
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

def back : Nat → Nat
  | 0 => 1
  | n+1 => prev (back n)

theorem back_good (n : Nat) : 5^n ≤ back n ∧ back n%2=1 ∧ back n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < back n := by omega
    have hg := prev_basic (back n) hp (by omega)
    simp only [back, Nat.pow_succ]
    refine ⟨?_, hg.2.1, hg.2.2.1⟩
    calc
      _ = 5 * 5^n := by grind
      _ ≤ 5 * back n := Nat.mul_le_mul_left 5 ih.1
      _ ≤ _ := hg.2.2.2

theorem back_step (n : Nat) :
    3*back (n+1)+1=(2^expPick (back n))*back n := by
  have hg := back_good n
  have hp : 0 < back n := by omega
  have hh := (prev_basic (back n) hp (by omega)).1
  simpa [back,mult_pow] using hh.symm

theorem back_no_extra_division (n : Nat) :
    ¬2^(expPick (back n)+1) ∣ 3*back (n+1)+1 := by
  rw [back_step, Nat.pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))]
  have hg := (back_good n).2.1
  omega

theorem no_predecessor_three (x t : Nat) : t*3≠3*x+1 := by omega

theorem positive_outer_ratio (x s y : Nat) (hx : 7≤x) (hs : 0<s)
    (hy : y=s*(3*x+1)) : 3*s*x < y ∧ 7*y ≤ 22*s*x := by
  rw [hy]
  constructor
  · have he : s*(3*x+1)=3*s*x+s := by grind
    omega
  · have h1 : 7*(3*x+1) ≤ 22*x := by omega
    have h2 := Nat.mul_le_mul_left s h1
    calc
      _ = s*(7*(3*x+1)) := by grind
      _ ≤ s*(22*x) := h2
      _ = _ := by grind

def run (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (run f x n)

theorem run_add (f : Nat → Nat) (x i j : Nat) :
    run f x (i+j)=run f (run f x i) j := by
  induction j with
  | zero => simp [run]
  | succ j ih => simp [run, ih]

theorem first_hit_injective (f : Nat → Nat) (x m : Nat)
    (h : run f x m=1) (hf : ∀ i, i<m → run f x i≠1)
    (i j : Nat) (hij : i<j) (hj : j<m) : run f x i≠run f x j := by
  intro he
  have hsum : j+(m-j)=m := by omega
  have hhit : run f x (i+(m-j))=1 := by
    rw [run_add, he, ← run_add, hsum, h]
  exact hf _ (by omega) hhit

#print axioms quotient_factor
#print axioms bound_expansion
#print axioms positive_growth_step
#print axioms cross_le
#print axioms uniform_step
#print axioms sixth_product_bound
#print axioms prev_basic
#print axioms mult_pow
#print axioms expPick_positive
#print axioms back_good
#print axioms back_step
#print axioms back_no_extra_division
#print axioms no_predecessor_three
#print axioms positive_outer_ratio
#print axioms run_add
#print axioms first_hit_injective
end CollatzClock
