import Init

namespace LuckyBand

abbrev Assignment := Int → Int

def equivariant (f : Assignment) (p : Int) : Prop :=
  ∀ x k : Int, f (x + p*k) = f x + p*k

def periodicPred (f : Int → Prop) (p : Int) : Prop :=
  ∀ x k : Int, f (x + p*k) ↔ f x

def periodicCoeff (f : Assignment) (p : Int) : Prop :=
  ∀ x k : Int, f (x + p*k) = f x

def iter (f : Assignment) : Nat → Assignment
  | 0 => id
  | n+1 => fun x => f (iter f n x)

def count (c : Assignment) (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => count c x n + c (x - (n : Int))

theorem iter_coeff (f c : Assignment) (p : Int)
    (hf : ∀ x, f x = x - 1 - p*c x) (hc : periodicCoeff c p)
    (n : Nat) (x : Int) :
    iter f n x = x - (n : Int) - p*count c x n := by
  induction n with
  | zero => simp [iter, count]
  | succ n ih =>
    have harg : c (x - (n : Int) - p*count c x n) = c (x - (n : Int)) := by
      have t := hc (x - (n : Int)) (-count c x n)
      simpa only [Int.mul_neg, Int.sub_eq_add_neg] using t
    simp only [iter, ih, hf, harg, count, Int.natCast_succ, Int.mul_add]
    omega

theorem iter_closed (f : Assignment) (A : Int → Prop)
    (h : ∀ x, A x → A (f x)) (n : Nat) (x : Int) (hx : A x) :
    A (iter f n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h _ ih

theorem down_many (A : Int → Prop) (d : Int)
    (hd : ∀ x, A x → A (x-d)) (n : Nat) (x : Int) (hx : A x) :
    A (x - (n : Int)*d) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have t := hd _ ih
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    have eq : x - (↑n * d + d) = x - ↑n * d - d := by omega
    rw [eq]
    exact t

theorem on_cycle (A : Int → Prop) (d : Int) (Q : Nat) (hQ : 0<Q)
    (hperiod : periodicPred A (Q : Int)) (hd : ∀ x, A x → A (x-d))
    (x : Int) : A (x-d) ↔ A x := by
  refine ⟨?_, hd x⟩
  intro hx
  have t := down_many A d hd (Q-1) (x-d) hx
  have hcast : (((Q-1 : Nat) : Int) + 1) = (Q : Int) := by omega
  have hprod := congrArg (fun n : Int => n*d) hcast
  rw [Int.add_mul, Int.one_mul] at hprod
  have arg : x - d - ((Q-1 : Nat) : Int)*d = x + (Q : Int)*(-d) := by
    rw [Int.mul_neg]
    omega
  rw [arg] at t
  exact (hperiod x (-d)).1 t

def greedy (f fi g : Assignment) : Prop :=
  ∀ x, g x < f x → fi (g x) < x

def possible (f g : Assignment) (S : Int) : Prop :=
  ∀ x, f x = x-S ∨ f x = g x ∨ f x = x+S

def closeBand (g : Assignment) (h : Int) : Prop :=
  ∀ x, g x = x-h ∨ g x = x+h

theorem low_propagates (f fi g gi : Assignment) (h : Int) (hh : 0≤h)
    (hfi : ∀ x, fi (f x) = x) (hgi : ∀ y, g (gi y) = y)
    (hgiBand : closeBand gi h) (hg : closeBand g h)
    (hf : possible f g (h+1)) (hr : greedy f fi g)
    (x : Int) (hx : f x = x-(h+1)) :
    f (gi (x-(h+1))) = gi (x-(h+1))-(h+1) := by
  let z := gi (x-(h+1))
  change f z = z-(h+1)
  have zlt : z < x := by
    dsimp [z]
    rcases hgiBand (x-(h+1)) with t|t <;> omega
  have zg : g z = f x := by dsimp [z]; rw [hgi, hx]
  rcases hf z with h1 | h2 | h3
  · exact h1
  · have : fi (f z) = fi (f x) := congrArg fi (h2.trans zg)
    rw [hfi, hfi] at this
    omega
  · have gzt : g z < f z := by
      rcases hg z with t|t <;> omega
    have v := hr z gzt
    rw [zg, hfi] at v
    omega

theorem high_propagates (f fi g : Assignment) (h : Int) (hh : 0≤h)
    (hfi : ∀ x, f (fi x) = x) (hgI : Function.Injective g)
    (hg : closeBand g h) (hf : possible f g (h+1)) (hr : greedy f fi g)
    (x : Int) (hx : f x = x+(h+1)) :
    f (g x-(h+1)) = g x := by
  have t : g x < f x := by rcases hg x with b|b <;> omega
  obtain hz := hr x t
  let z := fi (g x)
  change z < x at hz
  have heq : f z = g x := hfi _
  rcases hf z with h1|h2|h3
  · rcases hg x with b|b <;> omega
  · have : g z = g x := h2.symm.trans heq
    have := hgI this
    omega
  · have zz : z = g x-(h+1) := by omega
    rw [← zz]
    exact heq

theorem variant_closes (A : Int → Prop) (w c : Assignment) (H Q : Nat)
    (hQ : 0<Q)
    (hA : periodicPred A (Q : Int))
    (hstep : ∀ x, A x → A (w x))
    (hw : ∀ x, w x = x - 1 - (2*(H : Int))*c x)
    (hc : periodicCoeff c (2*(H : Int)))
    (hcCount : ∀ x, count c x (2*H) = H)
    (x : Int) :
    A (x-(2*(H : Int))*((H : Int)+1)) ↔ A x := by
  apply on_cycle A _ Q hQ hA
  intro y hy
  have z := iter_closed w A hstep (2*H) y hy
  rw [iter_coeff w c _ hw hc, hcCount] at z
  have ny : ((2*H : Nat) : Int) = 2*(H : Int) := by omega
  rw [ny] at z
  simp only [Int.mul_add, Int.mul_one]
  have eq : y - (2 * (H : Int) * (H : Int) + 2 * (H : Int)) = y - 2 * (H : Int) - 2 * (H : Int) * (H : Int) := by omega
  rw [eq]
  exact z

theorem band_next_period
    (f fi g gi cp cm : Assignment) (H Q : Nat) (hQ : 0<Q)
    (hfper : equivariant f (Q : Int))
    (hgper : equivariant g (2*(H : Int)))
    (hfi : ∀ x, fi (f x) = x) (hfi' : ∀ x, f (fi x) = x)
    (hgi : ∀ x, g (gi x) = x) (hgI : Function.Injective g)
    (hgiBand : closeBand gi (H : Int)) (hg : closeBand g (H : Int))
    (hf : possible f g ((H : Int)+1)) (hr : greedy f fi g)
    (hp : ∀ x, g x-((H : Int)+1) = x-1-(2*(H : Int))*cp x)
    (hm : ∀ x, gi (x-((H : Int)+1)) = x-1-(2*(H : Int))*cm x)
    (hcp : periodicCoeff cp (2*(H : Int))) (hcm : periodicCoeff cm (2*(H : Int)))
    (hcountp : ∀ x, count cp x (2*H) = H)
    (hcountm : ∀ x, count cm x (2*H) = H)
    (x : Int) :
    f (x-(2*(H : Int))*((H : Int)+1)) = f x-(2*(H : Int))*((H : Int)+1) := by
  let S := (H : Int)+1
  let D := (2*(H : Int))*S
  let A : Int → Prop := fun y => f y = y+S
  let B : Int → Prop := fun y => f y = y-S
  have ap : periodicPred A (Q : Int) := by
    intro y k
    dsimp [A]
    rw [hfper]
    omega
  have bp : periodicPred B (Q : Int) := by
    intro y k
    dsimp [B]
    rw [hfper]
    omega
  have sa : ∀ y, A y → A (g y-S) := by
    intro y hy
    have t := high_propagates f fi g (H : Int) (by omega) hfi' hgI hg hf hr y hy
    dsimp [A,S]
    omega
  have sb : ∀ y, B y → B (gi (y-S)) := by
    intro y hy
    exact low_propagates f fi g gi (H : Int) (by omega) hfi hgi hgiBand hg hf hr y hy
  have ac : A (x-D) ↔ A x := variant_closes A (fun y => g y-S) cp H Q hQ ap sa hp hcp hcountp x
  have bc : B (x-D) ↔ B x := variant_closes B (fun y => gi (y-S)) cm H Q hQ bp sb hm hcm hcountm x
  rcases hf x with one | two | three
  · have hb : B x := one
    have tb := bc.mpr hb
    dsimp [B] at tb
    show f (x-D) = f x-D
    omega
  · have ha : ¬ A x := by
      dsimp [A,S]
      rcases hg x with k|k <;> omega
    have hb : ¬ B x := by
      dsimp [B,S]
      rcases hg x with k|k <;> omega
    have hc : f (x-D) = g (x-D) := by
      rcases hf (x-D) with t|t|t
      · exact False.elim (hb (bc.mp t))
      · exact t
      · exact False.elim (ha (ac.mp t))
    have he : g (x-D) = g x-D := by
      have t := hgper x (-S)
      simpa [D,Int.mul_neg,Int.sub_eq_add_neg] using t
    show f (x-D) = f x-D
    rw [hc, he, two]
  · have ha : A x := three
    have ta := ac.mpr ha
    dsimp [A] at ta
    show f (x-D) = f x-D
    omega

def unitWalk (a : Nat → Int) : Prop :=
  ∀ n, a (n+1) = a n + 1 ∨ a (n+1) = a n - 1

theorem walk_crosses_up (a : Nat → Int) (hw : unitWalk a) (q : Int)
    (h0 : a 0 ≤ q) (n : Nat) (hn : q < a n) :
    ∃ j, j < n ∧ a j = q ∧ a (j+1) = q+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : q < a n
    · obtain ⟨j,hj,z,t⟩ := ih h
      exact ⟨j, by omega, z,t⟩
    · rcases hw n with s|s
      · exact ⟨n, by omega, by omega, by omega⟩
      · omega

theorem odd_sum_crossing (a : Nat → Int) (hw : unitWalk a) (q : Int)
    (h0 : a 0 ≤ q) (n : Nat) (hn : q < a n) :
    ∃ j, j < n ∧ a j + a (j+1) = 2*q+1 := by
  obtain ⟨j,hj,s,t⟩ := walk_crosses_up a hw q h0 n hn
  exact ⟨j,hj,by omega⟩

#print axioms iter_coeff
#print axioms iter_closed
#print axioms on_cycle
#print axioms low_propagates
#print axioms high_propagates
#print axioms variant_closes
#print axioms band_next_period
#print axioms walk_crosses_up
#print axioms odd_sum_crossing

end LuckyBand
