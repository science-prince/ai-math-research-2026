import Std

namespace ApexCounts

theorem nonnegative_prod (l : List Rat) (h : ∀ t ∈ l, 0 ≤ t) : 0 ≤ l.prod := by
  induction l with
  | nil => decide
  | cons a l ih =>
    simp only [List.prod_cons]
    exact Rat.mul_nonneg (h a (by simp)) (ih (fun t ht => h t (by simp [ht])))

theorem nonnegative_sum (l : List Rat) (h : ∀ t ∈ l, 0 ≤ t) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons]
    have ha := h a (by simp)
    have hb := ih (fun t ht => h t (by simp [ht]))
    grind

theorem prod_map_mono {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ g x) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ g x := fun x hx => h x (by simp [hx])
    have hp := nonnegative_prod (l.map g) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Rat.le_trans (hl y hy).1 (hl y hy).2)
    simp only [List.map_cons, List.prod_cons]
    have t1 := Rat.mul_le_mul_of_nonneg_left (ih hl) ha.1
    have t2 := Rat.mul_le_mul_of_nonneg_right ha.2 hp
    exact Rat.le_trans t1 t2

theorem prod_map_mul {α : Type} (l : List α) (f g : α → Rat) :
    (l.map (fun x => f x * g x)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    grind

theorem power_prod (l : List Rat) (a : Rat) :
    (l.map (fun x => a * x)).prod = a ^ l.length * l.prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Rat.pow_succ]
    grind

/-- Union bound for products of nonnegative complementary factors. -/
theorem product_complement (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    1 - l.sum ≤ (l.map (fun x => 1 - x)).prod := by
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1 := fun x hx => h x (by simp [hx])
    have hz : 0 ≤ 1 - a := by grind
    have hs := nonnegative_sum l (fun x hx => (hl x hx).1)
    have hm := Rat.mul_le_mul_of_nonneg_left (ih hl) hz
    have hp := Rat.mul_nonneg ha.1 hs
    have ident : (1-a)*(1-l.sum) = 1-(a+l.sum)+a*l.sum := by grind
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ident] at hm
    grind

theorem half_fact (a b p : Rat) (h₁ : a ≤ 1) (h₂ : b = a / 2) (h₃ : 1-b ≤ p) :
    1 ≤ 2*p := by grind

/-- Comparison used at a parent source. a = forbidden by apex, r = forbidden by parent. -/
theorem children_count (l : List (Rat × Rat))
    (bound : ∀ p ∈ l, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    (budget : (l.map Prod.snd).sum ≤ 1) :
    (2 : Rat)^l.length * (l.map (fun p => 1-p.1)).prod ≤
      2 * (l.map (fun p => 2-p.1-p.2)).prod := by
  let f : Rat × Rat → Rat := fun p => (1-p.2/2)*(1-p.1)
  have hb : ∀ p ∈ l, 0 ≤ f p ∧ 2 * f p ≤ 2-p.1-p.2 := by
    intro p hp
    rcases bound p hp with ⟨a, b, c, d⟩
    have he : 0 ≤ 1-p.2/2 := by grind
    have hf : 0 ≤ 1-p.1 := by grind
    have hg : 0 ≤ 1-p.2 := by grind
    have hz := Rat.mul_nonneg he hf
    have hy := Rat.mul_nonneg a hg
    have eq : (2-p.1-p.2)-2*f p = p.1*(1-p.2) := by dsimp [f]; grind
    exact ⟨hz, by grind⟩
  have hm := prod_map_mono l (fun p => 2 * f p) (fun p => 2-p.1-p.2) (by
    intro p hp
    have h := hb p hp
    refine ⟨?_, h.2⟩
    have := h.1
    grind)
  have hsum : (l.map (fun p => p.2/2)).sum = (l.map Prod.snd).sum / 2 := by
    clear budget hm hb bound
    induction l with
    | nil => simp; grind
    | cons p l ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  have hc := product_complement (l.map (fun p => p.2/2)) (by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    have h := (bound p hp).2.2
    grind)
  simp only [List.map_map] at hc
  have hj : (1 : Rat) ≤ 2*(l.map (fun p => 1-p.2/2)).prod := half_fact _ _ _ budget hsum hc
  have hf := nonnegative_prod (l.map (fun p => 1-p.1)) (by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    have h := (bound p hp).2.1
    grind)
  have hh := Rat.mul_le_mul_of_nonneg_right hj hf
  have hp : (0 : Rat) ≤ (2 : Rat)^l.length := Rat.pow_nonneg (by decide)
  have hz := Rat.mul_le_mul_of_nonneg_left hh hp
  have ht := Rat.mul_le_mul_of_nonneg_left hm (show (0 : Rat) ≤ 2 by decide)
  have ep : (l.map (fun p => 2*f p)).prod = (2:Rat)^l.length * (l.map f).prod := by
    have hh := power_prod (l.map f) 2
    rw [List.length_map, List.map_map] at hh
    exact hh
  rw [ep] at ht
  dsimp [f] at ht
  rw [prod_map_mul] at ht
  have heq : 2 ^ l.length * (2 * (l.map (fun p : Rat × Rat => 1-p.2/2)).prod *
      (l.map (fun p => 1-p.1)).prod) =
      2*(2 ^ l.length * ((l.map (fun p => 1-p.2/2)).prod *
      (l.map (fun p => 1-p.1)).prod)) := by grind
  rw [heq, Rat.one_mul] at hz
  exact Rat.le_trans hz ht

/-- A = 2 - largest apex loss, v = next nonroot loss. -/
theorem root_one (u A v : Rat) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (A1 : 1 ≤ A) (Au : A ≤ 2-u) (v0 : 0 ≤ v) (vu : v ≤ u) :
    (A-v)^2 ≤ A^2*(1-v) := by
  have s1 : 0 ≤ A-u := by grind
  have s2 : 0 ≤ 2-u-A := by grind
  have hj := Rat.mul_nonneg s1 s2
  have hq := Rat.mul_nonneg u0 (show 0 ≤ 1-u by grind)
  have eq : A*(2-A)-u = (A-u)*(2-u-A)+u*(1-u) := by grind
  have bound : 0 ≤ A*(2-A)-v := by grind
  have hh := Rat.mul_nonneg v0 bound
  have heq : A^2*(1-v)-(A-v)^2=v*(A*(2-A)-v) := by grind
  grind

theorem root_loop (u A : Rat) (l : List Rat)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (Au : A ≤ 2-u)
    (h : ∀ v ∈ l, 0 ≤ v ∧ v ≤ u) (lo : 1 ≤ A-l.sum) :
    (A-l.sum)^2 ≤ A^2 * (l.map (fun x => 1-x)).prod := by
  induction l generalizing A with
  | nil => simp; grind
  | cons v l ih =>
    have hv := h v (by simp)
    have hl : ∀ w ∈ l, 0 ≤ w ∧ w ≤ u := fun w hw => h w (by simp [hw])
    have hn := nonnegative_sum l (fun w hw => (hl w hw).1)
    simp only [List.sum_cons] at lo ⊢
    have A1 : 1 ≤ A := by grind
    have hup : A-v ≤ 2-u := by grind
    have hlo : 1 ≤ (A-v)-l.sum := by grind
    have h1 := ih (A-v) hup hl hlo
    have h2 := root_one u A v u0 u1 A1 Au hv.1 hv.2
    have hp := nonnegative_prod (l.map (fun x => 1-x)) (by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      have := (hl w hw).2
      grind)
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 hp
    have h4 := Rat.le_trans h1 h3
    simp only [List.map_cons, List.prod_cons]
    have eq1 : A-(v+l.sum) = (A-v)-l.sum := by grind
    have eq2 : A^2*((1-v)*(l.map (fun x => 1-x)).prod) =
      A^2*(1-v)*(l.map (fun x => 1-x)).prod := by grind
    rw [eq1, eq2]
    exact h4

/-- The normalized root count. No numerical cutoffs are used. -/
theorem component_bound (u : Rat) (l : List Rat)
    (u0 : 0 ≤ u) (hs : u+l.sum ≤ 1) (h : ∀ v ∈ l, 0 ≤ v ∧ v ≤ u) :
    (2-u-l.sum)^2 ≤ 2*((2-u)*(l.map (fun x => 1-x)).prod) := by
  have ht := nonnegative_sum l (fun v hv => (h v hv).1)
  have u1 : u ≤ 1 := by grind
  have hlo : 1 ≤ 2-u-l.sum := by grind
  have hu := root_loop u (2-u) l u0 u1 (by grind) h hlo
  have hp := nonnegative_prod (l.map (fun x => 1-x)) (by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have := (h v hv).2
    grind)
  have hh := Rat.mul_nonneg u0 (show 0 ≤ 2-u by grind)
  have eq : 2*(2-u)-(2-u)^2=u*(2-u) := by grind
  have hq : (2-u)^2 ≤ 2*(2-u) := by grind
  have hr := Rat.mul_le_mul_of_nonneg_right hq hp
  have hf : 2*(2-u)*(l.map (fun x => 1-x)).prod =
    2*((2-u)*(l.map (fun x => 1-x)).prod) := by grind
  rw [hf] at hr
  exact Rat.le_trans hu hr

#print axioms nonnegative_prod
#print axioms nonnegative_sum
#print axioms prod_map_mono
#print axioms prod_map_mul
#print axioms power_prod
#print axioms product_complement
#print axioms half_fact
#print axioms children_count
#print axioms root_one
#print axioms root_loop
#print axioms component_bound

def mass (p : Rat × List Rat) : Rat := p.1+p.2.sum

def rootWeight (p : Rat × List Rat) : Rat :=
  (2-p.1)*(p.2.map (fun x => 1-x)).prod

theorem sum_map_half {α : Type} (l : List α) (f : α → Rat) :
    (l.map (fun x => f x / 2)).sum = (l.map f).sum / 2 := by
  induction l with
  | nil => simp; grind
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem pow_add_rat (a : Rat) (m n : Nat) : a^(m+n) = a^m*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem unit_le_pow (n : Nat) : (1 : Rat) ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Rat.pow_succ]
    have h := Rat.mul_le_mul_of_nonneg_right ih (show (0 : Rat) ≤ 2 by decide)
    grind

theorem sum_drop {α : Type} (l : List α) (f : α → Rat)
    (lo : ∀ p ∈ l, 0 ≤ f p) (p : α) (hit : p ∈ l) : f p ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hit
  | cons a l ih =>
    have h0 := lo a (by simp)
    have h1 : ∀ q ∈ l, 0 ≤ f q := fun y hy => lo y (by simp [hy])
    have h2 := nonnegative_sum (l.map f) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact h1 y hy)
    simp only [List.mem_cons] at hit
    simp only [List.map_cons, List.sum_cons]
    rcases hit with e | e
    · subst p
      grind
    · have hh := ih h1 e
      grind

/-- b is the sum over nonleaves of (number of children - 1);
    b + number of components is the rooted leaf count. -/
theorem forest_scalars (c : List (Rat × List Rat)) (b : Nat)
    (lo : ∀ p ∈ c, 0 ≤ p.1 ∧ ∀ v ∈ p.2, 0 ≤ v ∧ v ≤ p.1)
    (budget : (c.map mass).sum ≤ 1) (leaves : 2 ≤ b+c.length) :
    1 ≤ (2 : Rat)^b * (c.map rootWeight).prod := by
  let f : Rat × List Rat → Rat := fun p => 1-mass p/2
  have m0 : ∀ p ∈ c, 0 ≤ mass p := by
    intro p hp
    have h1 := (lo p hp).1
    have h2 := nonnegative_sum p.2 (fun v hv => ((lo p hp).2 v hv).1)
    unfold mass
    grind
  have m1 : ∀ p ∈ c, mass p ≤ 1 := fun p hp => Rat.le_trans (sum_drop c mass m0 p hp) budget
  have f0 : ∀ p ∈ c, 0 ≤ f p := by
    intro p hp
    have := m1 p hp
    dsimp [f]
    grind
  have hcmp : ∀ p ∈ c, 0 ≤ 2*(f p*f p) ∧ 2*(f p*f p) ≤ rootWeight p := by
    intro p hp
    have h1 := component_bound p.1 p.2 (lo p hp).1 (m1 p hp) (lo p hp).2
    have h2 := Rat.mul_nonneg (f0 p hp) (f0 p hp)
    dsimp [f, mass, rootWeight] at *
    constructor <;> grind
  have hm := prod_map_mono c (fun p => 2*(f p*f p)) rootWeight hcmp
  have eqp : (c.map (fun p => 2*(f p*f p))).prod =
      (2 : Rat)^c.length * ((c.map f).prod * (c.map f).prod) := by
    have h1 := power_prod (c.map (fun p => f p*f p)) 2
    rw [List.map_map, List.length_map] at h1
    change (c.map (fun p => 2*(f p*f p))).prod =
      (2 : Rat)^c.length * (c.map (fun p => f p*f p)).prod at h1
    rw [prod_map_mul c f f] at h1
    exact h1
  rw [eqp] at hm
  have hu := product_complement (c.map (fun p => mass p/2)) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := m0 p hp
    have := m1 p hp
    grind)
  rw [List.map_map] at hu
  change 1-(c.map (fun p => mass p/2)).sum ≤ (c.map f).prod at hu
  have hf : (1 : Rat) ≤ 2*(c.map f).prod := half_fact _ _ _ budget (sum_map_half c mass) hu
  have hz : 0 ≤ (c.map f).prod := by
    apply nonnegative_prod
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact f0 p hp
  have hl := Rat.mul_le_mul_of_nonneg_left hf (show (0 : Rat) ≤ 2*(c.map f).prod by grind)
  have hsq : (1 : Rat) ≤ 4*((c.map f).prod*(c.map f).prod) := by grind
  have he : b+c.length = 2+(b+c.length-2) := by omega
  have ht := unit_le_pow (b+c.length-2)
  have hp : (4 : Rat) ≤ (2 : Rat)^(b+c.length) := by
    rw [he, pow_add_rat]
    have hq := Rat.mul_le_mul_of_nonneg_left ht (show 0 ≤ (2 : Rat)^2 by decide)
    have he' : (2 : Rat)^2=4 := by decide
    rw [he', Rat.mul_one] at hq
    simpa only [he'] using hq
  have hs := Rat.mul_le_mul_of_nonneg_right hp (Rat.mul_nonneg hz hz)
  have hh := Rat.mul_le_mul_of_nonneg_left hm (Rat.pow_nonneg (show (0 : Rat) ≤ 2 by decide) (n := b))
  have hh' : (2:Rat)^b * ((2:Rat)^c.length * ((c.map f).prod*(c.map f).prod)) =
       (2:Rat)^(b+c.length) * ((c.map f).prod*(c.map f).prod) := by rw [pow_add_rat, Rat.mul_assoc]
  rw [hh'] at hh
  exact Rat.le_trans hsq (Rat.le_trans hs hh)

#print axioms sum_map_half
#print axioms pow_add_rat
#print axioms unit_le_pow
#print axioms sum_drop
#print axioms forest_scalars

end ApexCounts
