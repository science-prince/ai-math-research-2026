import Lean
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
namespace Cold

def aff : List Rat → Rat
  | [] => 1
  | a::t => a * aff t

def loss : List Rat → Rat
  | [] => 0
  | a::t => (1-a)+loss t

def Good (a : Rat) : Prop := 0 ≤ a ∧ a ≤ 1

theorem nn_square (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by grind
    have hh := Rat.mul_nonneg hn hn
    grind

theorem mono_square (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) : x*x ≤ y*y := by
  have h₀ : 0 ≤ y-x := by grind
  have h₁ : 0 ≤ y+x := by grind
  have h := Rat.mul_nonneg h₀ h₁
  grind

theorem aff_bounds (s : List Rat) (h : ∀ a ∈ s, Good a) : Good (aff s) := by
  induction s with
  | nil => simp [Good, aff]; grind
  | cons a s ih =>
    have ha := h a (by simp)
    have ht := ih (by intro x hx; exact h x (by simp [hx]))
    change Good (a * aff s)
    constructor
    · exact Rat.mul_nonneg ha.1 ht.1
    · have hh := Rat.mul_le_mul_of_nonneg_left ht.2 ha.1
      change a * aff s ≤ 1
      exact Rat.le_trans (by simpa only [Rat.mul_one] using hh) ha.2

theorem prod_loss (s : List Rat) (h : ∀ a ∈ s, Good a) : 1-aff s ≤ loss s := by
  induction s with
  | nil => simp [aff, loss]; grind
  | cons a s ih =>
    have ha := h a (by simp)
    have hts : ∀ x ∈ s, Good x := by intro x hx; exact h x (by simp [hx])
    have ht := aff_bounds s hts
    have hi := ih hts
    have h0 : 0 ≤ 1-aff s := by exact (by grind [Good])
    have hd : 0 ≤ 1-a := by exact (by grind [Good])
    have hm := Rat.mul_nonneg h0 hd
    simp only [aff, loss]
    grind

theorem phase_norm (p c s : Rat) (h : c*c+s*s=1) :
  ((1-p)+p*(c*c-s*s))^2+(p*2*c*s)^2=1-4*p*(1-p)*s*s := by grind

theorem phase_loss (a b : Rat) : a*a+b*b=1-2*(1-a)+(a-1)*(a-1)+b*b := by grind

theorem hard_round (p q s : Rat) (hp : 0 ≤ p) (hq : q+p=1)
    (hs : 0 ≤ s) (hsq : s*s=q) : 2*(1-s) ≤ 2*p := by
  have hs1 : s ≤ 1 := by
    by_cases h : s≤1
    · exact h
    · have h' : 0 < s-1 := by grind
      have h'' : 0 < s+1 := by grind
      have hm := Rat.mul_pos h' h''
      grind
  have hs2 : 0 ≤ 1-s := by grind
  have hm := Rat.mul_nonneg hs hs2
  grind

theorem hard_round_metric (p q s : Rat) (hp : 0 ≤ p) (hhalf : p≤1/2)
    (hq : q+p=1) (hs : 0 ≤ s) (hsq : s*s=q) : 2*(1-s) ≤ 4*p*q := by
  have h := hard_round p q s hp hq hs hsq
  have hq2 : 0 ≤ 2*q-1 := by grind
  have hm := Rat.mul_nonneg hp hq2
  grind

theorem square_difference (a b p : Rat) (ha : a*a=p) (hb : b*b=1/2) :
    (a-b)*(a+b)=p-1/2 := by grind

theorem fair_coordinate (a b c p : Rat)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hap : a*a=p) (hbp : b*b=1-p) (hcp : c*c=1/2) :
    (a-c)*(a-c)+(b-c)*(b-c) ≤ 4*(p-1/2)^2 := by
  have h1 : (a-c)*(a-c)/2 ≤ (p-1/2)^2 := by
    have hh : (a-c)*(a+c)=p-1/2 := square_difference a c p hap hcp
    have hac := Rat.mul_nonneg ha hc
    have haa := nn_square a
    have hpos : 0 ≤ a*a+2*a*c := by grind
    have hcap : 0≤(a+c)*(a+c)-1/2 := by grind
    have hmul := Rat.mul_nonneg hcap (nn_square (a-c))
    have hsquare := congrArg (fun x : Rat => x*x) hh
    have hid : (p-1/2)^2 = ((a+c)*(a+c))*((a-c)*(a-c)) := by grind
    grind
  have h2 : (b-c)*(b-c)/2 ≤ (p-1/2)^2 := by
    have hh : (b-c)*(b+c)=1-p-1/2 := square_difference b c (1-p) hbp hcp
    have hbc := Rat.mul_nonneg hb hc
    have hbb := nn_square b
    have hpos : 0 ≤ b*b+2*b*c := by grind
    have hcap : 0≤(b+c)*(b+c)-1/2 := by grind
    have hmul := Rat.mul_nonneg hcap (nn_square (b-c))
    have hsquare := congrArg (fun x : Rat => x*x) hh
    have hid : (p-1/2)^2 = ((b+c)*(b+c))*((b-c)*(b-c)) := by grind
    grind
  grind

theorem fair_round_metric (p l a b c : Rat)
    (hp : 1/4≤p) (hhalf : p≤1/2) (hl : 0≤l) (hlp : 1/2-p≤l/4)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hap : a*a=p) (hbp : b*b=1-p) (hcp : c*c=1/2) :
    (a-c)*(a-c)+(b-c)*(b-c) ≤ 2*p*(1-p)*l^2 := by
  have h := fair_coordinate a b c p ha hb hc hap hbp hcp
  have hx : 0 ≤ 1/2-p := by grind
  have hh := mono_square (1/2-p) (l/4) hx hlp
  have h1 : 0 ≤ (1-p)-1/2 := by grind
  have hp0 : 0≤p := by grind
  have hb := Rat.mul_nonneg hp0 h1
  have hbnd : 0 ≤ p*(1-p)-1/8 := by grind
  have hmul := Rat.mul_nonneg hbnd (nn_square l)
  grind

theorem h_triangle_sq (e a b : Rat) (he : e≤a+b) (he0 : 0≤e)
    (ha : 0≤a) (hb : 0≤b) : e^2≤2*a*a+2*b*b := by
  have hm := mono_square e (a+b) he0 he
  have hn := nn_square (a-b)
  grind

theorem integrate_bound_constants (d h : Rat) (hh : 0≤h) (hd : d≤3074*h) :
    d/3074 ≤ h := by grind

theorem product_distance (s t u : List Rat) (hs : ∀ a ∈ s, Good a)
    (he : loss s ≤ 4*loss t) (ht : loss t ≤ 384*loss u) :
    2*(1-aff s) ≤ 3072*loss u := by
  have h := prod_loss s hs
  grind

structure Mat where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def step (z : Rat) (m : Mat) : Mat :=
  ⟨m.a+m.b, m.a+z*m.b, m.c+m.d, m.c+z*m.d⟩

def tr (m : Mat) : Rat := m.a+m.d

def power (z : Rat) : Nat → Mat
  | 0 => ⟨1,0,0,1⟩
  | n+1 => step z (power z n)

def partition (n : Nat) (z : Rat) : Rat := tr (power z n)

theorem trace_cayley (z : Rat) (m : Mat) :
    tr (step z (step z m))=(1+z)*tr (step z m)+(1-z)*tr m := by
  simp [tr,step]
  grind

theorem partition_rec (n : Nat) (z : Rat) :
    partition (n+2) z=(1+z)*partition (n+1) z+(1-z)*partition n z := by
  exact trace_cayley z (power z n)

def lucas : Nat → Rat
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1)+lucas n

theorem zero_partition : (n : Nat) → partition n 0 = lucas n
  | 0 => by simp [partition,tr,power,lucas]; grind
  | 1 => by simp [partition,tr,power,step,lucas]; grind
  | n+2 => by
    rw [partition_rec,lucas,zero_partition n,zero_partition (n+1)]
    grind

theorem derivative_phi (r phi a : Rat) (hr : r*r=5) (hphi : 2*phi=1+r)
    (ha : a*r*phi*phi=1) : 2*a*phi*r=r-1 := by
  have h := congrArg (· * (r-1)) hphi
  have h0 : (r-1)*phi=2 := by grind
  have hh := congrArg (· * (r-1)) ha
  have hk := congrArg (· * (a*r*phi)) h0
  grind

theorem lambda0_eq (phi : Rat) (hphi : phi*phi=phi+1) :
    phi^5 = 5*phi+3 ∧ phi^10=55*phi+34 := by grind

theorem phi_exponent_bounds (phi : Rat) (h0 : 3/2<phi) (h1 : phi<17/10)
    (hphi : phi*phi=phi+1) : 4<phi^3 ∧ phi^10<128 := by
  have hf := lambda0_eq phi hphi
  have h3 : phi^3=2*phi+1 := by grind
  grind

theorem mixture_divergence (z p m0 b zz d : Rat) (hm : m0=b*(1+d))
    (hz : zz=m0*z) : zz=b*(1+d)*z := by grind

theorem run_count_scale (n N e r ways M : Rat) (hn : n=N+e)
    (h1 : r*ways=N*M) :
    r*ways+e*M=n*M := by grind

theorem tail_4moment (a b c d s : Rat) (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hd : 0≤d) (hs : s=a+b+c+d) :
    2*(a*b+a*c+a*d+b*c+b*d+c*d)≤s*s := by
  have h1 := nn_square a
  have h2 := nn_square b
  have h3 := nn_square c
  have h4 := nn_square d
  have hid : s*s = 2*(a*b+a*c+a*d+b*c+b*d+c*d)+(a*a+b*b+c*c+d*d) := by grind
  grind

universe u

theorem complement_constant_impossible {X : Type u} (E : X → Int)
    (flip : X → X) (n : Int) (hd : ∀ x, 0 ≤ E x ∧ E x ≤ n)
    (x0 x1 xn : X) (h0 : E x0=0) (h1 : E x1=1) (hn : E xn=n)
    (gap : ∀ x, E x≠n-1) (C : Int) (hc : ∀ x, E x+E (flip x)=C) : False := by
  have Cn : C=n := by
    have ha := (hd (flip x0)).2
    have hb := (hd (flip xn)).1
    have c0 := hc x0
    have cn := hc xn
    omega
  have h := hc x1
  apply gap (flip x1)
  omega

theorem adjacent_integer_cluster (a b : Int) (ha : a-b<1) (hb : b-a<1) : a=b := by
  omega

#print axioms complement_constant_impossible
#print axioms adjacent_integer_cluster
#print axioms nn_square
#print axioms mono_square
#print axioms aff_bounds
#print axioms prod_loss
#print axioms phase_norm
#print axioms phase_loss
#print axioms hard_round
#print axioms hard_round_metric
#print axioms square_difference
#print axioms fair_coordinate
#print axioms fair_round_metric
#print axioms h_triangle_sq
#print axioms integrate_bound_constants
#print axioms product_distance
#print axioms trace_cayley
#print axioms partition_rec
#print axioms zero_partition
#print axioms derivative_phi
#print axioms lambda0_eq
#print axioms phi_exponent_bounds
#print axioms mixture_divergence
#print axioms run_count_scale
#print axioms tail_4moment
end Cold
