import Lean

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace FanDefect83

def det (a b c d : Int) := a*d-b*c

theorem fan_relation (a l b q c r : Int)
    (h₁ : det a l b q = 1) (h₂ : det b q c r = 1) :
    (a+c)*q=(l+r)*b := by
  unfold det at *
  grind

theorem neighbor_basis (a l b q c r : Int)
    (h₁ : det a l b q = 1) (h₂ : det b q c r = 1) :
    let k := det a l c r
    a+c=k*b ∧ l+r=k*q := by
  unfold det at *
  have h₃ := congrArg (· * c) h₁
  have h₄ := congrArg (· * a) h₂
  have h₅ := congrArg (· * r) h₁
  have h₆ := congrArg (· * l) h₂
  constructor <;> grind

theorem perpendicular_norm (a l b q c r k : Int)
    (h₁ : det a l b q = 1) (ha : a+c=k*b) (hq : l+r=k*q) :
    (k*k*(b*b+q*q)*(b*b+q*q)+4)
      ≤ 2*(b*b+q*q)*(a*a+l*l+c*c+r*r) := by
  unfold det at h₁
  have h₂ : (a-c)*q-(l-r)*b=2 := by grind
  have h₃ : (b*b+q*q)*((a-c)*(a-c)+(l-r)*(l-r)) =
      ((a-c)*b+(l-r)*q)^2+4 := by
    have := congrArg (· ^ (2:Nat)) h₂
    grind
  have h₄ : 0 ≤ ((a-c)*b+(l-r)*q)^2 := by
    rw [Int.pow_succ, Int.pow_one]
    by_cases hz : 0≤(a-c)*b+(l-r)*q
    · exact Int.mul_nonneg hz hz
    · have hneg : 0 ≤ -((a-c)*b+(l-r)*q) := by omega
      have hh := Int.mul_nonneg hneg hneg
      grind
  have h₅ : (a+c)^2+(l+r)^2=k*k*(b*b+q*q) := by
    rw [ha,hq]
    grind
  have h₆ := congrArg ((b*b+q*q)* ·) h₅
  grind

def potential (x y d t : Rat) := x*y-d-t*y^2

theorem step (x y d a b s t : Rat) (h : t*b=a) :
    potential (x+s*a) (y+s*b) (d+s*(x*b-y*a)) t =
      potential x y d t := by
  unfold potential
  grind

theorem switchSlope (x y d s t : Rat) :
    potential x y d t=potential x y d s+(s-t)*y^2 := by
  unfold potential
  grind

theorem slope_gap (a b l r s t : Rat) (hs : l*s=a) (ht : r*t=b)
    (h : a*r-b*l=1) : l*r*(s-t)=1 := by grind

theorem square_decomposition (l r P Q : Rat) :
    (l+r)*(r*P^2+l*Q^2)=l*r*(Q-P)^2+(r*P+l*Q)^2 := by grind

theorem pair_cross_bound (l r P Q : Rat) :
    l*r*(Q-P)^2 ≤ (l+r)*(r*P^2+l*Q^2) := by
  rw [square_decomposition]
  have h : 0≤ (r*P+l*Q)^2 := by
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_one]
    by_cases hz : 0≤r*P+l*Q
    · exact Rat.mul_nonneg hz hz
    · have hn : 0≤ -(r*P+l*Q) := by grind
      have hh := Rat.mul_nonneg hn hn
      grind
  grind

theorem fan_pair_bound (l b r P Q m k wl wr w : Rat)
    (hl : 0<l) (hb : 0<b) (hr : 0<r)
    (hw₁ : l*b*wl=1) (hw₂ : b*r*wr=1)
    (h : (Q-P)^2=(m*b)^2) (hk : l+r=k*b) (hw : k*w=m^2) :
    w ≤ wl*P^2+wr*Q^2 := by
  have hpos : 0<l*b*r*(l+r) := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hl hb) hr) (by grind)
  apply Rat.le_of_mul_le_mul_left _ hpos
  have h₁ := pair_cross_bound l r P Q
  have h₂ : l*b*r*(l+r)*(wl*P^2+wr*Q^2) = (l+r)*(r*P^2+l*Q^2) := by grind
  have h₃ : l*b*r*(l+r)*w = l*r*(Q-P)^2 := by grind
  rw [h₂,h₃]
  exact h₁

theorem boundary_bound (b r Q m k wr w : Rat)
    (hb : 0<b) (hr : 0<r) (hw₂ : b*r*wr=1)
    (h : Q^2=(m*b)^2) (hk : r=k*b) (hw : k*w=m^2) :
    w = wr*Q^2 := by
  have hp : 0<b*r := Rat.mul_pos hb hr
  have h₁ : (b*r)*w=(b*r)*(wr*Q^2) := by grind
  have h₂ := Rat.le_of_mul_le_mul_left (show (b*r)*w≤(b*r)*(wr*Q^2) by grind) hp
  have h₃ := Rat.le_of_mul_le_mul_left (show (b*r)*(wr*Q^2)≤(b*r)*w by grind) hp
  exact Rat.le_antisymm h₂ h₃

def sumN (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumN f n+f n

theorem sum_pair_dom (F L : Nat → Rat) (n : Nat)
    (h : ∀ i, i<n → L i≤F i+F (i+1)) :
    sumN L n ≤ 2*sumN F n+F n-F 0 := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hh := h n (by omega)
    simp only [sumN]
    grind

theorem closed_pair_dom (F L : Nat → Rat) (n : Nat)
    (h₀ : F 0=0) (h₁ : F n=0)
    (h : ∀ i, i<n → L i≤F i+F (i+1)) :
    sumN L n ≤ 2*sumN F n := by
  have := sum_pair_dom F L n h
  grind

-- The two local energies counted at an internal primitive ray are a weighted
-- complete square; windows can use the same optimal rational vertex formula.
theorem completed_square (A B C x : Rat) :
    A*(A*x*x+2*B*x+C)=(A*x+B)^2+A*C-B^2 := by grind

theorem nearest_optimal (A B C x y : Rat)
    (ha : 0<A) (h : (A*x+B)^2≤(A*y+B)^2) :
    A*x*x+2*B*x+C ≤ A*y*y+2*B*y+C := by
  apply Rat.le_of_mul_le_mul_left _ ha
  rw [completed_square,completed_square]
  grind

theorem window_symmetric (a c : Rat) (p q : Int) (h : (q-p) % 2 = 0) :
    (∃ k : Int, q=p+2*k) ∧ a*(-c)^2=a*c^2 := by
  constructor
  · refine ⟨(q-p)/2, ?_⟩; omega
  · grind

theorem centered_lattice (A B p k : Rat)
    (ha : 0<A)
    (h : 2*A*k+A*p+B≤A) :
    (A*(p+2*k)+B)^2≤(A*(p+2*(k-1))+B)^2 := by
  have h1 := Rat.mul_nonneg (show 0≤4*A by grind) (show 0≤A-(2*A*k+A*p+B) by grind)
  grind

theorem nearest_parity (A B C x t : Rat) (ha : 0<A)
    (hlo : -A≤A*x+B) (hhi : A*x+B≤A)
    (ht : t=0 ∨ 1≤t ∨ t≤-1) :
    A*x*x+2*B*x+C ≤ A*(x+2*t)*(x+2*t)+2*B*(x+2*t)+C := by
  apply nearest_optimal A B C x (x+2*t) ha
  rcases ht with ht|ht|ht
  · simp [ht,Rat.add_zero]
  · have hm := Rat.mul_nonneg (show 0≤A by grind) (show 0≤t-1 by grind)
    have h1 : 0≤A*t+A*x+B := by grind
    have h2 : 0≤4*A*t := Rat.mul_nonneg (by grind) (by grind)
    have h3 := Rat.mul_nonneg h1 h2
    grind
  · have hm := Rat.mul_nonneg (show 0≤A by grind) (show 0≤-t-1 by grind)
    have h1 : 0≤ -(A*t+A*x+B) := by grind
    have h2 : 0≤ -(4*A*t) := by
      have hh := Rat.mul_nonneg (show 0≤4*A by grind) (show 0≤-t by grind)
      grind
    have h3 := Rat.mul_nonneg h1 h2
    grind

-- Each insertion changes exactly three charges: the new ray is 1, and
-- the adjacent existing rays both grow by 1.
def charge : List Nat → Nat
  | [] => 0
  | a::t => a+charge t

theorem charge_append (v w : List Nat) : charge (v++w)=charge v+charge w := by
  induction v with
  | nil => simp [charge]
  | cons a v ih => simp [charge,ih]; omega

theorem insertion_charge (left right : List Nat) (a b : Nat) :
    charge (left++(a+1)::1::(b+1)::right)=charge (left++a::b::right)+3 := by
  simp [charge_append,charge]
  omega

theorem insertion_step_index (ax ay bx bY px py k : Int)
    (hx : px+bx=k*ax) (hy : py+bY=k*ay) :
    px+(ax+bx)=(k+1)*ax ∧ py+(ay+bY)=(k+1)*ay := by
  constructor <;> grind

theorem dual_split (a m k W : Rat) (h : k*W=m^2) :
    k*(W-2*a*m+a^2*k)=(m-a*k)^2 := by grind

theorem unit_residual_identity (a k : Rat) :
    2*(1-a*k)^2-k*(1-2*a)^2=(k-2)*(2*a^2*k-1) := by grind

theorem unit_residual_fractions (a k W : Rat)
    (has : 1/6 ≤ a^2) (hat : a^2 ≤ 1/2) (hk : 0<k)
    (disc : k=1 ∨ k=2 ∨ 3≤k) (hW : k*W=(1-a*k)^2) :
    (1-2*a)^2/2 ≤ W := by
  apply Rat.le_of_mul_le_mul_left _ (show 0<2*k by grind)
  have hD := unit_residual_identity a k
  have hP : 0≤(k-2)*(2*a^2*k-1) := by
    rcases disc with h|h|h
    · rw [h]
      have hA : 0≤1-2*a^2 := by grind
      have he : (1-2)*(2*a^2*1-1)=1-2*a^2 := by grind
      rw [he]; exact hA
    · rw [h]
      have he : (2-2)*(2*a^2*2-1)=0 := by grind
      rw [he]; exact Rat.le_refl
    · have hA := Rat.mul_nonneg (show 0≤a^2-1/6 by grind)
                                 (show 0≤2*k by grind)
      have hB : 0≤2*a^2*k-1 := by grind
      exact Rat.mul_nonneg (by grind) hB
  have hh : 0≤2*(1-a*k)^2-k*(1-2*a)^2 := by rw [hD]; exact hP
  rw [←hW] at hh
  have h₁ : 2*k*((1-2*a)^2/2)=k*(1-2*a)^2 := by grind
  rw [h₁]
  grind

theorem unit_ear_bonus (a : Rat) :
    (1-a)^2-(1-2*a)^2/2=1/2-a^2 := by grind

theorem optimized_parabola (x p a : Rat)
    (h : (3+2*p)*a=2*x-3/2) :
    2*a*x-3*a^2+3/4*((1-2*a)^2/2)+p*(1/2-a^2) =
       3/8+p/2+(3/2+p)*a^2 := by
  have h' := congrArg (a * ·) h
  grind

theorem shell_count_optimization (z e : Rat)
    (h : (1+2*z)*e=1) :
    2*e-(1+2*z)*e^2=e := by
  have h' := congrArg (e * ·) h
  grind

theorem partial_even (k : Rat) (h₀ : k≠0) (h₁ : 2*k+1≠0) :
    k*(1/(2*k)^2-1/(2*k+1)^2) =
      -1/(2*(2*k+1))+1/(2*(2*k+1)^2)+1/(4*k) := by grind

theorem partial_odd (k : Rat) (h₀ : k+1≠0) (h₁ : 2*k+1≠0) :
    2*k^2/(2*k+1)*(1/(2*k+1)^2-1/(2*k+2)^2) =
      -1/(2*k+1)^2+1/(2*(2*k+1)^3)+1/(2*(k+1)^2) := by grind

#print axioms fan_relation
#print axioms neighbor_basis
#print axioms perpendicular_norm
#print axioms step
#print axioms switchSlope
#print axioms slope_gap
#print axioms square_decomposition
#print axioms pair_cross_bound
#print axioms fan_pair_bound
#print axioms boundary_bound
#print axioms sum_pair_dom
#print axioms closed_pair_dom
#print axioms completed_square
#print axioms nearest_optimal
#print axioms window_symmetric
#print axioms centered_lattice
#print axioms nearest_parity
#print axioms charge_append
#print axioms insertion_charge
#print axioms insertion_step_index
#print axioms dual_split
#print axioms unit_residual_identity
#print axioms unit_residual_fractions
#print axioms unit_ear_bonus
#print axioms optimized_parabola
#print axioms shell_count_optimization
#print axioms partial_even
#print axioms partial_odd

end FanDefect83
