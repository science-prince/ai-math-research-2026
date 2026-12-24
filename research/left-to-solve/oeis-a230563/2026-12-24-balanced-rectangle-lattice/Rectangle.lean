import Init

namespace A230563

theorem rectangleInt (F : Int → Int) (x d e t g : Int) :
    F (x+d) + F (x+e) + F (x+d+e+t+g) - (F x + F (x+d+e+t) + F (x+d+e+g)) =
    (F (x+d+e+t+g)-F (x+d+e+t)-F (x+d+e+g)+F (x+d+e))
      - (F (x+d+e)-F (x+d)-F (x+e)+F x) := by grind

theorem square_gap (d e t g : Int) :
    (d+e+t)^2+(d+e+g)^2-(d^2+e^2+(d+e+t+g)^2)=2*(d*e-t*g) := by grind

def m1scaled (A F P δ : Int) := (P-δ)*(A+F)-P*A
def m2scaled (A F P δ : Int) :=
  (P-δ)*(3*(A+F)^2+(F-A)^2-2*(P-δ))-P*(4*A^2-2*P)
def m3scaled (A F P δ : Int) :=
  (P-δ)*((A+F)^3+(A+F)*((F-A)^2-2*(P-δ)))-P*(A^3+A*(A^2-2*P))

theorem second_center (A F P δ : Int) :
    m2scaled A F P δ - 4*(A+F)*m1scaled A F P δ = 2*δ*(2*A*F-δ+2*P) := by
  unfold m2scaled m1scaled
  grind

theorem third_equal_product (A F P : Int) :
    m3scaled A F P 0 = 2*P*F*(A^2+A*F+F^2-P) := by
  unfold m3scaled
  grind

theorem centered_coeff_sign (A F K p : Int) :
  6*p*(A*F+K)-4*(p-1)*(A+F)^2+3*(p-2)*(A^2+A*F+F^2-K)
    = -(p+2)*(A^2-A*F+F^2-3*K) := by grind

theorem variance_strict (A B P : Int) (hA : 0 < A) (hB : 0 ≤ B) (hp : 4*P ≤ A^2) :
    0 < A^2+A*B+B^2-3*P := by
  have ha : 0 < A*A := Int.mul_pos hA hA
  have hb : 0 ≤ B*B := Int.mul_nonneg hB hB
  have hab : 0 ≤ A*B := Int.mul_nonneg (by omega) hB
  grind

theorem variance_uniform_scaled (a f K : Int) (ha : 0 ≤ a) (haf : a ≤ f) (hK : 4*K ≤ a^2) :
    f^2 ≤ 4*(a^2-a*f+f^2-3*K) := by
  have h : 0 ≤ (f-a)*(3*f-a) := Int.mul_nonneg (by omega) (by omega)
  grind

theorem affine_delta (a b c d u v w z s : Int)
    (h0 : a*b=c*d) (h1 : a*v+b*u=c*z+d*w) :
    (a*s+u)*(b*s+v)-(c*s+w)*(d*s+z)=u*v-w*z := by grind

theorem lattice_num (δ A F P Q p : Int) (h : Q=P-δ) :
    3*p*(Q*(A+F)-P*A)+2*δ*(p-1)*(A+F)
       = 3*p*m1scaled A F P δ + 2*δ*(p-1)*(A+F) := by
  rw [h]
  rfl

theorem adjacent_lattice (m k z : Int) : ¬ (k-1 < m*z ∧ m*z < k) := by omega

theorem lattice_cut (G : Int → Int) (k : Int)
    (hpos : 0 < k - 1) (hlo : 0 < G (k-1)) (hhi : G k < 0)
    (hone : ∀ u v : Int, 0 < u → u < v → G u ≤ 0 → G v < 0)
    (z : Int) (hz : 0 < z) : G z ≠ 0 := by
  intro hzG
  by_cases hzlo : z < k-1
  · have h := hone z (k-1) hz hzlo (by omega)
    omega
  · by_cases hzhi : k < z
    · have h := hone k z (by omega) hzhi (by omega)
      omega
    · have h : z=k-1 ∨ z=k := by omega
      rcases h with h | h
      · rw [h] at hzG
        omega
      · rw [h] at hzG
        omega

abbrev Poly := List Int

def ev : Poly → Int → Int
  | [], _ => 0
  | a::ls, v => a + v*ev ls v

def addP : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::addP p q

def sc (k : Int) : Poly → Poly
  | [] => []
  | a::p => (k*a)::sc k p

def mulP : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => addP (sc a q) (0::mulP p q)

def powP (p : Poly) : Nat → Poly
  | 0 => [1]
  | n+1 => mulP p (powP p n)

def shiftP (h : Int) : Poly → Poly
  | [] => []
  | a::p =>
    let q := shiftP h p
    addP [a] (addP (sc h q) (0::q))

theorem ev_add (p q : Poly) (x : Int) : ev (addP p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [addP,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [addP,ev]
    | cons b q =>
      simp [addP,ev,ih]
      grind

theorem ev_sc (k : Int) (p : Poly) (x : Int) : ev (sc k p) x = k*ev p x := by
  induction p with
  | nil => simp [sc,ev]
  | cons a p ih =>
    simp [sc,ev,ih]
    grind

theorem ev_mul (p q : Poly) (x : Int) : ev (mulP p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mulP,ev]
  | cons a p ih =>
    simp [mulP,ev_add,ev_sc,ev,ih]
    grind

theorem ev_pow (p : Poly) (n : Nat) (x : Int) : ev (powP p n) x = ev p x ^ n := by
  induction n with
  | zero => simp [powP,ev]
  | succ n ih =>
    simp [powP,ev_mul,ih,Int.pow_succ]
    grind

theorem ev_shift (p : Poly) (h x : Int) : ev (shiftP h p) x = ev p (x+h) := by
  induction p with
  | nil => simp [shiftP,ev]
  | cons a p ih =>
    simp [shiftP,ev_add,ev_sc,ev,ih]
    grind

theorem ev_nonnegative (p : Poly) (x : Int) (hx : 0 ≤ x)
    (hp : ∀ a ∈ p, 0 ≤ a) : 0 ≤ ev p x := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    exact Int.add_nonneg (hp a (by simp))
      (Int.mul_nonneg hx (ih (fun b hb => hp b (by simp [hb]))))

theorem ev_nonpositive (p : Poly) (x : Int) (hx : 0 ≤ x)
    (hp : ∀ a ∈ p, a ≤ 0) : ev p x ≤ 0 := by
  have h : 0 ≤ ev (sc (-1) p) x := by
    apply ev_nonnegative _ _ hx
    intro a ha
    induction p with
    | nil => simp [sc] at ha
    | cons b q ih =>
      simp only [sc,List.mem_cons] at ha
      rcases ha with he | he
      · rw [he]
        have hle := hp b (by simp)
        omega
      · exact ih (fun z hz => hp z (by simp [hz])) he
  rw [ev_sc] at h
  omega

theorem ev_head_positive (p : Poly) (x : Int) (hx : 0 ≤ x)
    (ph : 0 < p.headD 0) (hp : ∀ b ∈ p, 0 ≤ b) : 0 < ev p x := by
  cases p with
  | nil => simp at ph
  | cons a q =>
    change 0 < a at ph
    have hq := ev_nonnegative q x hx (fun b hb => hp b (by simp [hb]))
    exact Int.add_pos_of_pos_of_nonneg ph (Int.mul_nonneg hx hq)

theorem ev_head_negative (p : Poly) (x : Int) (hx : 0 ≤ x)
    (ph : p.headD 0 < 0) (hp : ∀ b ∈ p, b ≤ 0) : ev p x < 0 := by
  cases p with
  | nil => simp at ph
  | cons a q =>
    change a < 0 at ph
    have hq := ev_nonpositive q x hx (fun b hb => hp b (by simp [hb]))
    have h : x*ev q x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx hq
    change a + x * ev q x < 0
    omega

def plus : Poly → Poly → Poly → Poly → Nat → Poly :=
  fun x d e f n =>
  addP (addP (powP (addP x d) n) (powP (addP x e) n)) (powP (addP x f) n)

def pDiff (x d e t g : Poly) (n : Nat) : Poly :=
  let a := addP d e
  let b := addP a t
  let c := addP a g
  let f := addP b g
  addP (plus x d e f n)
    (sc (-1) (addP (addP (powP x n) (powP (addP x b) n)) (powP (addP x c) n)))

theorem ev_diff (x d e t g : Poly) (n : Nat) (s : Int) :
    ev (pDiff x d e t g n) s =
      (ev x s+ev d s)^n+(ev x s+ev e s)^n+(ev x s+ev d s+ev e s+ev t s+ev g s)^n
      - ((ev x s)^n+(ev x s+ev d s+ev e s+ev t s)^n+(ev x s+ev d s+ev e s+ev g s)^n) := by
  simp [pDiff,plus,ev_add,ev_sc,ev_pow]
  grind

end A230563

#print axioms A230563.rectangleInt
#print axioms A230563.square_gap
#print axioms A230563.second_center
#print axioms A230563.third_equal_product
#print axioms A230563.centered_coeff_sign
#print axioms A230563.variance_strict
#print axioms A230563.variance_uniform_scaled
#print axioms A230563.affine_delta
#print axioms A230563.lattice_num
#print axioms A230563.adjacent_lattice
#print axioms A230563.lattice_cut
#print axioms A230563.ev_add
#print axioms A230563.ev_sc
#print axioms A230563.ev_mul
#print axioms A230563.ev_pow
#print axioms A230563.ev_shift
#print axioms A230563.ev_nonnegative
#print axioms A230563.ev_nonpositive
#print axioms A230563.ev_head_positive
#print axioms A230563.ev_head_negative
#print axioms A230563.ev_diff

namespace A230563

def scaledX : Poly := [756,1116,-3888,1296]
def sd : Poly := [-324,216]
def se : Poly := [-324,324]
def st : Poly := [-324,108]
def sg : Poly := [324,648]
def high : Poly := pDiff scaledX sd se st sg 8
def low : Poly := pDiff (addP scaledX [-1]) sd se st sg 8

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem high_head : (shiftP 913 high).headD 0 < 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem high_coeffs :
  (shiftP 913 high).all (fun c => decide (c ≤ 0)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem low_head : 0 < (shiftP 913 low).headD 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem low_coeffs :
  (shiftP 913 low).all (fun c => decide (0 ≤ c)) = true := by decide +kernel

theorem noncentered_upper : ∀ s : Int, 913 ≤ s → ev high s < 0 := by
  intro s hs
  have h : 0 ≤ s-913 := by omega
  have hh := ev_head_negative (shiftP 913 high) (s-913) h high_head (by
    intro b hb
    simpa using List.all_eq_true.mp high_coeffs b hb)
  rw [ev_shift] at hh
  simpa [show s-913+913 = s by omega] using hh

theorem noncentered_lower : ∀ s : Int, 913 ≤ s → 0 < ev low s := by
  intro s hs
  have h : 0 ≤ s-913 := by omega
  have hh := ev_head_positive (shiftP 913 low) (s-913) h low_head (by
    intro b hb
    simpa using List.all_eq_true.mp low_coeffs b hb)
  rw [ev_shift] at hh
  simpa [show s-913+913 = s by omega] using hh

end A230563
#print axioms A230563.high_head
#print axioms A230563.high_coeffs
#print axioms A230563.low_head
#print axioms A230563.low_coeffs
#print axioms A230563.noncentered_upper
#print axioms A230563.noncentered_lower
