import Init

/-!
A288760: exact arithmetic certificates for the paper frontier induction.
All coordinates are nonnegative naturals.  Reduction of a positive
fraction divides both raw coordinates by the same positive integer.
-/
namespace ArithmeticFrontier

theorem reduce_le {a b g : Nat} (hg : 0 < g) (h : a*g = b) : a ≤ b := by
  calc
    a = a*1 := by simp
    _ ≤ a*g := Nat.mul_le_mul_left a (by omega)
    _ = b := h

theorem reduce_lt_when_even {a b g t : Nat} (hg : 2 ≤ g)
    (h : a*g = b) (hb : b < 2*t) : a < t := by
  have hh := Nat.mul_le_mul_left a hg
  rw [h, Nat.mul_comm a 2] at hh
  omega

theorem cancel_two {a b : Nat} (ha : 2 ∣ a) (hb : 2 ∣ b) (hp : 0 < a) :
    2 ≤ a.gcd b :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (by
    intro hz
    have h := Nat.gcd_dvd_left a b
    simp [hz, Nat.ne_of_gt hp] at h)) (Nat.dvd_gcd ha hb)

theorem two_nonint_cap {q l : Nat} (hq : 0 < q) (hl : 16*l ≤ 11*q) :
    2*(l*l) < q*q := by
  have h := Nat.mul_le_mul hl hl
  have h1 : (16*l)*(16*l) = 256*(l*l) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc l 16 l, Nat.mul_comm l 16, Nat.mul_assoc,
      ← Nat.mul_assoc]
  have h2 : (11*q)*(11*q) = 121*(q*q) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc q 11 q, Nat.mul_comm q 11, Nat.mul_assoc,
      ← Nat.mul_assoc]
  rw [h1, h2] at h
  have hq2 := Nat.mul_pos hq hq
  omega

theorem two_nonint_raw {a b c d l : Nat} (hx : a+b ≤ l) (hy : c+d ≤ l) :
    a*d+b*c+b*d ≤ l*l ∧
    (a*d-b*c)+b*d ≤ l*l ∧
    a*c+b*d ≤ l*l ∧
    a*d+b*c ≤ l*l := by
  have h := Nat.mul_le_mul hx hy
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at h
  omega

theorem int_add_lower_den {q h x c d : Nat}
    (hq : q = 2*h) (hh : 2 ≤ h) (hx : x ≤ q)
    (hc : c ≤ h+1) (hd : d < h) :
    x*d+c < q*h ∧ x*d+c+d ≤ q*h := by
  have h1 := Nat.mul_le_mul hx (show d ≤ d from Nat.le_refl d)
  have h2 := Nat.mul_le_mul_left q (show d+1 ≤ h by omega)
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

theorem int_add_max_den {q h x : Nat} (hq : q = 2*h) (hh : 2 ≤ h)
    (hx : x < q) : x*h+1 < q*h := by
  have h1 := Nat.mul_le_mul_right h (show x+1 ≤ q by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem int_add_corner (q h : Nat) :
    q*h+1+h = q*h+h+1 ∧ (q*h+1)-1 = q*h := by omega

theorem int_mul_ordinary {q h x a b : Nat} (hq : 0 < q) (hx : x ≤ q)
    (ha : a < h) (hb : b ≤ h) :
    x*a < q*h ∧ x*a+b ≤ q*h+h := by
  have h1 := Nat.mul_le_mul_right a hx
  have h2 := Nat.mul_lt_mul_of_pos_left ha hq
  omega

theorem int_mul_special_small {q h x b : Nat}
    (hq : q = 2*h) (hh : 8 ≤ h) (hx : 4*x ≤ 3*q) (hb : b ≤ h) :
    x*(h+1)+b < q*h := by
  have h1 := Nat.mul_le_mul_right (h+1) hx
  simp only [Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at h1
  have h2 := Nat.mul_le_mul_left q (show 8 ≤ h by omega)
  have h3 : q*8 = 8*q := Nat.mul_comm q 8
  rw [h3] at h2
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem int_mul_special_big {q h b : Nat}
    (hq : q = 2*h) (hh : 8 ≤ h) (hb : b ≤ h) :
    q*(h+1)+b < 2*(q*h) := by
  have h1 := Nat.mul_le_mul_left q (show 8 ≤ h by omega)
  rw [Nat.mul_comm q 8] at h1
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem quotient_threshold {q h t a b : Nat} (hq : q = 2*h)
    (hh : h = 2*t) (ht : 0 < t) (ha : a ≤ q) (hb : b ≤ h)
    (he : h*h ≤ a*b) : h ≤ a ∧ t ≤ b := by
  have H1 : 0 < h := by omega
  constructor
  · by_cases hn : h ≤ a
    · exact hn
    have hb1 : a < h := by omega
    have h1 := Nat.mul_le_mul_left a hb
    have h2 := Nat.mul_lt_mul_of_pos_right hb1 H1
    omega
  · by_cases hn : t ≤ b
    · exact hn
    have hb1 : b < t := by omega
    have hp : 0 < q := by omega
    have h1 := Nat.mul_le_mul_right b ha
    have h2 := Nat.mul_lt_mul_of_pos_left hb1 hp
    have h3 : q*t = h*h := by
      rw [hq, Nat.mul_assoc, Nat.mul_comm h t, ← Nat.mul_assoc, ← hh]
    omega

theorem quotient_cap_eq {q h a b : Nat}
    (hq : 0 < q) (hh : 0 < h) (ha : a ≤ q) (hb : b ≤ h)
    (he : q*h ≤ a*b) : a=q ∧ b=h := by
  constructor
  · by_cases hn : a = q
    · exact hn
    have h1 := Nat.mul_le_mul_left a hb
    have h2 := Nat.mul_lt_mul_of_pos_right (show a < q by omega) hh
    omega
  · by_cases hn : b = h
    · exact hn
    have h1 := Nat.mul_le_mul_right b ha
    have h2 := Nat.mul_lt_mul_of_pos_left (show b < h by omega) hq
    omega

theorem coord_product_shell {q h a b : Nat}
    (hq : 0 < q) (ha : a ≤ q) (hb : b ≤ q)
    (he : q*h ≤ a*b) : h ≤ a ∧ h ≤ b := by
  constructor
  · by_cases hn : h ≤ a
    · exact hn
    have h1 := Nat.mul_le_mul_left a hb
    have h2 := Nat.mul_lt_mul_of_pos_right (show a < h by omega) hq
    rw [Nat.mul_comm h q] at h2
    omega
  · by_cases hn : h ≤ b
    · exact hn
    have h1 := Nat.mul_le_mul_right b ha
    have h2 := Nat.mul_lt_mul_of_pos_left (show b < h by omega) hq
    omega

def shell16 : List Nat := [16,12,9,8]
def shellProducts : List Nat := (shell16.flatMap fun a => shell16.map (a*·)).eraseDups

theorem shell_product_check :
    (shellProducts.filter (fun p => 128 ≤ p)) = [256,192,144,128] := by decide

theorem shell_strict_half :
    ∀ a ∈ shell16, ∀ b ∈ shell16, a*b=128 → (a=16 ∧ b=8) ∨ (a=8 ∧ b=16) := by
  simp [shell16]

theorem odd_factor_2 {u : Nat} (hu : u % 2 = 1) : Nat.Coprime u 2 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec, hu]
  decide

theorem odd_dvd_strip {u v k : Nat} (hu : u % 2 = 1)
    (h : u ∣ 2^k*v) : u ∣ v :=
  ((odd_factor_2 hu).pow_right k).dvd_of_dvd_mul_left h

theorem oddpart_product {a b x y i j : Nat}
    (ha : a=2^i*x) (hb : b=2^j*y) (hx : x % 2=1) (hy : y % 2=1) :
    a*b = 2^(i+j)*(x*y) ∧ (x*y)%2=1 := by
  constructor
  · rw [ha,hb,Nat.pow_add]
    ac_rfl
  · rw [Nat.mul_mod, hx, hy]

theorem oddpart_reduce {r raw u v i j : Nat}
    (hr : r=2^i*u) (hraw : raw=2^j*v)
    (hu : u % 2=1) (hp : 0 < v) (hh : r ∣ raw) : u ≤ v := by
  have h : u ∣ r := by rw [hr]; exact Nat.dvd_mul_left u (2^i)
  have h' := Nat.dvd_trans h hh
  rw [hraw] at h'
  exact Nat.le_of_dvd hp (odd_dvd_strip hu h')

theorem odd_den_witness {d a j : Nat} (hd : d % 2=1) (ha : a % 2=1) :
    ((2^j).gcd (d*a)) = 1 := by
  have hodd : (d*a)%2=1 := by rw [Nat.mul_mod,hd,ha]
  rw [Nat.gcd_comm]
  exact ((odd_factor_2 hodd).pow_right j).gcd_eq_one

theorem min_integer_comparison {q a b : Nat} (_hq : 0 < q)
    (ha : 3 ≤ a) (hb : 4*b ≤ q) : 12*b ≤ a*q := by
  have h1 := Nat.mul_le_mul_left 3 hb
  have h2 := Nat.mul_le_mul_right q ha
  rw [← Nat.mul_assoc] at h1
  omega

theorem min_two_strict {q b : Nat} (hb : 6*b<q) : 12*b < 2*q := by omega

theorem magnitude_upper_product {x y q m : Nat} (hx : x ≤ q)
    (hy : 12*y ≤ m) : 12*(x*y) ≤ q*m := by
  have h := Nat.mul_le_mul hx hy
  calc
    12*(x*y) = x*(12*y) := by ac_rfl
    _ ≤ q*m := h

theorem minimum_ratio_contract {q d : Nat} (hq : 0 < q)
    (h : 27 ≤ q) (hd : 6*d < q) :
    6*(d*(q/2+1)) < q*q := by
  have hhalf : q/2+1 < q := by omega
  have hp := Nat.mul_lt_mul_of_pos_left hhalf hq
  have hmul := Nat.mul_le_mul_right (q/2+1) (show 6*d ≤ q by omega)
  rw [Nat.mul_assoc] at hmul
  omega

def rawNorm (a b : Nat) : Nat × Nat :=
  let g := a.gcd b
  if b=0 then (0,1) else (a/g,b/g)

def extend (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  (xs.flatMap fun (a,b) => xs.flatMap fun (c,d) =>
    [rawNorm (a*d+b*c) (b*d), rawNorm (a*d-b*c) (b*d),
     rawNorm (a*c) (b*d), rawNorm (a*d) (b*c)]).eraseDups

def reach (n : Nat) : List (Nat × Nat) :=
  match n with
  | 0 => [(1,1)]
  | n+1 => extend (reach n)

theorem base_counts : (List.range 4).map (fun n => (reach n).length) =
    [1,3,6,24] := by decide

theorem base3_num :
    ((reach 3).filter (fun x => 8 ≤ x.1)).length = 5 ∧
    [(16,1),(12,1),(9,1),(8,1),(9,2)].all (fun x => (reach 3).contains x) = true := by decide

theorem base3_den :
    ((reach 3).filter (fun x => 4 ≤ x.2)).length = 4 ∧
    [(1,8),(1,6),(1,4),(3,4)].all (fun x => (reach 3).contains x) = true := by decide

theorem base3_caps :
    (reach 3).all (fun (a,b) => a ≤ 16 && b ≤ 8 && (b=1 || a+b≤11) &&
      (b%2=1 → b≤3)) = true := by decide

theorem scaled_frontier_square (n : Nat) :
    2^(2^(n+1)) = 2^(2^n)*2^(2^n) := by
  rw [Nat.pow_succ 2 n, Nat.pow_mul, Nat.pow_two]

theorem special_coprime {q h k : Nat} (hh : h=2^k) :
    Nat.Coprime (q*h+1) h := by
  have ho : (q*h+1)%2=1 ∨ k=0 := by
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      left
      rw [hh, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mod, Nat.mul_mod]
      simp
  rcases ho with ho | hk
  · have h1 := (odd_factor_2 ho).pow_right k
    rw [← hh] at h1
    exact h1
  · simp [hh,hk,Nat.Coprime]

theorem deficit_ratio_comparison {q h d : Nat} (hh : q=2*h) (hp : 2≤h) (hd : 0<d) :
    d*(h+1) < d*q :=
  Nat.mul_lt_mul_of_pos_left (by omega) hd

#print axioms scaled_frontier_square
#print axioms special_coprime
#print axioms deficit_ratio_comparison
#print axioms reduce_le
#print axioms reduce_lt_when_even
#print axioms cancel_two
#print axioms two_nonint_cap
#print axioms two_nonint_raw
#print axioms int_add_lower_den
#print axioms int_add_max_den
#print axioms int_add_corner
#print axioms int_mul_ordinary
#print axioms int_mul_special_small
#print axioms int_mul_special_big
#print axioms quotient_threshold
#print axioms quotient_cap_eq
#print axioms coord_product_shell
#print axioms shell_product_check
#print axioms shell_strict_half
#print axioms odd_factor_2
#print axioms odd_dvd_strip
#print axioms oddpart_product
#print axioms oddpart_reduce
#print axioms odd_den_witness
#print axioms min_integer_comparison
#print axioms min_two_strict
#print axioms magnitude_upper_product
#print axioms minimum_ratio_contract
#print axioms base_counts
#print axioms base3_num
#print axioms base3_den
#print axioms base3_caps
end ArithmeticFrontier
