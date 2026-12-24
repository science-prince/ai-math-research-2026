import Init
set_option maxRecDepth 10000
namespace DidoZonotope
abbrev V := Int × Int
def add (x y : V) : V := (x.1 + y.1, x.2 + y.2)
def sub (x y : V) : V := (x.1 - y.1, x.2 - y.2)
def sc (k : Int) (x : V) : V := (k * x.1, k * x.2)
def cross (x y : V) : Int := x.1*y.2-x.2*y.1
def even (x : V) : Prop := x.1 % 2 = 0 ∧ x.2 % 2 = 0
def sameParity (x y : V) : Prop := even (sub x y)
def sumV (l : List V) : V := l.foldr add (0,0)
theorem cross_add_left (x y z : V) : cross (add x y) z = cross x z + cross y z := by
  simp only [cross, add, Int.add_mul]
  omega
theorem cross_add_right (x y z : V) : cross x (add y z) = cross x y + cross x z := by
  simp only [cross, add, Int.mul_add]
  omega
theorem cross_skew (x y : V) : cross x y = -cross y x := by
  simp [cross, Int.mul_comm]
  omega
theorem cross_retain_loss (x u y v : V) :
    cross (add x u) (add y v) - cross x y =
      cross u (add y v) + cross (add x u) v - cross u v := by
  simp only [cross_add_left, cross_add_right]
  omega
theorem pairCapIndex (K P H D : Int) (h : K = P + H - D) :
    K - P = H-D := by omega
theorem loss_bm (A L : Nat) (hl : L ≤ 2 * A) :
    (2*A-L)*(2*A-L) + (2*A)*L ≤ (2*A)*(2*A) := by
  have hh : (2*A-L) + L = 2*A := by omega
  have h1 : (2*A-L)*(2*A-L)+(2*A-L)*L=(2*A-L)*(2*A) := by rw [← Nat.mul_add, hh]
  have h2 : (2*A-L)*(2*A)+L*(2*A)=(2*A)*(2*A) := by rw [← Nat.add_mul, hh]
  have h3 : (2*A)*L = L*(2*A) := Nat.mul_comm ..
  omega
theorem even_add {x y : V} (hx : even x) (hy : even y) : even (add x y) := by
  rcases hx with ⟨hx, hx'⟩
  rcases hy with ⟨hy, hy'⟩
  constructor <;> simp only [add] <;> omega
theorem sameParity_add {x y u v : V} (hx : sameParity x y) (hu : sameParity u v) :
    sameParity (add x u) (add y v) := by
  rcases hx with ⟨hx, hx'⟩
  rcases hu with ⟨hu, hu'⟩
  constructor <;> simp only [sub, add] at * <;> omega
theorem generic_d4_even (a b m : Int) :
    even (sumV [sc m (a,b), sc m (-a,b), sc m (b,a), sc m (-b,a)]) := by
  simp only [sumV, List.foldr_cons, List.foldr_nil, sc, add, Int.mul_neg, even]
  constructor <;> omega
theorem diagonal_d4_even (m : Int) :
    even (sumV [sc m (1,1), sc m (-1,1)]) := by
  simp only [sumV, List.foldr_cons, List.foldr_nil, sc, add, Int.mul_neg, Int.mul_one, even]
  constructor <;> omega
theorem axis_d4 (m : Int) : sumV [sc m (1,0), sc m (0,1)] = (m,m) := by
  simp [sumV, sc, add]
theorem sign_parity (u : V) (b : Bool) : sameParity (if b then u else sc (-1) u) u := by
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, sc, sameParity, even, sub, Int.neg_mul, Int.one_mul] <;> constructor <;> omega
theorem signed_deficit_parity (u : V) (k m : Int) (b : Bool) :
    sameParity
      (add (if b then sc m u else sc (-m) u) (sc (k-m) u))
      (sc k u) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, sc, add, Int.neg_mul, Int.sub_mul, sameParity, even, sub]
    constructor <;> omega
  · simp only [if_true, sc, add, Int.sub_mul, sameParity, even, sub]
    constructor <;> omega
theorem list_even (l : List V) (h : ∀ x ∈ l, even x) : even (sumV l) := by
  induction l with
  | nil => simp [even, sumV]
  | cons x xs ih =>
    apply even_add (h x (by simp))
    apply ih
    intro v hv
    exact h v (by simp [hv])
theorem closure_parity (used deficit cap : V) (hc : used = (0,0))
    (hp : sameParity (add used deficit) cap) (h1 : cap.1 % 2 = 1) (h2 : cap.2 % 2 = 1) :
    deficit.1 % 2 = 1 ∧ deficit.2 % 2 = 1 := by
  subst used
  rcases hp with ⟨hp,hp'⟩
  constructor <;> simp only [add, sub] at * <;> omega
theorem odd_min_normSq (v : V) (hx : v.1 % 2 = 1) (hy : v.2 % 2 = 1) :
    2 ≤ v.1.natAbs*v.1.natAbs+v.2.natAbs*v.2.natAbs := by
  have x : 1 ≤ v.1.natAbs := by omega
  have y : 1 ≤ v.2.natAbs := by omega
  have x2 := Nat.mul_le_mul x x
  have y2 := Nat.mul_le_mul y y
  omega
def neg (u : V) : V := (-u.1, -u.2)
theorem add_assocV (u v w : V) : add (add u v) w = add u (add v w) := by
  apply Prod.ext <;> simp only [add] <;> omega
theorem sumV_append (a b : List V) : sumV (a++b) = add (sumV a) (sumV b) := by
  induction a with
  | nil => simp [sumV, add]
  | cons x xs ih =>
    change add x (sumV (xs++b)) = add (add x (sumV xs)) (sumV b)
    rw [ih, add_assocV]
theorem sumV_neg (a : List V) : sumV (a.map neg) = neg (sumV a) := by
  induction a with
  | nil => simp [sumV, neg]
  | cons x xs ih =>
    change add (neg x) (sumV (xs.map neg)) = neg (add x (sumV xs))
    rw [ih]
    apply Prod.ext <;> simp only [add, neg] <;> omega
theorem cross_self_neg (u : V) : cross u (neg u) = 0 := by
  simp [cross, neg, Int.mul_neg, Int.mul_comm]
def pairCross : List V → Int
  | [] => 0
  | v :: vs => cross v (sumV vs) + pairCross vs
theorem pairCross_append (a b : List V) :
    pairCross (a++b) = pairCross a + pairCross b + cross (sumV a) (sumV b) := by
  induction a with
  | nil => simp [pairCross, sumV, cross]
  | cons x xs ih =>
    change cross x (sumV (xs++b)) + pairCross (xs++b) =
      cross x (sumV xs) + pairCross xs + pairCross b + cross (add x (sumV xs)) (sumV b)
    rw [sumV_append, ih, cross_add_right, cross_add_left]
    omega
theorem pairCross_neg (a : List V) : pairCross (a.map neg) = pairCross a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change cross (neg x) (sumV (xs.map neg)) + pairCross (xs.map neg) = _
    rw [sumV_neg, ih]
    simp [pairCross, cross, neg, Int.neg_mul_neg]
theorem zonotope_doubled_walk (a : List V) :
    pairCross (a ++ a.map neg) = 2 * pairCross a := by
  rw [pairCross_append, sumV_neg, pairCross_neg, cross_self_neg]
  omega
def walkArea (p : V) : List V → Int
  | [] => 0
  | v :: vs => cross p v + walkArea (add p v) vs
theorem walkArea_pairCross (p : V) (a : List V) :
    walkArea p a = cross p (sumV a) + pairCross a := by
  induction a generalizing p with
  | nil => simp [walkArea, sumV, pairCross, cross]
  | cons x xs ih =>
    change cross p x + walkArea (add p x) xs =
      cross p (add x (sumV xs)) + (cross x (sumV xs) + pairCross xs)
    rw [ih, cross_add_left, cross_add_right]
    omega
theorem symmetric_walk_area (a : List V) :
    walkArea (0,0) (a++a.map neg) = 2 * pairCross a := by
  rw [walkArea_pairCross, zonotope_doubled_walk]
  simp [cross]
theorem missing_mul_bound (r p d : Nat) (h : 1 ≤ p) (hr : r < (p+1)*d) :
    r < 2*(p*d) := by
  have hp : p+1 ≤ p+p := by omega
  have hm := Nat.mul_le_mul_right d hp
  simp only [Nat.add_mul, Nat.one_mul] at hm hr
  omega
theorem odd_fourier_factor (k : Nat) (hk : 3 ≤ k) :
    8*(k*k) ≤ 9*(k*k-1) := by
  have h := Nat.mul_le_mul hk hk
  omega
theorem sameParity_zero (u : V) (h : even u) : sameParity u (0,0) := by
  simpa [sameParity, sub] using h
theorem list_sameParity (l : List (V × V)) (h : ∀ p ∈ l, sameParity p.1 p.2) :
    sameParity (sumV (l.map Prod.fst)) (sumV (l.map Prod.snd)) := by
  induction l with
  | nil => simp [sumV, sameParity, sub, even]
  | cons p ps ih =>
    change sameParity (add p.1 (sumV (ps.map Prod.fst))) (add p.2 (sumV (ps.map Prod.snd)))
    apply sameParity_add (h p (by simp))
    apply ih
    intro q hq
    exact h q (by simp [hq])
theorem sumV_pairAdd (l : List (V × V)) :
    sumV (l.map fun p => add p.1 p.2) = add (sumV (l.map Prod.fst)) (sumV (l.map Prod.snd)) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change add (add p.1 p.2) (sumV (ps.map fun p => add p.1 p.2)) =
      add (add p.1 (sumV (ps.map Prod.fst))) (add p.2 (sumV (ps.map Prod.snd)))
    rw [ih]
    apply Prod.ext <;> simp only [add] <;> omega
def mixedPairs : List (V × V) → Int
  | [] => 0
  | p :: ps =>
    cross p.1 (sumV (ps.map Prod.snd)) + cross p.2 (sumV (ps.map Prod.fst)) + mixedPairs ps
theorem pairCross_mixed (l : List (V × V)) :
    pairCross (l.map fun p => add p.1 p.2) =
    pairCross (l.map Prod.fst) + pairCross (l.map Prod.snd) + mixedPairs l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, pairCross, mixedPairs, sumV_pairAdd, ih, cross_add_left, cross_add_right]
    omega
theorem global_cap_loss (l : List (V × V)) :
    pairCross (l.map fun p => add p.1 p.2) - pairCross (l.map Prod.fst) =
    pairCross (l.map Prod.snd) + mixedPairs l := by
  rw [pairCross_mixed]
  omega
def mainA (A T : Int) : Int := A - (A - 2*T) % 3
def mainB (B T : Int) : Int := B - (B - T) % 2
theorem mainA_bounds (A T : Int) : A-2 ≤ mainA A T ∧ mainA A T ≤ A := by
  unfold mainA
  constructor <;> omega
theorem mainA_balance (A T : Int) :
    2*mainA A T + 3*((T-2*mainA A T)/3) = T := by
  unfold mainA
  omega
theorem mainB_bounds (B T : Int) : B-1 ≤ mainB B T ∧ mainB B T ≤ B := by
  unfold mainB
  constructor <;> omega
theorem mainB_balance (B T : Int) :
    2*((T-3*mainB B T)/2) + 3*mainB B T = T := by
  unfold mainB
  omega
theorem horizontal_correction (e a b : Int) :
    sumV [sc e (1,0), sc a (2,1), sc a (2,-1), sc b (3,1), sc b (3,-1)] = (e+4*a+6*b,0) := by
  simp only [sumV,List.foldr_cons,List.foldr_nil,sc,add,Int.mul_zero,Int.mul_one,Int.mul_neg]
  apply Prod.ext
  · simp only []
    omega
  · simp only []
    omega
theorem vertical_correction (e a b : Int) :
    sumV [sc e (0,1), sc a (1,2), sc a (-1,2), sc b (1,3), sc b (-1,3)] = (0,e+4*a+6*b) := by
  simp only [sumV,List.foldr_cons,List.foldr_nil,sc,add,Int.mul_zero,Int.mul_one,Int.mul_neg]
  apply Prod.ext
  · simp only []
    omega
  · simp only []
    omega
end DidoZonotope

#print axioms DidoZonotope.cross_add_left
#print axioms DidoZonotope.cross_add_right
#print axioms DidoZonotope.cross_skew
#print axioms DidoZonotope.cross_retain_loss
#print axioms DidoZonotope.pairCapIndex
#print axioms DidoZonotope.loss_bm
#print axioms DidoZonotope.even_add
#print axioms DidoZonotope.sameParity_add
#print axioms DidoZonotope.generic_d4_even
#print axioms DidoZonotope.diagonal_d4_even
#print axioms DidoZonotope.axis_d4
#print axioms DidoZonotope.sign_parity
#print axioms DidoZonotope.signed_deficit_parity
#print axioms DidoZonotope.list_even
#print axioms DidoZonotope.closure_parity
#print axioms DidoZonotope.odd_min_normSq
#print axioms DidoZonotope.add_assocV
#print axioms DidoZonotope.sumV_append
#print axioms DidoZonotope.sumV_neg
#print axioms DidoZonotope.cross_self_neg
#print axioms DidoZonotope.pairCross_append
#print axioms DidoZonotope.pairCross_neg
#print axioms DidoZonotope.zonotope_doubled_walk
#print axioms DidoZonotope.walkArea_pairCross
#print axioms DidoZonotope.symmetric_walk_area
#print axioms DidoZonotope.missing_mul_bound
#print axioms DidoZonotope.odd_fourier_factor
#print axioms DidoZonotope.sameParity_zero
#print axioms DidoZonotope.list_sameParity
#print axioms DidoZonotope.sumV_pairAdd
#print axioms DidoZonotope.pairCross_mixed
#print axioms DidoZonotope.global_cap_loss
#print axioms DidoZonotope.mainA_bounds
#print axioms DidoZonotope.mainA_balance
#print axioms DidoZonotope.mainB_bounds
#print axioms DidoZonotope.mainB_balance
#print axioms DidoZonotope.horizontal_correction
#print axioms DidoZonotope.vertical_correction
