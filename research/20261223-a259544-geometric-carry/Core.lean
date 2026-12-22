import Lean

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

namespace GeometricMeanCollision

abbrev Digit := Bool × Bool

def bit (x : Bool) : Int := if x then 1 else 0

def coeff (p q : Int) (d : Digit) : Int :=
  p * bit d.1 - q * bit d.2

def cross (B p q : Int) : List Digit → Int
  | [] => 0
  | d :: ds => coeff p q d + B * cross B p q ds

def countA : List Digit → Int
  | [] => 0
  | d :: ds => bit d.1 + countA ds

def countB : List Digit → Int
  | [] => 0
  | d :: ds => bit d.2 + countB ds

def drift (p q : Int) (ds : List Digit) : Int :=
  q * countB ds - p * countA ds

def Carries (B p q : Int) : Int → List Digit → Int → Prop
  | c, [], e => c = e
  | c, d :: ds, e =>
      ∃ c' : Int, c + coeff p q d = B * c' ∧ Carries B p q c' ds e

theorem countA_append (xs ys : List Digit) :
    countA (xs ++ ys) = countA xs + countA ys := by
  induction xs with
  | nil => simp [countA]
  | cons a as ih =>
    simp [countA, ih, Int.add_assoc]

theorem countB_append (xs ys : List Digit) :
    countB (xs ++ ys) = countB xs + countB ys := by
  induction xs with
  | nil => simp [countB]
  | cons a as ih =>
    simp [countB, ih, Int.add_assoc]

theorem cross_append (B p q : Int) (xs ys : List Digit) :
    cross B p q (xs ++ ys) =
      cross B p q xs + B ^ xs.length * cross B p q ys := by
  induction xs with
  | nil => simp [cross]
  | cons a as ih =>
    simp only [List.cons_append, cross, ih, Int.mul_add, List.length_cons, Int.pow_succ]
    rw [← Int.mul_assoc B, Int.mul_comm B (B ^ as.length)]
    ac_rfl

theorem drift_append (p q : Int) (xs ys : List Digit) :
    drift p q (xs ++ ys) = drift p q xs + drift p q ys := by
  simp only [drift, countB_append, countA_append, Int.mul_add]
  omega

theorem carries_iff (B p q : Int) (ds : List Digit) (c e : Int) :
    Carries B p q c ds e ↔ c + cross B p q ds = B ^ ds.length * e := by
  induction ds generalizing c with
  | nil => simp [Carries, cross]
  | cons d ds ih =>
    simp only [Carries, ih, cross, List.length_cons, Int.pow_succ]
    rw [Int.mul_comm (B ^ ds.length) B, Int.mul_assoc]
    constructor
    · rintro ⟨c', h1, h2⟩
      rw [← h2, Int.mul_add]
      omega
    · intro h
      refine ⟨B ^ ds.length * e - cross B p q ds, ?_, by omega⟩
      rw [Int.mul_sub]
      omega

theorem zero_cycle_iff (B p q : Int) (ds : List Digit) :
    Carries B p q 0 ds 0 ↔ cross B p q ds = 0 := by
  simpa using carries_iff B p q ds 0 0

theorem zero_cycle_append (B p q : Int) (xs ys : List Digit)
    (hx : cross B p q xs = 0) (hy : cross B p q ys = 0) :
    cross B p q (xs ++ ys) = 0 := by
  simp [cross_append, hx, hy]

def repeatWord (ds : List Digit) : Nat → List Digit
  | 0 => []
  | n+1 => ds ++ repeatWord ds n

theorem repeat_length (ds : List Digit) (n : Nat) :
    (repeatWord ds n).length = n * ds.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

theorem repeat_cross_zero (B p q : Int) (ds : List Digit) (n : Nat)
    (h : cross B p q ds = 0) :
    cross B p q (repeatWord ds n) = 0 := by
  induction n with
  | zero => simp [repeatWord, cross]
  | succ n ih => simp [repeatWord, cross_append, h, ih]

theorem repeat_drift (p q : Int) (ds : List Digit) (n : Nat) :
    drift p q (repeatWord ds n) = (n : Int) * drift p q ds := by
  induction n with
  | zero => simp [repeatWord, drift, countA, countB]
  | succ n ih =>
    have h : ((n+1 : Nat) : Int) = (n : Int) + 1 := by omega
    simp only [repeatWord, drift_append, ih, h, Int.add_mul, Int.one_mul]
    exact Int.add_comm ..

theorem signs_balance (a z : Int) (ha : a < 0) (hz : 0 < z) :
    (z.toNat : Int) * a + ((-a).toNat : Int) * z = 0 := by
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ z), Int.toNat_of_nonneg (by omega : 0 ≤ -a)]
  rw [Int.neg_mul, Int.mul_comm z a]
  omega

theorem opposite_loop_construction (B p q : Int) (xs ys : List Digit)
    (hx : cross B p q xs = 0) (hy : cross B p q ys = 0)
    (ha : drift p q xs < 0) (hz : 0 < drift p q ys) :
    ∃ zs : List Digit, cross B p q zs = 0 ∧ drift p q zs = 0 ∧
      zs.length = (drift p q ys).toNat * xs.length +
          (-drift p q xs).toNat * ys.length := by
  refine ⟨repeatWord xs (drift p q ys).toNat ++ repeatWord ys (-drift p q xs).toNat,
    ?_, ?_, ?_⟩
  · simp [cross_append, repeat_cross_zero, hx, hy]
  · rw [drift_append, repeat_drift, repeat_drift]
    exact signs_balance _ _ ha hz
  · simp [repeat_length]

def value (B : Int) : List Bool → Int
  | [] => 0
  | d :: ds => bit d + B * value B ds

theorem cross_values (B p q : Int) (ds : List Digit) :
    cross B p q ds = p * value B (ds.map Prod.fst) - q * value B (ds.map Prod.snd) := by
  induction ds with
  | nil => simp [cross, value]
  | cons d ds ih =>
    simp only [cross, List.map_cons, value, ih, coeff, Int.mul_add, Int.mul_sub]
    rw [← Int.mul_assoc B, ← Int.mul_assoc B, Int.mul_comm B p, Int.mul_comm B q]
    rw [Int.mul_assoc, Int.mul_assoc]
    omega

theorem equal_means (B p q : Int) (ds : List Digit)
    (cx : cross B p q ds = 0) (dx : drift p q ds = 0) (hp : p ≠ 0) :
    value B (ds.map Prod.fst) * countB ds =
      value B (ds.map Prod.snd) * countA ds := by
  have h1 : p * value B (ds.map Prod.fst) = q * value B (ds.map Prod.snd) := by
    rw [cross_values] at cx
    omega
  have h2 : q * countB ds = p * countA ds := by
    unfold drift at dx
    omega
  have h3 :
      p * (value B (ds.map Prod.fst) * countB ds) =
      p * (value B (ds.map Prod.snd) * countA ds) := by
    rw [← Int.mul_assoc, h1, Int.mul_comm q, Int.mul_assoc, h2,
      ← Int.mul_assoc, Int.mul_comm (value B (ds.map Prod.snd)) p, Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_left hp h3

theorem central_carry_value (B : Int) (T : Nat) :
    B * B ^ T = B ^ (T + 1) := by
  rw [Int.pow_succ, Int.mul_comm]

theorem ordered_difference_unique (base i j k l : Nat)
    (hsize : 0 < base) (hij : j < i) (hkl : l < k) (hi : i < base) (hk : k < base)
    (h : 2*base*(i*i-j*j)+(i-j) = 2*base*(k*k-l*l)+(k-l)) :
    i-j = k-l := by
  have h2 : 0 < 2*base := by omega
  have h3 : i-j < 2*base := by omega
  have h4 : k-l < 2*base := by omega
  have e := congrArg (fun n : Nat => n % (2*base)) h
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add] at e
  simpa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] using e

def fromMasks (x y n : Nat) : List Digit :=
  (List.range n).map (fun i => (x.testBit i, y.testBit i))

theorem base2_witness :
    let ds := fromMasks 69 115 7
    cross 2 5 3 ds = 0 ∧ drift 5 3 ds = 0 ∧ countA ds = 3 ∧ countB ds = 5 := by decide

theorem base3_witness :
    let ds := fromMasks 142865 234695 18
    cross 3 10 7 ds = 0 ∧ drift 10 7 ds = 0 ∧ countA ds = 7 ∧ countB ds = 10 := by decide

theorem base4_witness :
    let ds := fromMasks 1532210477895433920586497725068289734638363530493431
      2221111312874968657752266812421598843482262711827725 171
    cross 4 157 145 ds = 0 ∧ drift 157 145 ds = 0 ∧ countA ds = 145 ∧ countB ds = 157 := by decide

#print axioms countA_append
#print axioms countB_append
#print axioms cross_append
#print axioms drift_append
#print axioms carries_iff
#print axioms zero_cycle_iff
#print axioms zero_cycle_append
#print axioms repeat_length
#print axioms repeat_cross_zero
#print axioms repeat_drift
#print axioms signs_balance
#print axioms opposite_loop_construction
#print axioms cross_values
#print axioms equal_means
#print axioms central_carry_value
#print axioms ordered_difference_unique
#print axioms base2_witness
#print axioms base3_witness
#print axioms base4_witness


theorem bit_bounds (x : Bool) : 0 ≤ bit x ∧ bit x ≤ 1 := by
  cases x <;> decide

theorem countA_bounds (ds : List Digit) : 0 ≤ countA ds ∧ countA ds ≤ (ds.length : Int) := by
  induction ds with
  | nil => simp [countA]
  | cons d ds ih =>
    have hd := bit_bounds d.1
    simp only [countA, List.length_cons]
    omega

theorem countB_bounds (ds : List Digit) : 0 ≤ countB ds ∧ countB ds ≤ (ds.length : Int) := by
  induction ds with
  | nil => simp [countB]
  | cons d ds ih =>
    have hd := bit_bounds d.2
    simp only [countB, List.length_cons]
    omega

theorem both_positive_of_cross (B p q : Int) (ds : List Digit)
    (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (h : cross B p q ds = 0)
    (ha : 0 < countA ds ∨ 0 < countB ds) :
    0 < countA ds ∧ 0 < countB ds := by
  have bitv (t : List Bool) (d : Int) :
      d = (t.map bit).sum → (0 < d ↔ 0 < value B t) := by
    intro hd
    subst d
    induction t with
    | nil => simp [value]
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, value]
      have hn (v : List Bool) : 0 ≤ value B v := by
        induction v with
        | nil => simp [value]
        | cons h t ih =>
          exact Int.add_nonneg (bit_bounds h).1 (Int.mul_nonneg (Int.le_of_lt hB) ih)
      have hs (v : List Bool) : 0 ≤ (v.map bit).sum := by
        induction v with
        | nil => simp
        | cons h t ih =>
          exact Int.add_nonneg (bit_bounds h).1 ih
      by_cases hb : a
      · simp [hb, bit]
        have hm := Int.mul_nonneg (Int.le_of_lt hB) (hn as)
        have hv := hs as
        omega
      · have e : 0 < B * value B as ↔ 0 < value B as := by
          simpa using (Int.mul_lt_mul_left (b:=0) (c:=value B as) hB)
        simpa [hb, bit, e] using ih
  have hA : countA ds = ((ds.map Prod.fst).map bit).sum := by
    clear h ha
    induction ds with
    | nil => simp [countA]
    | cons d ds ih =>
      simp only [countA, List.map_cons, List.sum_cons, ih]
  have hB' : countB ds = ((ds.map Prod.snd).map bit).sum := by
    clear h ha hA
    induction ds with
    | nil => simp [countB]
    | cons d ds ih =>
      simp only [countB, List.map_cons, List.sum_cons, ih]
  have ha' := bitv (ds.map Prod.fst) (countA ds) hA
  have hb' := bitv (ds.map Prod.snd) (countB ds) hB'
  rw [cross_values] at h
  rcases ha with ha | hb
  · have hz := Int.mul_pos hp (ha'.mp ha)
    have hz' : 0 < q * value B (ds.map Prod.snd) := by omega
    have hv : 0 < value B (ds.map Prod.snd) :=
      (Int.mul_lt_mul_left (b:=0) (c:=value B (ds.map Prod.snd)) hq).mp (by simpa using hz')
    exact ⟨ha,hb'.mpr hv⟩
  · have hz := Int.mul_pos hq (hb'.mp hb)
    have hz' : 0 < p * value B (ds.map Prod.fst) := by omega
    have hv : 0 < value B (ds.map Prod.fst) :=
      (Int.mul_lt_mul_left (b:=0) (c:=value B (ds.map Prod.fst)) hp).mp (by simpa using hz')
    exact ⟨ha'.mpr hv,hb⟩

theorem drift_of_sizes (p q : Int) (ds : List Digit)
    (hA : countA ds = q) (hB : countB ds = p) : drift p q ds = 0 := by
  simp [drift,hA,hB,Int.mul_comm]

theorem lower_upper_carry (B p q c d : Int) (a b : Bool)
    (hB : 1 < B) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : -q ≤ (B-1)*c) (hu : (B-1)*c ≤ p)
    (hs : c + coeff p q (a,b) = B*d) :
    -q ≤ (B-1)*d ∧ (B-1)*d ≤ p := by
  have hz : 0 ≤ B-1 := by omega
  have hB' : 0 < B := by omega
  have hw : -q ≤ coeff p q (a,b) ∧ coeff p q (a,b) ≤ p := by
    cases a <;> cases b <;> simp [coeff,bit] <;> omega
  have lo := Int.mul_le_mul_of_nonneg_left hw.1 hz
  have hi := Int.mul_le_mul_of_nonneg_left hw.2 hz
  have h0 := congrArg (fun z : Int => (B-1)*z) hs
  simp only [Int.mul_add,← Int.mul_assoc] at h0
  rw [Int.mul_comm (B-1) B, Int.mul_assoc] at h0
  have eqL : (B-1)*(-q) - q = B*(-q) := by
    rw [Int.sub_mul, Int.one_mul]; omega
  have eqU : (B-1)*p + p = B*p := by
    rw [Int.sub_mul, Int.one_mul]; omega
  have lm : B*(-q) ≤ B*((B-1)*d) := by omega
  have um : B*((B-1)*d) ≤ B*p := by omega
  exact ⟨Int.le_of_mul_le_mul_left lm hB',Int.le_of_mul_le_mul_left um hB'⟩

theorem carry_drift_signs (p q b : Int)
    (hg : q < p) (hb : 0 < b)
    (hr : p*(b*b-b+1) < q*(b*b)) :
    q*b-p*b < 0 ∧ 0 < q*(b*b)-p*(b*b-b+1) := by
  have hm := Int.mul_lt_mul_of_pos_right hg hb
  omega

#print axioms bit_bounds
#print axioms countA_bounds
#print axioms countB_bounds
#print axioms both_positive_of_cross
#print axioms drift_of_sizes
#print axioms lower_upper_carry
#print axioms carry_drift_signs


theorem ruler_quotient {p a b c d u v : Int} (hp : 0 < p)
    (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < p)
    (hc : 0 ≤ c ∧ c < p) (hd : 0 ≤ d ∧ d < p)
    (h : 2*p*u + a - b = 2*p*v + c - d) : u = v := by
  rcases Int.lt_trichotomy u v with huv | heq | hvu
  · have hu : u+1 ≤ v := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hu (by omega : 0 ≤ 2*p)
    rw [Int.mul_add, Int.mul_one] at hm
    omega
  · exact heq
  · have hv : v+1 ≤ u := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hv (by omega : 0 ≤ 2*p)
    rw [Int.mul_add, Int.mul_one] at hm
    omega

theorem one_carry_in_context (B : Int) (T : Nat) (left right : Int) :
    left + B * B^T + right = left + B^(T+1) + right := by
  rw [central_carry_value]

#print axioms ruler_quotient
#print axioms one_carry_in_context

end GeometricMeanCollision
