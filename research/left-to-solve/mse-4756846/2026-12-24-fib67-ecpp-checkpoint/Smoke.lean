import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Bits
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LucasPrimality

namespace Fib67Check

open WeierstrassCurve WeierstrassCurve.Affine

private def curve {R : Type*} (a b : R) [Zero R] : Affine R :=
  ⟨0, 0, 0, a, b⟩

private abbrev AP (R : Type*) := Option (R × R)

private def transport {R S} (f : R → S) : AP R → AP S :=
  Option.map fun (x,y) => (f x, f y)

private def coords {F : Type*} [CommRing F] {W : Affine F} : W.Point → AP F
  | .zero => none
  | .some x y _ => some (x,y)

private lemma negY_curve {F : Type*} [CommRing F] (a b x y : F) :
    (curve a b).negY x y = -y := by simp [curve, Affine.negY]

private def endSlope {N : ℕ} (x y u numer denom : ZMod N) : Option (AP (ZMod N)) :=
  let e := denom⁻¹
  if denom * e = 1 then
    let l := numer * e
    let x3 := l ^ 2 - x - u
    some (some (x3, l * (x - x3) - y))
  else none

private def ecAdd {N : ℕ} (a : ZMod N) : AP (ZMod N) → AP (ZMod N) → Option (AP (ZMod N))
  | none, p => some p
  | p, none => some p
  | some (x,y), some (u,v) =>
    if x = u then
      if y = -v then some none
      else if y = v then endSlope x y u (3 * x ^ 2 + a) (2 * y)
      else none
    else endSlope x y u (y-v) (x-u)

private lemma mul_inv_transport {N : ℕ} {F : Type*} [Field F] (f : ZMod N →+* F)
    {d : ZMod N} (h : d * d⁻¹ = 1) : f d ≠ 0 ∧ f d⁻¹ = (f d)⁻¹ := by
  have hf : f d * f d⁻¹ = 1 := by simpa only [map_mul, map_one] using congrArg f h
  have hz : f d ≠ 0 := by intro e; rw [e, zero_mul] at hf; exact zero_ne_one hf
  exact ⟨hz, eq_inv_of_mul_eq_one_right hf⟩

private lemma endSlope_sound {N : ℕ} {F : Type*} [Field F] (f : ZMod N →+* F)
    {x y u numer denom : ZMod N} {r : AP (ZMod N)}
    (h : endSlope x y u numer denom = some r) :
    f denom ≠ 0 ∧
    let l := f numer / f denom
    let x3 := l ^ 2 - f x - f u
    transport f r = some (x3, l * (f x - x3) - f y) := by
  dsimp [endSlope] at h
  split at h
  · rename_i hi
    obtain ⟨hn, he⟩ := mul_inv_transport f hi
    cases h
    refine ⟨hn, ?_⟩
    simp [transport, map_pow, map_sub, map_mul, he, div_eq_mul_inv]
  · contradiction

private lemma coords_add_result {F : Type*} [Field F] [DecidableEq F]
    {a b x y u v l : F}
    {hP : (curve a b).Nonsingular x y} {hQ : (curve a b).Nonsingular u v}
    (hg : ¬ (x = u ∧ y = (curve a b).negY u v))
    (hs : (curve a b).slope x u y v = l) :
    coords (Affine.Point.some x y hP + Affine.Point.some u v hQ) =
      some (l ^ 2 - x - u, l * (x - (l ^ 2 - x - u)) - y) := by
  rw [Affine.Point.add_some hg]
  change some ((curve a b).addX x u ((curve a b).slope x u y v),
    (curve a b).addY x u y ((curve a b).slope x u y v)) = _
  rw [hs]
  simp only [Affine.addY, Affine.negAddY, Affine.addX, curve, zero_mul,
    sub_zero, add_zero]
  congr 1
  ext <;> simp <;> ring

private lemma ecAdd_sound {N : ℕ} {F : Type*} [Field F] [DecidableEq F] (f : ZMod N →+* F)
    {a b : ZMod N} {P Q : (curve (f a) (f b)).Point}
    {U V R : AP (ZMod N)} (hU : transport f U = coords P) (hV : transport f V = coords Q)
    (h : ecAdd a U V = some R) : transport f R = coords (P + Q) := by
  cases U with
  | none =>
    have hP : P = 0 := by cases P <;> simp_all [transport, coords, Affine.Point.zero_def]
    cases h
    simpa only [hP, zero_add] using hV
  | some U =>
    cases V with
    | none =>
      have hQ : Q = 0 := by cases Q <;> simp_all [transport, coords, Affine.Point.zero_def]
      cases h
      simpa only [hQ, add_zero] using hU
    | some V =>
      obtain ⟨x,y⟩ := U
      obtain ⟨u,v⟩ := V
      cases P with
      | zero => simp [transport, coords] at hU
      | some px py hp =>
        have ⟨hx,hy⟩ : f x = px ∧ f y = py := by simpa [transport, coords] using hU
        subst px; subst py
        cases Q with
        | zero => simp [transport, coords] at hV
        | some qx qy hq =>
          have ⟨hu,hv⟩ : f u = qx ∧ f v = qy := by simpa [transport, coords] using hV
          subst qx; subst qy
          by_cases he : x = u
          · subst u
            by_cases hn : y = -v
            · simp only [ecAdd, if_pos hn] at h
              have hneg : f y = (curve (f a) (f b)).negY (f x) (f v) := by
                simpa only [map_neg, negY_curve] using congrArg f hn
              rw [Affine.Point.add_of_Y_eq rfl hneg]
              cases h
              rfl
            · by_cases hy : y = v
              · subst v
                simp only [ecAdd, if_neg hn] at h
                obtain ⟨hd, hr⟩ := endSlope_sound f h
                have hnf : f y ≠ (curve (f a) (f b)).negY (f x) (f y) := by
                  rw [negY_curve]
                  intro hbad
                  apply hd
                  simp only [map_mul, map_ofNat]
                  linear_combination hbad
                have ht : (curve (f a) (f b)).slope (f x) (f x) (f y) (f y) =
                    f (3 * x ^ 2 + a) / f (2 * y) := by
                  rw [Affine.slope_of_Y_ne rfl hnf, negY_curve]
                  simp [curve, map_mul, map_pow, map_add, map_ofNat, sub_neg_eq_add,
                    ← two_mul]
                rw [coords_add_result (fun hz => hnf hz.2) ht]
                exact hr
              · simp [ecAdd, hn, hy] at h
          · simp only [ecAdd, if_neg he] at h
            obtain ⟨hd, hr⟩ := endSlope_sound f h
            have hef : f x ≠ f u := by intro eq; exact hd (by simp [map_sub, eq])
            have ht : (curve (f a) (f b)).slope (f x) (f u) (f y) (f v) =
                  f (y-v) / f (x-u) := by rw [Affine.slope_of_X_ne hef, map_sub, map_sub]
            rw [coords_add_result (fun hz => hef hz.1) ht]
            exact hr

#print axioms ecAdd_sound


private def appendBit {N : ℕ} (a : ZMod N) (U : AP (ZMod N))
    (bit : Bool) (acc : Option (AP (ZMod N))) : Option (AP (ZMod N)) :=
  match acc with
  | none => none
  | some A =>
    match ecAdd a A A with
    | none => none
    | some D => if bit then ecAdd a D U else some D

private def ecMul {N : ℕ} (a : ZMod N) (U : AP (ZMod N))
    (k : ℕ) : Option (AP (ZMod N)) :=
  Nat.binaryRec (motive := fun _ => Option (AP (ZMod N))) (some none)
    (fun bit _ acc => appendBit a U bit acc) k

private lemma ecMul_bit {N : ℕ} (a : ZMod N) (U : AP (ZMod N)) (bit : Bool) (k : ℕ) :
    ecMul a U (k.bit bit) = appendBit a U bit (ecMul a U k) := by
  exact Nat.binaryRec_eq bit k (Or.inl rfl)

private lemma ecMul_sound {N : ℕ} {F : Type*} [Field F] [DecidableEq F] (f : ZMod N →+* F)
    {a b : ZMod N} {P : (curve (f a) (f b)).Point} {U : AP (ZMod N)}
    (hU : transport f U = coords P) (k : ℕ) :
    ∀ {R : AP (ZMod N)}, ecMul a U k = some R → transport f R = coords (k • P) := by
  induction k using Nat.binaryRec with
  | zero =>
    intro R h
    change some none = some R at h
    cases h
    simp [transport, coords, Affine.Point.zero_def]
  | bit bit k ih =>
    intro R h
    rw [ecMul_bit] at h
    cases ha : ecMul a U k with
    | none => simp [appendBit, ha] at h
    | some A =>
      have hA := ih ha
      cases hd : ecAdd a A A with
      | none => simp [appendBit, ha, hd] at h
      | some D =>
        have hD := ecAdd_sound f hA hA hd
        cases bit with
        | false =>
          have he : D = R := by simpa [appendBit, ha, hd] using h
          subst R
          simpa [Nat.bit_val, two_mul, add_nsmul] using hD
        | true =>
          have he : ecAdd a D U = some R := by simpa [appendBit, ha, hd] using h
          have hx := ecAdd_sound f hD hU he
          simpa [Nat.bit_val, two_mul, add_nsmul, add_assoc] using hx

private def tag {p : ℕ} [Fact p.Prime] {a b : ZMod p} :
    (curve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private lemma tag_inj {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (tag (a := a) (b := b)) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some u v hq => simp [tag] at h
  | some x y hp =>
    cases Q with
    | zero => simp [tag] at h
    | some u v hq =>
      change some (x, decide (y.val ≤ (-y).val)) =
        some (u, decide (v.val ≤ (-v).val)) at h
      have ⟨hx,hb⟩ := Prod.mk.inj (Option.some.inj h)
      subst u
      rcases Affine.Y_eq_of_X_eq hp.1 hq.1 rfl with hy | hy
      · cases hy; rfl
      · rw [negY_curve] at hy
        have hn : -y = v := by rw [hy, neg_neg]
        have hv : y.val = v.val := by
          simp only [hn, ← hy] at hb
          by_cases hv : y.val ≤ v.val
          · have ht : v.val ≤ y.val := of_decide_eq_true (hb.symm.trans (decide_eq_true hv))
            exact Nat.le_antisymm hv ht
          · have ht : v.val ≤ y.val := by omega
            exact False.elim (hv (of_decide_eq_true (hb.trans (decide_eq_true ht))))
        cases ZMod.val_injective p hv
        rfl

private lemma point_bound {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Nat.card (curve a b).Point ≤ 2*p+1 := by
  classical
  have h := Nat.card_le_card_of_injective _ (tag_inj a b)
  rw [Nat.card_eq_fintype_card (α := Option (ZMod p × Bool))] at h
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm] using h

private lemma checkPrime {N q s : ℕ} (hN : 1 < N) (hq : q.Prime)
    (hsz : 4*N < (q-1)^2) {a x y : ZMod N}
    (hy : (2*y) * (2*y)⁻¹ = 1) {Q : ZMod N × ZMod N}
    (hs : ecMul a (some (x,y)) s = some (some Q))
    (hm : ecMul a (some Q) q = some none) : N.Prime := by
  classical
  by_contra hn
  have hNp : 0 < N := by omega
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : p ∣ N := Nat.minFac_dvd N
  have hsm : p^2 ≤ N := Nat.minFac_sq_le_self hNp hn
  let _ : Fact p.Prime := ⟨hp⟩
  let f : ZMod N →+* ZMod p := ZMod.castHom hdiv (ZMod p)
  let b := y^2-x^3-a*x
  let W := curve (f a) (f b)
  have heq : W.Equation (f x) (f y) := by
    rw [Affine.equation_iff]
    simp [W, curve, b, map_sub, map_pow, map_mul]
  have hNS : W.Nonsingular (f x) (f y) := by
    refine (Affine.nonsingular_iff' _ _).2 ⟨heq, Or.inr ?_⟩
    have h := (mul_inv_transport f hy).1
    simpa [W, curve, map_mul, map_ofNat] using h
  let P : W.Point := Affine.Point.some (f x) (f y) hNS
  have hP : transport f (some (x,y)) = coords P := rfl
  have hS : transport f (some Q) = coords (s • P) := ecMul_sound f hP s hs
  have hNZ : s • P ≠ 0 := by
    intro hh
    rw [hh] at hS
    cases Q
    simp [transport, coords] at hS
  have hqP : q • (s • P) = 0 := by
    have hM := ecMul_sound f hS q hm
    cases h : q • (s • P) with
    | zero => rfl
    | some u v hv => rw [h] at hM; simp [transport, coords] at hM
  have ho : addOrderOf (s • P) = q := by
    have hd : addOrderOf (s • P) ∣ q := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqP
    exact ((Nat.dvd_prime hq).mp hd).resolve_left (by simpa using hNZ)
  have hd := addOrderOf_dvd_natCard (s • P)
  rw [ho] at hd
  have _ : Finite W.Point := Finite.of_injective _ (tag_inj (f a) (f b))
  have hle := (Nat.le_of_dvd Nat.card_pos hd).trans (point_bound (f a) (f b))
  have hlt : (2*p)^2 < (q-1)^2 := calc
    (2*p)^2 = 4 * p^2 := by ring
    _ ≤ 4*N := Nat.mul_le_mul_left 4 hsm
    _ < (q-1)^2 := hsz
  have hg : q-1 ≤ 2*p := by omega
  exact (not_lt_of_ge (Nat.pow_le_pow_left hg 2)) hlt

#print axioms ecMul_sound
#print axioms point_bound
#print axioms checkPrime


private def powFast {n : ℕ} (a : ZMod n) (k : ℕ) : ZMod n :=
  Nat.binaryRec (motive := fun _ => ZMod n) 1
    (fun bit _ v => if bit then v*v*a else v*v) k

private lemma powFast_eq {n : ℕ} (a : ZMod n) (k : ℕ) : powFast a k = a ^ k := by
  induction k using Nat.binaryRec with
  | zero => exact (pow_zero a).symm
  | bit b k ih =>
    unfold powFast at *
    rw [Nat.binaryRec_eq _ _ (Or.inl (by simp)), ih]
    cases b <;> simp [Nat.bit_val, pow_add, two_mul]

private lemma div_mem_prime_factors (qs : List (ℕ × ℕ)) {p : ℕ} (hp : p.Prime)
    (hS : ∀ x ∈ qs, (x : ℕ × ℕ).1.Prime)
    (hd : p ∣ (qs.map (fun x => x.1 ^ x.2)).prod) :
    ∃ x ∈ qs, p = (x : ℕ × ℕ).1 := by
  induction qs with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hd
    exact (hp.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hv | hv
    · have hh := hp.dvd_of_dvd_pow hv
      exact ⟨x, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hp (hS x List.mem_cons_self)).mp hh⟩
    · exact (ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hv).imp
        (fun z hz => ⟨List.mem_cons_of_mem _ hz.1, hz.2⟩)

private lemma checkedLucas (n : ℕ) (a : ZMod n) (qs : List (ℕ × ℕ))
    (hf : n - 1 = (qs.map (fun x => x.1 ^ x.2)).prod)
    (hp : ∀ x ∈ qs, (x : ℕ × ℕ).1.Prime)
    (ha : powFast a (n-1) = 1)
    (hd : ∀ x ∈ qs, powFast a ((n-1) / (x : ℕ × ℕ).1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n a (powFast_eq a (n-1) ▸ ha) fun p hp' hdiv => ?_
  rw [hf] at hdiv
  obtain ⟨x,hx,rfl⟩ := div_mem_prime_factors qs hp' hp hdiv
  simpa only [powFast_eq] using hd x hx

#print axioms checkedLucas



set_option maxRecDepth 300000
set_option maxHeartbeats 4000000


private theorem small_3 : Nat.Prime 3 := by
  apply checkedLucas 3 2 [(2, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact Nat.prime_two
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide +kernel

private theorem small_5 : Nat.Prime 5 := by
  apply checkedLucas 5 2 [(2, 2)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact Nat.prime_two
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide +kernel

private theorem small_7 : Nat.Prime 7 := by
  apply checkedLucas 7 3 [(2, 1), (3, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_11 : Nat.Prime 11 := by
  apply checkedLucas 11 2 [(2, 1), (5, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_5
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_13 : Nat.Prime 13 := by
  apply checkedLucas 13 2 [(2, 2), (3, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_29 : Nat.Prime 29 := by
  apply checkedLucas 29 2 [(2, 2), (7, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_7
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_53 : Nat.Prime 53 := by
  apply checkedLucas 53 2 [(2, 2), (13, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_13
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_59 : Nat.Prime 59 := by
  apply checkedLucas 59 2 [(2, 1), (29, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_29
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_181 : Nat.Prime 181 := by
  apply checkedLucas 181 2 [(2, 2), (3, 2), (5, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
    · rw [h]; exact small_5
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_2003 : Nat.Prime 2003 := by
  apply checkedLucas 2003 5 [(2, 1), (7, 1), (11, 1), (13, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_7
    · rw [h]; exact small_11
    · rw [h]; exact small_13
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_4007 : Nat.Prime 4007 := by
  apply checkedLucas 4007 5 [(2, 1), (2003, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_2003
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_10177 : Nat.Prime 10177 := by
  apply checkedLucas 10177 7 [(2, 6), (3, 1), (53, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
    · rw [h]; exact small_53
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_320561 : Nat.Prime 320561 := by
  apply checkedLucas 320561 3 [(2, 4), (5, 1), (4007, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_5
    · rw [h]; exact small_4007
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_6594697 : Nat.Prime 6594697 := by
  apply checkedLucas 6594697 10 [(2, 3), (3, 4), (10177, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
    · rw [h]; exact small_10177
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_361206951355464689 : Nat.Prime 361206951355464689 := by
  apply checkedLucas 361206951355464689 3 [(2, 4), (59, 1), (181, 1), (320561, 1), (6594697, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_59
    · rw [h]; exact small_181
    · rw [h]; exact small_320561
    · rw [h]; exact small_6594697
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem small_4334483416265576269 : Nat.Prime 4334483416265576269 := by
  apply checkedLucas 4334483416265576269 2 [(2, 2), (3, 1), (361206951355464689, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact small_3
    · rw [h]; exact small_361206951355464689
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel

private theorem row_0 : Nat.Prime 10000000000000000000000013 := by
  refine checkPrime (N := 10000000000000000000000013) (q := 4334483416265576269) (s := 2307080)
    (a := 4) (x := 196658997260393379525864) (y := 6336181947046192437088416) (Q := (7579233350437436341055628, 7140049429139178141642893))
    (by decide) small_4334483416265576269 (by decide +kernel) ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms row_0

end Fib67Check
