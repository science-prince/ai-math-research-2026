import Mathlib.Tactic.FieldSimp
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


private structure JT (R : Type*) where
  X : R
  Y : R
  Z : R
deriving DecidableEq

private def jDouble {R : Type*} [CommRing R] (a : R) (P : JT R) : JT R :=
  let d := 2*P.Y
  let n := 3*P.X^2+a*P.Z^4
  let X := n^2-2*P.X*d^2
  ⟨X, n*(P.X*d^2-X)-P.Y*d^3, P.Z*d⟩

private def jPair {R : Type*} [CommRing R] (P Q : JT R) : JT R :=
  let U₁ := P.X*Q.Z^2
  let U₂ := Q.X*P.Z^2
  let S₁ := P.Y*Q.Z^3
  let S₂ := Q.Y*P.Z^3
  let d := U₁-U₂
  let n := S₁-S₂
  let X := n^2-(U₁+U₂)*d^2
  ⟨X,n*(U₁*d^2-X)-S₁*d^3,P.Z*Q.Z*d⟩

private abbrev JF (R : Type*) := Option (JT R)

private def jGuard {N : ℕ} (P : JT (ZMod N)) : Option (JF (ZMod N)) :=
  if Nat.Coprime P.Z.val N then some (some P) else none

private def jAdd {N : ℕ} (a : ZMod N) : JF (ZMod N) → JF (ZMod N) → Option (JF (ZMod N))
  | none, p => some p
  | p, none => some p
  | some P, some Q =>
    let U₁ := P.X*Q.Z^2
    let U₂ := Q.X*P.Z^2
    let S₁ := P.Y*Q.Z^3
    let S₂ := Q.Y*P.Z^3
    if U₁ = U₂ then
      if S₁ = -S₂ then some none
      else if S₁ = S₂ then jGuard (jDouble a P)
      else none
    else jGuard (jPair P Q)

private def jAppendBit {N : ℕ} (a : ZMod N) (P : JF (ZMod N))
    (b : Bool) (T : Option (JF (ZMod N))) : Option (JF (ZMod N)) :=
  match T with
  | none => none
  | some Q =>
    match jAdd a Q Q with
    | none => none
    | some D => if b then jAdd a D P else some D

private def jMul {N : ℕ} (a : ZMod N) (P : JF (ZMod N)) (k : ℕ) : Option (JF (ZMod N)) :=
  Nat.binaryRec (motive := fun _ => Option (JF (ZMod N))) (some none)
    (fun b _ T => jAppendBit a P b T) k

private def jMap {R F} (f : R → F) (P : JT R) : JT F :=
  ⟨f P.X, f P.Y, f P.Z⟩

private def jAff {F} [Field F] (P : JT F) : F × F :=
  (P.X/P.Z^2, P.Y/P.Z^3)

private def jTransport {R F} [Field F] (f : R → F) (P : JF R) : AP F :=
  P.map (jAff ∘ jMap f)

private def jGood {N : ℕ} (P : JF (ZMod N)) : Prop :=
  match P with
  | none => True
  | some P => Nat.Coprime P.Z.val N

private lemma jGuard_some {N : ℕ} {P : JT (ZMod N)} {Q : JF (ZMod N)}
    (h : jGuard P = some Q) : Nat.Coprime P.Z.val N ∧ some P = Q := by
  unfold jGuard at h
  split at h
  · exact ⟨by assumption, Option.some.inj h⟩
  · contradiction

private lemma jUnit {N : ℕ} {F} [Field F] (f : ZMod N →+* F) {x : ZMod N}
    (h : Nat.Coprime x.val N) : f x ≠ 0 := by
  apply (mul_inv_transport f ?_).1
  rw [ZMod.mul_inv_eq_gcd, h, Nat.cast_one]

private lemma jMap_double {R F} [CommRing R] [CommRing F] (f : R →+* F) (a : R) (P : JT R) :
    jMap f (jDouble a P) = jDouble (f a) (jMap f P) := by
  simp [jMap, jDouble, map_pow, map_add, map_mul, map_sub, map_ofNat]

private lemma jMap_pair {R F} [CommRing R] [CommRing F] (f : R →+* F) (P Q : JT R) :
    jMap f (jPair P Q) = jPair (jMap f P) (jMap f Q) := by
  simp [jMap, jPair, map_pow, map_add, map_mul, map_sub]

private lemma jDouble_coords {F} [Field F] (a : F) (P : JT F)
    (hz : P.Z ≠ 0) (hy : 2*P.Y ≠ 0) :
    let x := (jAff P).1
    let y := (jAff P).2
    let l := (3*x^2+a)/(2*y)
    let X := l^2-x-x
    jAff (jDouble a P) = (X, l*(x-X)-y) := by
  have hs : (3 * (P.X/P.Z^2)^2+a)/(2*(P.Y/P.Z^3)) =
      (3*P.X^2+a*P.Z^4)/(P.Z*(2*P.Y)) := by
    field_simp [hz, hy] <;> ring
  change jAff (jDouble a P) = _
  dsimp only [jAff]
  rw [hs]
  apply Prod.ext
  · simp only [jDouble]
    generalize 2 * P.Y = d at *
    field_simp [hz, hy] <;> ring
  · simp only [jDouble]
    generalize 2 * P.Y = d at *
    field_simp [hz, hy] <;> ring

private lemma jPair_coords {F} [Field F] (P Q : JT F)
    (hz : P.Z ≠ 0) (hw : Q.Z ≠ 0)
    (hd : P.X*Q.Z^2-Q.X*P.Z^2 ≠ 0) :
    let x := (jAff P).1
    let y := (jAff P).2
    let u := (jAff Q).1
    let v := (jAff Q).2
    let l := (y-v)/(x-u)
    let X := l^2-x-u
    jAff (jPair P Q) = (X, l*(x-X)-y) := by
  have hx : P.X/P.Z^2 ≠ Q.X/Q.Z^2 := by
    intro hx
    exact hd (sub_eq_zero.mpr ((div_eq_div_iff (pow_ne_zero 2 hz) (pow_ne_zero 2 hw)).mp hx))
  have hs : (P.Y/P.Z^3-Q.Y/Q.Z^3)/(P.X/P.Z^2-Q.X/Q.Z^2) =
      (P.Y*Q.Z^3-Q.Y*P.Z^3)/(P.Z*Q.Z*(P.X*Q.Z^2-Q.X*P.Z^2)) := by
    field_simp [hz, hw, hd, sub_ne_zero.mpr hx] <;> ring
  change jAff (jPair P Q) = _
  dsimp only [jAff]
  rw [hs]
  apply Prod.ext
  · simp only [jPair]
    generalize P.X * Q.Z ^ 2 - Q.X * P.Z ^ 2 = d at *
    field_simp [hz, hw, hd] <;> ring
  · simp only [jPair]
    generalize P.X * Q.Z ^ 2 - Q.X * P.Z ^ 2 = d at *
    field_simp [hz, hw, hd] <;> ring

#print axioms jDouble_coords
#print axioms jPair_coords


private lemma jAdd_sound {N : ℕ} {F : Type*} [Field F] [DecidableEq F] (f : ZMod N →+* F)
    {a b : ZMod N} {P Q : (curve (f a) (f b)).Point} {U V R : JF (ZMod N)}
    (gU : jGood U) (gV : jGood V) (hU : jTransport f U = coords P)
    (hV : jTransport f V = coords Q) (h : jAdd a U V = some R) :
    jGood R ∧ jTransport f R = coords (P + Q) := by
  cases U with
  | none =>
    have hP : P = 0 := by cases P <;> simp_all [jTransport, coords, Affine.Point.zero_def]
    cases h
    exact ⟨gV, by simpa only [hP, zero_add] using hV⟩
  | some U =>
    cases V with
    | none =>
      have hQ : Q = 0 := by cases Q <;> simp_all [jTransport, coords, Affine.Point.zero_def]
      cases h
      exact ⟨gU, by simpa only [hQ, add_zero] using hU⟩
    | some V =>
      let A := jMap f U
      let B := jMap f V
      have hz : A.Z ≠ 0 := jUnit f gU
      have hw : B.Z ≠ 0 := jUnit f gV
      cases P with
      | zero => simp [jTransport, coords] at hU
      | some x y hp =>
        have ⟨hx,hy⟩ : A.X/A.Z^2 = x ∧ A.Y/A.Z^3 = y := by
          simpa [jTransport, coords, jAff, A] using hU
        subst x; subst y
        cases Q with
        | zero => simp [jTransport, coords] at hV
        | some u v hq =>
          have ⟨hu,hv⟩ : B.X/B.Z^2 = u ∧ B.Y/B.Z^3 = v := by
            simpa [jTransport, coords, jAff, B] using hV
          subst u; subst v
          by_cases hxy : U.X*V.Z^2 = V.X*U.Z^2
          · have hex : A.X/A.Z^2 = B.X/B.Z^2 := by
              apply (div_eq_div_iff (pow_ne_zero 2 hz) (pow_ne_zero 2 hw)).mpr
              simpa [A, B, jMap, map_mul, map_pow] using congrArg f hxy
            by_cases hneg : U.Y*V.Z^3 = -(V.Y*U.Z^3)
            · simp only [jAdd, if_pos hxy, if_pos hneg] at h
              have heyn : A.Y/A.Z^3 = (curve (f a) (f b)).negY (B.X/B.Z^2) (B.Y/B.Z^3) := by
                rw [negY_curve, ← neg_div]
                apply (div_eq_div_iff (pow_ne_zero 3 hz) (pow_ne_zero 3 hw)).mpr
                rw [neg_mul]
                simpa [A, B, jMap, map_mul, map_pow, map_neg] using congrArg f hneg
              cases h
              exact ⟨trivial, by rw [Affine.Point.add_of_Y_eq hex heyn]; rfl⟩
            · by_cases heq : U.Y*V.Z^3 = V.Y*U.Z^3
              · simp only [jAdd, if_pos hxy, if_neg hneg, if_pos heq] at h
                obtain ⟨hg,rfl⟩ := jGuard_some h
                have hey : A.Y/A.Z^3 = B.Y/B.Z^3 := by
                  apply (div_eq_div_iff (pow_ne_zero 3 hz) (pow_ne_zero 3 hw)).mpr
                  simpa [A, B, jMap, map_mul, map_pow] using congrArg f heq
                have hd : (jDouble (f a) A).Z ≠ 0 := by
                  change (jDouble (f a) (jMap f U)).Z ≠ 0
                  rw [← jMap_double f a U]
                  exact jUnit f hg
                have hy2 : 2*A.Y ≠ 0 := by
                  intro hbad
                  exact hd (by simp [jDouble, hbad])
                have hneq : A.Y/A.Z^3 ≠ (curve (f a) (f b)).negY (B.X/B.Z^2) (B.Y/B.Z^3) := by
                  rw [negY_curve, ←hey]
                  intro hh
                  have hh' : 2*(A.Y/A.Z^3) = 0 := by linear_combination hh
                  exact (div_ne_zero hy2 (pow_ne_zero 3 hz)) (by simpa [mul_div_assoc] using hh')
                have hsl : (curve (f a) (f b)).slope (A.X/A.Z^2) (B.X/B.Z^2) (A.Y/A.Z^3) (B.Y/B.Z^3) =
                    (3*(A.X/A.Z^2)^2 + f a)/(2*(A.Y/A.Z^3)) := by
                  rw [Affine.slope_of_Y_ne hex hneq, negY_curve]
                  simp [curve, ←two_mul]
                refine ⟨hg, ?_⟩
                rw [coords_add_result (fun h => hneq h.2) hsl, ←hex]
                change some (jAff (jMap f (jDouble a U))) = _
                rw [jMap_double f a U]
                exact congrArg some (jDouble_coords (f a) A hz hy2)
              · simp [jAdd, hxy, hneg, heq] at h
          · simp only [jAdd, if_neg hxy] at h
            obtain ⟨hg,rfl⟩ := jGuard_some h
            have hd : (jPair A B).Z ≠ 0 := by
              change (jPair (jMap f U) (jMap f V)).Z ≠ 0
              rw [← jMap_pair f U V]
              exact jUnit f hg
            have hdenom : A.X*B.Z^2-B.X*A.Z^2 ≠ 0 := by
              intro heq
              exact hd (by simp [jPair, heq])
            have hneq : A.X/A.Z^2 ≠ B.X/B.Z^2 := by
              intro heq
              exact hdenom (sub_eq_zero.mpr ((div_eq_div_iff (pow_ne_zero 2 hz)
                (pow_ne_zero 2 hw)).mp heq))
            refine ⟨hg, ?_⟩
            rw [coords_add_result (fun h => hneq h.1) (Affine.slope_of_X_ne hneq)]
            change some (jAff (jMap f (jPair U V))) = _
            rw [jMap_pair f U V]
            exact congrArg some (jPair_coords A B hz hw hdenom)

private lemma jMul_bit {N : ℕ} (a : ZMod N) (U : JF (ZMod N)) (b : Bool) (k : ℕ) :
    jMul a U (k.bit b) = jAppendBit a U b (jMul a U k) :=
  Nat.binaryRec_eq b k (Or.inl rfl)

private lemma jMul_sound {N : ℕ} {F : Type*} [Field F] [DecidableEq F] (f : ZMod N →+* F)
    {a b : ZMod N} {P : (curve (f a) (f b)).Point} {U : JF (ZMod N)}
    (gU : jGood U) (hU : jTransport f U = coords P) (k : ℕ) :
    ∀ {R : JF (ZMod N)}, jMul a U k = some R → jGood R ∧ jTransport f R = coords (k • P) := by
  induction k using Nat.binaryRec with
  | zero =>
    intro R h
    change some none = some R at h
    cases h
    exact ⟨trivial, by simp [jTransport, coords, Affine.Point.zero_def]⟩
  | bit bit k ih =>
    intro R h
    rw [jMul_bit] at h
    cases ha : jMul a U k with
    | none => simp [jAppendBit, ha] at h
    | some A =>
      obtain ⟨gA,hA⟩ := ih ha
      cases hd : jAdd a A A with
      | none => simp [jAppendBit, ha, hd] at h
      | some D =>
        obtain ⟨gD,hD⟩ := jAdd_sound f gA gA hA hA hd
        cases bit with
        | false =>
          have he : D = R := by simpa [jAppendBit, ha, hd] using h
          subst R
          exact ⟨gD, by simpa [Nat.bit_val, two_mul, add_nsmul] using hD⟩
        | true =>
          have he : jAdd a D U = some R := by simpa [jAppendBit, ha, hd] using h
          obtain ⟨gR,hR⟩ := jAdd_sound f gD gU hD hU he
          exact ⟨gR, by simpa [Nat.bit_val, two_mul, add_nsmul, add_assoc] using hR⟩

#print axioms jAdd_sound
#print axioms jMul_sound


private lemma checkPrimeJ {N q s : ℕ} (hN : 1 < N) (hq : q.Prime)
    (hsz : 4*N < (q-1)^2) {a x y : ZMod N}
    (hy : Nat.Coprime (2*y : ZMod N).val N) {Q : JT (ZMod N)}
    (hs : jMul a (some ⟨x,y,1⟩) s = some (some Q))
    (hm : jMul a (some Q) q = some none) : N.Prime := by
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
    have h := jUnit f hy
    simpa [W, curve, map_mul, map_ofNat] using h
  let P : W.Point := Affine.Point.some (f x) (f y) hNS
  have hP : jTransport f (some ⟨x,y,1⟩) = coords P := by
    simp [jTransport, jMap, jAff, coords, P]
  have hG : jGood (some (⟨x,y,1⟩ : JT (ZMod N))) := by
    simp [jGood, ZMod.val_one'' (by omega : N ≠ 1)]
  obtain ⟨gS,hS⟩ := jMul_sound f hG hP s hs
  have hNZ : s • P ≠ 0 := by
    intro hh
    rw [hh] at hS
    simp [jTransport, coords] at hS
  have hqP : q • (s • P) = 0 := by
    have hM := (jMul_sound f gS hS q hm).2
    cases h : q • (s • P) with
    | zero => rfl
    | some u v hv => rw [h] at hM; simp [jTransport, coords] at hM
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

#print axioms checkPrimeJ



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


private theorem checkedSmokeJ : Nat.Prime 10000000000000000000000013 := by
  refine checkPrimeJ (N := 10000000000000000000000013) (q := 4334483416265576269) (s := 2307080)
    (a := 4) (x := 196658997260393379525864) (y := 6336181947046192437088416) (Q := ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩)
    (by decide) small_4334483416265576269 (by decide +kernel) ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms checkedSmokeJ

private def bitSuffix : ℕ → List Bool → ℕ
  | n, [] => n
  | n, b :: bs => bitSuffix (n.bit b) bs

private def jBlock {N : ℕ} (a : ZMod N) (U : JF (ZMod N)) :
    JF (ZMod N) → List Bool → Option (JF (ZMod N))
  | S, [] => some S
  | S, b :: bs =>
    match jAppendBit a U b (some S) with
    | none => none
    | some D => jBlock a U D bs

private lemma jMul_of_block {N : ℕ} (a : ZMod N) (U : JF (ZMod N)) (bits : List Bool) :
    ∀ (k : ℕ) {S R : JF (ZMod N)}, jMul a U k = some S →
      jBlock a U S bits = some R → jMul a U (bitSuffix k bits) = some R := by
  induction bits with
  | nil =>
    intro k S R hk he
    change some S = some R at he
    cases he
    exact hk
  | cons b bs ih =>
    intro k S R hk he
    change (match jAppendBit a U b (some S) with
      | none => none
      | some D => jBlock a U D bs) = some R at he
    cases h : jAppendBit a U b (some S) with
    | none => rw [h] at he; contradiction
    | some D =>
      rw [h] at he
      have hnext : jMul a U (k.bit b) = some D := by rw [jMul_bit, hk, h]
      exact ih (k.bit b) hnext he

#print axioms jMul_of_block


private theorem testSC0 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) (none) [true, false, false, false, true, true, false, false, true] = some (some ⟨3829305290717577386716412, 1307426936668958729798104, 9521128078561673582465518⟩) := by
  decide +kernel

private theorem testSM0 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) 281 = some (some ⟨3829305290717577386716412, 1307426936668958729798104, 9521128078561673582465518⟩) := by
  exact jMul_of_block 4 (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) [true, false, false, false, true, true, false, false, true] 0 (by rfl) testSC0


private theorem testSC1 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) (some ⟨3829305290717577386716412, 1307426936668958729798104, 9521128078561673582465518⟩) [true, false, true, false, false, false, false, false, false] = some (some ⟨8936152178110178679759718, 7340244803309762838269750, 424261989993252076726179⟩) := by
  decide +kernel

private theorem testSM1 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) 144192 = some (some ⟨8936152178110178679759718, 7340244803309762838269750, 424261989993252076726179⟩) := by
  exact jMul_of_block 4 (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) [true, false, true, false, false, false, false, false, false] 281 testSM0 testSC1


private theorem testSC2 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) (some ⟨8936152178110178679759718, 7340244803309762838269750, 424261989993252076726179⟩) [true, false, false, false] = some (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) := by
  decide +kernel

private theorem testSM2 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) 2307080 = some (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) := by
  exact jMul_of_block 4 (some ⟨196658997260393379525864, 6336181947046192437088416, 1⟩) [true, false, false, false] 144192 testSM1 testSC2


private theorem testQC0 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) (none) [true, true, true, true, false, false, false, false, true] = some (some ⟨4418460205931052809254112, 7124357778079877390020920, 189720461077856417513319⟩) := by
  decide +kernel

private theorem testQM0 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) 481 = some (some ⟨4418460205931052809254112, 7124357778079877390020920, 189720461077856417513319⟩) := by
  exact jMul_of_block 4 (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) [true, true, true, true, false, false, false, false, true] 0 (by rfl) testQC0


private theorem testQC1 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) (some ⟨4418460205931052809254112, 7124357778079877390020920, 189720461077856417513319⟩) [false, false, true, true, true, false, false, true, false] = some (some ⟨4022291803505432862822955, 5929112122775031206195033, 3526241167226769033939777⟩) := by
  decide +kernel

private theorem testQM1 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) 246386 = some (some ⟨4022291803505432862822955, 5929112122775031206195033, 3526241167226769033939777⟩) := by
  exact jMul_of_block 4 (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) [false, false, true, true, true, false, false, true, false] 481 testQM0 testQC1


private theorem testQC2 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) (some ⟨4022291803505432862822955, 5929112122775031206195033, 3526241167226769033939777⟩) [true, true, false, true, true, false, true, true, false] = some (some ⟨4789282818051223070931100, 9385880410023783299863447, 3687623479212164551842163⟩) := by
  decide +kernel

private theorem testQM2 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) 126150070 = some (some ⟨4789282818051223070931100, 9385880410023783299863447, 3687623479212164551842163⟩) := by
  exact jMul_of_block 4 (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) [true, true, false, true, true, false, true, true, false] 246386 testQM1 testQC2


private theorem testQC3 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) (some ⟨4789282818051223070931100, 9385880410023783299863447, 3687623479212164551842163⟩) [false, true, true, true, false, true, true, false, true] = some (some ⟨5013109170625637051078932, 395794182293096831133545, 8422022401712284564041740⟩) := by
  decide +kernel

private theorem testQM3 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) 64588836077 = some (some ⟨5013109170625637051078932, 395794182293096831133545, 8422022401712284564041740⟩) := by
  exact jMul_of_block 4 (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) [false, true, true, true, false, true, true, false, true] 126150070 testQM2 testQC3


private theorem testQC4 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) (some ⟨5013109170625637051078932, 395794182293096831133545, 8422022401712284564041740⟩) [true, true, false, true, false, true, false, true, false] = some (some ⟨129997126879300285706631, 1039073520993565892759900, 7671475097677106138886244⟩) := by
  decide +kernel

private theorem testQM4 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) 33069484071850 = some (some ⟨129997126879300285706631, 1039073520993565892759900, 7671475097677106138886244⟩) := by
  exact jMul_of_block 4 (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) [true, true, false, true, false, true, false, true, false] 64588836077 testQM3 testQC4


private theorem testQC5 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) (some ⟨129997126879300285706631, 1039073520993565892759900, 7671475097677106138886244⟩) [false, true, true, false, false, true, true, true, true] = some (some ⟨5698719734501223732879373, 7538173330689455914976614, 5048126471601589843478828⟩) := by
  decide +kernel

private theorem testQM5 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) 16931575844787407 = some (some ⟨5698719734501223732879373, 7538173330689455914976614, 5048126471601589843478828⟩) := by
  exact jMul_of_block 4 (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) [false, true, true, false, false, true, true, true, true] 33069484071850 testQM4 testQC5


private theorem testQC6 :
    jBlock (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) (some ⟨5698719734501223732879373, 7538173330689455914976614, 5048126471601589843478828⟩) [false, true, false, false, true, true, false, true] = some (none) := by
  decide +kernel

private theorem testQM6 :
    jMul (4 : ZMod 10000000000000000000000013) (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) 4334483416265576269 = some (none) := by
  exact jMul_of_block 4 (some ⟨5932178763229816792618562, 6120376015679798172308877, 2628961393740308997878515⟩) [false, true, false, false, true, true, false, true] 16931575844787407 testQM5 testQC6


private theorem checkedBlockSmoke : Nat.Prime 10000000000000000000000013 := by
  exact checkPrimeJ (s := 2307080) (a := 4) (x := 196658997260393379525864) (y := 6336181947046192437088416) (Q := ⟨5932178763229816792618562,6120376015679798172308877,2628961393740308997878515⟩)
    (by decide) small_4334483416265576269 (by decide +kernel) (by decide +kernel) testSM2 testQM6
#print axioms checkedBlockSmoke
end Fib67Check
