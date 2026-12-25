import WiderH2AdaptiveDevCore

namespace WiderModularStrip29204V3
open WiderResidualData

abbrev Exponents := List (Nat × Nat)
def keys (es : Exponents) : List Nat := es.map Prod.fst
def powers : Exponents → Nat
  | [] => 1
  | (p,e)::es => p^e * powers es

private theorem positivePowers (es : Exponents)
    (hp : ∀ p ∈ keys es, p.Prime) : 0 < powers es := by
  induction es with
  | nil => decide
  | cons z es ih =>
    obtain ⟨p,e⟩ := z
    have P := hp p (by simp [keys])
    have H : ∀ q ∈ keys es, q.Prime := fun q h => hp q (List.mem_cons_of_mem p h)
    exact Nat.mul_pos (Nat.pow_pos P.pos) (ih H)

private theorem exactStripPow (p : Nat) {c e fuel : Nat}
    (hp : 0 < p) (hc : 0 < c) (hnot : ¬ p ∣ c) (he : e ≤ fuel) :
    WiderRankStripped.stripOne p fuel (p^e * c) = c := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by omega
    subst e
    simp [WiderRankStripped.stripOne]
  | succ fuel ih =>
    cases e with
    | zero =>
      have hmod : c % p ≠ 0 := fun h => hnot (Nat.dvd_of_mod_eq_zero h)
      simp [WiderRankStripped.stripOne, hmod]
    | succ e =>
      have hmul : p^(e+1) * c = (p^e * c) * p := by
        rw [Nat.pow_succ]
        ac_rfl
      have hpos : 0 < (p^e * c) * p := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp) hc) hp
      rw [hmul, WiderRankStripped.stripOne, if_pos ⟨hpos,Nat.mul_mod_left _ _⟩,
        Nat.mul_div_cancel _ hp]
      exact ih (by omega)

private theorem coprimePowers (p : Nat) (pp : p.Prime) (es : Exponents)
    (hp : ∀ q ∈ keys es, q.Prime) (hn : p ∉ keys es) : p.Coprime (powers es) := by
  induction es with
  | nil => simp [powers]
  | cons z es ih =>
    obtain ⟨q,e⟩ := z
    have Q := hp q (by simp [keys])
    have close : ∀ x ∈ keys es, x ∈ keys ((q,e)::es) :=
      fun x h => List.mem_cons_of_mem q h
    have neq : p ≠ q := fun he => hn (List.mem_cons.mpr (Or.inl he))
    have left : p.Coprime q :=
      pp.coprime_iff_not_dvd.mpr (fun h => neq ((Nat.prime_dvd_prime_iff_eq pp Q).mp h))
    exact Nat.coprime_mul_iff_right.mpr
      ⟨Nat.Coprime.pow_right e left, ih (fun x h => hp x (close x h)) (fun h => hn (close p h))⟩

theorem stripManyExact (es : Exponents) (fuel c : Nat)
    (hc : 0 < c) (hn : (keys es).Nodup) (hp : ∀ p ∈ keys es, p.Prime)
    (hf : ∀ z ∈ es, z.2 ≤ fuel) (hcop : c.Coprime (keys es).prod) :
    WiderRankStripped.stripMany fuel (keys es) (powers es * c) = c := by
  induction es with
  | nil => simp [keys,powers,WiderRankStripped.stripMany]
  | cons z es ih =>
    obtain ⟨p,e⟩ := z
    have P := hp p (by simp [keys])
    have hN : ¬ p ∈ keys es ∧ (keys es).Nodup := List.nodup_cons.mp hn
    have hPr : ∀ q ∈ keys es, q.Prime := fun q h => hp q (List.mem_cons_of_mem p h)
    have hCo : c.Coprime p ∧ c.Coprime (keys es).prod := Nat.coprime_mul_iff_right.mp hcop
    have hNot : ¬ p ∣ powers es * c :=
      P.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mpr ⟨coprimePowers p P es hPr hN.1,Nat.Coprime.symm hCo.1⟩)
    have hExp : e ≤ fuel := hf (p,e) List.mem_cons_self
    change WiderRankStripped.stripMany fuel (p::keys es) ((p^e * powers es)*c) = c
    calc
      _ = WiderRankStripped.stripMany fuel (keys es)
          (WiderRankStripped.stripOne p fuel (p^e*(powers es*c))) := by
        simp only [WiderRankStripped.stripMany,Nat.mul_assoc]
      _ = WiderRankStripped.stripMany fuel (keys es) (powers es*c) :=
        congrArg (WiderRankStripped.stripMany fuel (keys es))
          (exactStripPow p P.pos (Nat.mul_pos (positivePowers es hPr) hc) hNot hExp)
      _ = c := ih hN.2 hPr (fun z hz => hf z (List.mem_cons_of_mem _ hz)) hCo.2

private theorem seqEq : ∀ n, WiderFrontRankCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFrontRankCore.fib_add_two,Nat.fib_add_two,seqEq n,seqEq (n+1)]

def residue (m : Nat) (es : Exponents) (Q : Nat) : Nat :=
  WiderFrontRankCore.resIter (powers es * (Q * (keys es).prod)) 15 m

def certificate (m : Nat) (es : Exponents) (Q : Nat) : Prop :=
  residue m es Q % powers es = 0 ∧
  (residue m es Q / powers es).Coprime (Q * (keys es).prod)

instance (m : Nat) (es : Exponents) (Q : Nat) : Decidable (certificate m es Q) := by
  unfold certificate
  infer_instance

theorem certificateSound {m fuel Q : Nat} {es : Exponents}
    (hm : 0 < m) (hmmax : m < 2^15) (hn : (keys es).Nodup)
    (hp : ∀ p ∈ keys es, p.Prime) (hf : ∀ z ∈ es, z.2 ≤ fuel)
    (h : certificate m es Q) :
    WiderRankStripped.stripMany fuel (keys es) (WiderRankFastCutoff.fastFib m) =
      (WiderRankFastCutoff.fastFib m) / powers es ∧
      ((WiderRankFastCutoff.fastFib m) / powers es).Coprime Q := by
  let F := WiderRankFastCutoff.fastFib m
  let D := powers es
  let J := Q * (keys es).prod
  let R := residue m es Q
  let C := F/D
  have fr : R = F % (D * J) := by
    change WiderFrontRankCore.resIter (D*J) 15 m = WiderRankFastCutoff.fastFib m % (D*J)
    rw [WiderFrontRankCore.resIter_eq _ _ _ hmmax,seqEq,WiderRankFastCutoff.fastFib_eq hmmax]
  obtain ⟨hd,hg⟩ := h
  have hdv : D ∣ F := by
    apply (Nat.dvd_mod_iff (m:=F) (Nat.dvd_mul_right D J)).mp
    rw [←fr]
    exact Nat.dvd_of_mod_eq_zero hd
  have e : D * C = F := Nat.mul_div_cancel' hdv
  have fp : 0 < F := by
    change 0 < WiderRankFastCutoff.fastFib m
    rw [WiderRankFastCutoff.fastFib_eq hmmax]
    exact Nat.fib_pos.mpr hm
  have cp : 0 < C := by
    by_contra h0
    have cz : C = 0 := by omega
    have fz : F = 0 := by rw [←e,cz,Nat.mul_zero]
    exact (Nat.ne_of_gt fp) fz
  have eqMod : R/D = C % J := by
    rw [fr]
    exact Nat.mod_mul_right_div_self F D J
  have gJ : Nat.Coprime C J := by
    change C.gcd J = 1
    calc
      _ = J.gcd C := Nat.gcd_comm _ _
      _ = (C % J).gcd J := Nat.gcd_rec J C
      _ = 1 := by rw [←eqMod]; exact hg
  have gPairs : C.Coprime Q ∧ C.Coprime (keys es).prod := Nat.coprime_mul_iff_right.mp gJ
  refine ⟨?_,gPairs.1⟩
  change WiderRankStripped.stripMany fuel (keys es) F = C
  calc
    _ = WiderRankStripped.stripMany fuel (keys es) (D*C) :=
      congrArg (WiderRankStripped.stripMany fuel (keys es)) e.symm
    _ = C := stripManyExact es fuel C cp hn hp hf gPairs.2

#print axioms stripManyExact
#print axioms certificateSound

def ex : Exponents := [(3,1),(13,1),(29,1),(97,1),(281,1),(5881,1),(110557,1),
  (162709,1),(183569,1),(952111,1),(1280803,1)]
def r : Row := ⟨29204,1793133,false,
  [3,13,29,97,281,5881,110557,162709,183569,952111,1280803],
  [2,5,17,61,89,197,353,661,1181,1297,3541,7433,7789,19801,35401,75521,86461,
   109441,160481,233641,468577,474541,518101,737501,900241]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem exactModularData : certificate 29204 ex WiderRankFastCutoff.q1001 := by
  decide +kernel

#print axioms exactModularData

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primeKeys : (keys ex).all (fun p => decide p.Prime) = true := by
  decide +kernel

private theorem actualCore :
    WiderRankStripped.stripMany 64 (keys ex) (WiderRankFastCutoff.fastFib 29204) =
      (WiderRankFastCutoff.fastFib 29204) / powers ex ∧
      ((WiderRankFastCutoff.fastFib 29204) / powers ex).Coprime WiderRankFastCutoff.q1001 := by
  apply certificateSound (m:=29204) (fuel:=64) (Q:=WiderRankFastCutoff.q1001) (es:=ex) (by decide) (by decide) (by decide)
  · intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp primeKeys) p hp)
  · intro z hz
    exact of_decide_eq_true ((List.all_eq_true.mp
      (show ex.all (fun p => decide (p.2 ≤ (64:Nat))) = true by decide)) z hz)
  · exact exactModularData

theorem exactCofactor :
    WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower) =
      (WiderRankFastCutoff.fastFib r.lower) / powers ex :=
  actualCore.1

theorem exactOldSmallGate : WiderResidualBatch.smallCoprime r := by
  change Nat.Coprime (WiderRankStripped.stripMany 64 (keys ex) (WiderRankFastCutoff.fastFib 29204)) WiderRankFastCutoff.q1001
  rw [actualCore.1]
  exact actualCore.2

#print axioms exactCofactor
#print axioms exactOldSmallGate
end WiderModularStrip29204V3
