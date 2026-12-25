import WiderH2AdaptiveDevCore

namespace WiderModularStripGenericV4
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
    by_cases cz : C = 0
    · have fz : F = 0 := by rw [←e,cz,Nat.mul_zero]
      exact False.elim ((Nat.ne_of_gt fp) fz)
    · exact Nat.pos_of_ne_zero cz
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


private theorem exactMod (m N : Nat) (hm : m < 2^15) :
    WiderFrontRankCore.resIter N 15 m = WiderRankFastCutoff.fastFib m % N := by
  rw [WiderFrontRankCore.resIter_eq _ _ _ hm,seqEq,WiderRankFastCutoff.fastFib_eq hm]

def smallBlock (m D k : Nat) : Prop :=
  (WiderFrontRankCore.resIter (D*k) 15 m / D).Coprime k

instance (m D k : Nat) : Decidable (smallBlock m D k) := by
  unfold smallBlock
  infer_instance

private theorem coprimeProduct (C : Nat) (xs : List Nat) (h : ∀ k ∈ xs, C.Coprime k) :
    C.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    exact Nat.coprime_mul_iff_right.mpr
      ⟨h k List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

theorem splitCertificate {m Q : Nat} {es : Exponents} {ks : List Nat}
    (hm : m < 2^15) (eq : ks.prod = Q*(keys es).prod)
    (hd : WiderFrontRankCore.resIter (powers es) 15 m = 0)
    (hs : ∀ k ∈ ks, smallBlock m (powers es) k) : certificate m es Q := by
  let D := powers es
  let F := WiderRankFastCutoff.fastFib m
  let J := Q*(keys es).prod
  let C := F/D
  have dz : F % D = 0 := calc
    _ = WiderFrontRankCore.resIter D 15 m := (exactMod m D hm).symm
    _ = 0 := hd
  have d : D ∣ F := Nat.dvd_of_mod_eq_zero dz
  have ck : ∀ k ∈ ks, C.Coprime k := by
    intro k hk
    have h := hs k hk
    change Nat.Coprime (WiderFrontRankCore.resIter (D*k) 15 m / D) k at h
    have eqK : WiderFrontRankCore.resIter (D*k) 15 m / D = C % k := by
      rw [exactMod m (D*k) hm]
      exact Nat.mod_mul_right_div_self F D k
    rw [eqK] at h
    change C.gcd k = 1
    rw [Nat.gcd_comm C k,Nat.gcd_rec]
    exact h
  have cJ : C.Coprime J := by
    change C.Coprime (Q*(keys es).prod)
    rw [←eq]
    exact coprimeProduct C ks ck
  constructor
  · change WiderFrontRankCore.resIter (D*J) 15 m % D = 0
    rw [exactMod m (D*J) hm]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (m:=F) (Nat.dvd_mul_right D J)).mpr d)
  · change Nat.Coprime (WiderFrontRankCore.resIter (D*J) 15 m / D) J
    rw [exactMod m (D*J) hm,Nat.mod_mul_right_div_self]
    change (C % J).gcd J = 1
    rw [←Nat.gcd_rec J C,Nat.gcd_comm J C]
    exact cJ

#print axioms splitCertificate

#print axioms stripManyExact
#print axioms certificateSound

def toy : Exponents := [(2,1)]

theorem toyData : certificate 9 toy 30 := by
  apply splitCertificate (m:=9) (Q:=30) (es:=toy) (ks:=[4,3,5]) (by decide) (by decide) (by decide +kernel)
  intro k hk
  have h : ([4,3,5] : List Nat).all (fun j => decide (smallBlock 9 (powers toy) j)) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) k hk)

theorem toyUnchanged :
    WiderRankStripped.stripMany 64 [2] (WiderRankFastCutoff.fastFib 9) =
       WiderRankFastCutoff.fastFib 9 / 2 ∧
    (WiderRankStripped.stripMany 64 [2] (WiderRankFastCutoff.fastFib 9)).Coprime 30 := by
  have h : ∀ p ∈ keys toy, p.Prime := by
    intro p hp
    have e : p = 2 := by simpa [toy,keys] using hp
    subst p
    decide
  have g : ∀ z ∈ toy, z.2 ≤ (64:Nat) := by
    intro z hz
    have e : z = (2,1) := by simpa [toy] using hz
    subst z
    decide
  have H := certificateSound (m:=9) (fuel:=64) (Q:=30) (es:=toy)
    (by decide) (by decide) (by decide) h g toyData
  change WiderRankStripped.stripMany 64 (keys toy) (WiderRankFastCutoff.fastFib 9) =
      WiderRankFastCutoff.fastFib 9 / powers toy ∧
      (WiderRankStripped.stripMany 64 (keys toy) (WiderRankFastCutoff.fastFib 9)).Coprime 30
  exact ⟨H.1,H.1.symm ▸ H.2⟩
#print axioms toyData
#print axioms toyUnchanged
end WiderModularStripGenericV4
