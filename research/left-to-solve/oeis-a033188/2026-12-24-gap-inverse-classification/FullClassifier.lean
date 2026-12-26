import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Decide

import Init.Data.List.Perm
import Init.Data.List.Nat.Range

namespace PrimorialGap

theorem noWrap {D q a b : Nat} (hs : D * D < q) (ha : a ≤ D) (hb : b ≤ D) :
    (a*b) % q = a*b :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb) hs)

theorem rectangleFiber {D q B s : Nat} (hsmall : D * D < q) (hsl : 1 ≤ s) (hsu : s ≤ D) :
    (∃ t, 1 ≤ t ∧ t ≤ D ∧ (s*t) % q = B) ↔
      s ∣ B ∧ 1 ≤ B/s ∧ B/s ≤ D := by
  constructor
  · rintro ⟨t,htl,htu,ht⟩
    rw [noWrap hsmall hsu htu] at ht
    have hdiv : s ∣ B := ⟨t,ht.symm⟩
    have heq : B / s = t := by
      rw [← ht, Nat.mul_div_cancel_left _ (by omega)]
    rw [heq]
    exact ⟨hdiv, htl, htu⟩
  · rintro ⟨hd,h1,h2⟩
    refine ⟨B/s,h1,h2,?_⟩
    rw [noWrap hsmall hsu h2, Nat.mul_div_cancel' hd]

theorem rectangleFiberUnique {D q B s t u : Nat} (hsmall : D*D < q)
    (hs0 : 0 < s) (hs : s ≤ D) (ht : t ≤ D) (hu : u ≤ D)
    (ha : (s*t)%q=B) (hb : (s*u)%q=B) : t=u := by
  rw [noWrap hsmall hs ht] at ha
  rw [noWrap hsmall hs hu] at hb
  exact Nat.eq_of_mul_eq_mul_left hs0 (ha.trans hb.symm)

theorem onePrimeRigidity {D q B : Nat} (hD : 2 ≤ D) (hq : D*D < q) :
    (∀ s, 1 ≤ s → s ≤ D → ∃ t, 1 ≤ t ∧ t ≤ D ∧ (s*t)%q=B) ↔
      D = 2 ∧ B = 2 := by
  constructor
  · intro hc
    obtain ⟨t,_,ht,he⟩ := hc 1 (by omega) (by omega)
    rw [noWrap hq (by omega : 1 ≤ D) ht, Nat.one_mul] at he
    have hu : B ≤ D := by omega
    obtain ⟨u,hu1,hu2,hus⟩ := hc D (by omega) (Nat.le_refl D)
    rw [noWrap hq (Nat.le_refl D) hu2] at hus
    have heq : B = D := by
      have hle : D ≤ D*u := Nat.le_mul_of_pos_right D (by omega)
      omega
    have hD2 : D = 2 := by
      by_cases hn : D=2
      · exact hn
      · obtain ⟨v,hv,hv2,hv3⟩ := hc (D-1) (by omega) (by omega)
        rw [noWrap hq (by omega : D-1 ≤ D) hv2] at hv3
        by_cases hv1 : v=1
        · simp [hv1] at hv3
          omega
        · have hvge : 2 ≤ v := by omega
          have hge : (D-1)*2 ≤ (D-1)*v := Nat.mul_le_mul_left _ hvge
          omega
    exact ⟨hD2,by omega⟩
  · rintro ⟨rfl,rfl⟩ s h1 h2
    by_cases hs : s=1
    · subst s
      exact ⟨2,by decide,by decide,by exact Nat.mod_eq_of_lt (by omega)⟩
    · have : s=2 := by omega
      subst s
      exact ⟨1,by decide,by decide,by exact Nat.mod_eq_of_lt (by omega)⟩

theorem complementaryIndex {p q i : Nat} (hi : i < q) :
    p ≤ i ↔ 0 < q-i ∧ q-i ≤ q-p := by omega

theorem smallRowsDivide {D M q B : Nat} (hm : 1 ≤ M) (hMD : M ≤ D)
    (hsafe : M*D < q)
    (cover : ∀ s, 1 ≤ s → s ≤ D → ∃ t, 1 ≤ t ∧ t ≤ D ∧ (s*t)%q = B) :
    B ≤ D ∧ ∀ s, 1 ≤ s → s ≤ M → s ∣ B := by
  constructor
  · obtain ⟨t,_,ht,he⟩ := cover 1 (by omega) (by omega)
    have hh : 1*t < q := Nat.lt_of_le_of_lt (Nat.mul_le_mul hm ht) hsafe
    rw [Nat.mod_eq_of_lt hh, Nat.one_mul] at he
    omega
  · intro s hs hsm
    obtain ⟨t,_,ht,he⟩ := cover s hs (Nat.le_trans hsm hMD)
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul hsm ht) hsafe)] at he
    exact ⟨t,he.symm⟩

theorem wideRigidity {D M q B : Nat} (hm : 2 ≤ M) (hMD : M ≤ D) (hsafe : M*D < q)
    (cover : ∀ s, 1 ≤ s → s ≤ D → ∃ t, 1 ≤ t ∧ t ≤ D ∧ (s*t)%q = B) :
    M*(M-1) ≤ D := by
  obtain ⟨hBD,hdiv⟩ := smallRowsDivide (by omega : 1 ≤ M) hMD hsafe cover
  obtain ⟨u,hu1,hu2,hu⟩ := cover M (by omega) hMD
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_refl M) hu2) hsafe)] at hu
  have hmul : M*u = (M-1)*u+u := by
    have hh : M-1+1=M := by omega
    calc
      M*u = (M-1+1)*u := congrArg (fun a => a*u) hh.symm
      _ = (M-1)*u+u := by rw [Nat.add_mul,Nat.one_mul]
  have hdu : M-1 ∣ u := by
    have hh := hdiv (M-1) (by omega) (by omega)
    rw [← hu, hmul] at hh
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr hh
  have hle : M-1 ≤ u := Nat.le_of_dvd (by omega) hdu
  exact Nat.le_trans (Nat.mul_le_mul_left _ hle) (hu.symm ▸ hBD)

theorem splitPrefixNat (a b C : Nat) :
    (C % (a*b)) % a = C % a ∧ ((C % (a*b))*a) % b = (C*a) % b := by
  have ha : a ∣ a*b := Nat.dvd_mul_right a b
  have hb : b ∣ a*b := Nat.dvd_mul_left b a
  refine ⟨Nat.mod_mod_of_dvd _ ha,?_⟩
  calc
    ((C % (a*b))*a) % b = (C % (a*b) % b * (a%b)) % b := Nat.mul_mod ..
    _ = (C*a)%b := by rw [Nat.mod_mod_of_dvd _ hb, ← Nat.mul_mod]

theorem properDivisor {p d q i : Nat}
    (hq : 1 < q) (hi : 0 < i) (hproper : q < p+d) (hdiv : q ∣ p+i*d) :
    ∃ a, 1 < a ∧ a < p+i*d ∧ a ∣ p+i*d := by
  have hle : d ≤ i*d := Nat.le_mul_of_pos_left d hi
  exact ⟨q,hq,by omega,hdiv⟩

def prim113 : Nat := 279734996817854936178276161872067809674997230

theorem earliestTwoPrimeFailure113 :
    (∀ i : Fin 113, ¬ (127 ∣ 113+(i.val*prim113)*62 ∨ 131 ∣ 113+(i.val*prim113)*62)) ∧
    (137 ∣ 113+(16*prim113)*62) := by
  decide +kernel

theorem rigidityExamples :
    (∀ s : Fin 2, ∃ t : Fin 2, ((s.val+1)*(t.val+1))%103=2) ∧
    (¬ (∀ s : Fin 4, ∃ t : Fin 4, ((s.val+1)*(t.val+1))%107=4)) := by
  decide +kernel

#print axioms noWrap
#print axioms rectangleFiber
#print axioms rectangleFiberUnique
#print axioms onePrimeRigidity
#print axioms complementaryIndex
#print axioms splitPrefixNat
#print axioms properDivisor
#print axioms smallRowsDivide
#print axioms wideRigidity
#print axioms earliestTwoPrimeFailure113
#print axioms rigidityExamples

/-- Primality as the divisor property; equivalent to Nat.Prime for q >= 2. -/
def PrimeShape (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

def Rect (q H B : Nat) : Prop :=
  ∀ s : Nat, 1 ≤ s → s ≤ H → ∃ t : Nat, 1 ≤ t ∧ t ≤ H ∧ (s*t)%q=B

theorem gcdPrimeOne {q s : Nat} (hq : PrimeShape q) (hs0 : 0 < s) (hsq : s < q) :
    q.gcd s = 1 := by
  rcases hq.2 (q.gcd s) (Nat.gcd_dvd_left q s) with he | he
  · exact he
  · have hd := Nat.gcd_dvd_right q s
    rw [he] at hd
    exact False.elim (Nat.not_dvd_of_pos_of_lt hs0 hsq hd)

theorem cancelMod {q s t u : Nat} (hq : PrimeShape q) (hs0 : 0 < s) (hsq : s < q)
    (ht : t < q) (hu : u < q) (he : (s*t)%q=(s*u)%q) : t = u := by
  have hg := gcdPrimeOne hq hs0 hsq
  have h0 (a b : Nat) (hab : (s*a)%q=(s*b)%q) (ha : a < q) : a-b=0 := by
    have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hab)
    rw [← Nat.mul_sub_left_distrib] at hd
    have hd' := (Nat.dvd_gcd_mul_iff_dvd_mul (k := q) (n := s) (m := a-b)).2 hd
    rw [hg, Nat.one_mul] at hd'
    exact Nat.eq_zero_of_dvd_of_lt hd' (by omega)
  have htu := h0 t u he ht
  have hut := h0 u t he.symm hu
  omega

theorem positiveSolution {q s B : Nat} (hq : PrimeShape q)
    (hs0 : 0 < s) (hsq : s < q) (hB0 : 0 < B) (hBq : B < q) :
    ∃ t : Nat, 0 < t ∧ t < q ∧ (s*t)%q=B := by
  let L := (List.range q).map (fun x : Nat => (s*x)%q)
  have hL : L.Nodup := by
    change ((List.range q).map (fun x : Nat => (s*x)%q)).Pairwise (· ≠ ·)
    apply List.pairwise_map.2
    exact List.Pairwise.imp_of_mem (fun ha hb hne he =>
      hne (cancelMod hq hs0 hsq (List.mem_range.1 ha) (List.mem_range.1 hb) he))
        List.nodup_range
  have hmem : B ∈ L := by
    classical
    by_cases h : B ∈ L
    · exact h
    · have hnodup : (B::L).Nodup := List.nodup_cons.2 ⟨h,hL⟩
      have hsub : B::L ⊆ List.range q := by
        intro b hb
        rcases List.mem_cons.1 hb with he | he
        · exact List.mem_range.2 (he.symm ▸ hBq)
        · obtain ⟨a,_,ha⟩ := List.mem_map.1 he
          exact List.mem_range.2 (ha ▸ Nat.mod_lt _ (by have := hq.1; omega))
      have hh := hnodup.length_le_of_subset hsub
      simp only [L, List.length_cons, List.length_map, List.length_range] at hh
      omega
  obtain ⟨t,ht,he⟩ := List.mem_map.1 hmem
  refine ⟨t, ?_, List.mem_range.1 ht, he⟩
  by_cases ht0 : t=0
  · subst t
    simp only [Nat.mul_zero, Nat.zero_mod] at he
    omega
  · exact Nat.pos_of_ne_zero ht0

theorem rectBound {q H B : Nat} (hH : 1 ≤ H) (hHq : H < q)
    (hc : Rect q H B) : 1 ≤ B ∧ B ≤ H := by
  obtain ⟨t,ht0,ht,he⟩ := hc 1 (Nat.le_refl 1) hH
  rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ht hHq)] at he
  omega

theorem reflectedProduct {q s t : Nat} (hs : s ≤ q) (ht : t ≤ q) :
    ((q-s)*(q-t))%q = (s*t)%q := by
  have ha : (q-s)*(q-t)+s*(q-t)=q*(q-t) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hs]
  have hb : s*(q-t)+s*t=s*q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  have he : (q-s)*(q-t)+s*q=q*(q-t)+s*t := by
    rw [← hb, ← Nat.add_assoc, ha]
  have hr := congrArg (fun x : Nat => x%q) he
  rw [Nat.add_mul_mod_self_right, Nat.add_comm (q*(q-t)) (s*t),
    Nat.add_mul_mod_self_left] at hr
  exact hr

theorem rectComplement {q D B : Nat} (hq : PrimeShape q) (hDq : D < q)
    (hB0 : 0 < B) (hBq : B < q) (hc : Rect q D B) :
    Rect q (q-1-D) B := by
  intro x hx0 hx
  let s := q-x
  have hs1 : 0 < s := by dsimp only [s]; omega
  have hsq : s < q := by dsimp only [s]; omega
  have hsD : D < s := by dsimp only [s]; omega
  obtain ⟨t,ht0,htq,hst⟩ := positiveSolution hq hs1 hsq hB0 hBq
  have htD : D < t := by
    by_cases hh : D < t
    · exact hh
    · obtain ⟨u,_,hu,htu⟩ := hc t (by omega) (by omega)
      have ha : (t*s)%q=B := by rw [Nat.mul_comm t s]; exact hst
      have hb := cancelMod hq ht0 htq hsq (Nat.lt_of_le_of_lt hu hDq) (ha.trans htu.symm)
      omega
  have hxs : q-s=x := by dsimp only [s]; omega
  refine ⟨q-t, by omega, by omega, ?_⟩
  rw [← hxs, reflectedProduct (by omega : s ≤ q) (by omega : t ≤ q)]
  exact hst

theorem rectHalve {q H B : Nat} (hq : PrimeShape q) (h2 : 2 ≤ H) (hh : 2*H < q)
    (hc : Rect q H B) : B%2=0 ∧ Rect q (H/2) (B/2) := by
  obtain ⟨b,_,hb,hbe⟩ := hc 2 (by omega) h2
  rw [Nat.mod_eq_of_lt (by omega : 2*b < q)] at hbe
  refine ⟨by omega, ?_⟩
  intro x hx0 hx
  obtain ⟨v,_,hv,hve⟩ := hc x hx0 (by omega)
  obtain ⟨u,hu0,hu,hue⟩ := hc (2*x) (by omega) (by omega)
  have tall : (x*(2*u))%q=B := by
    calc
      (x*(2*u))%q = ((2*x)*u)%q := by rw [← Nat.mul_assoc, Nat.mul_comm x 2]
      _ = B := hue
  have hvu := cancelMod hq (by omega : 0 < x) (by omega : x < q)
    (by omega : v < q) (by omega : 2*u < q) (hve.trans tall.symm)
  have hmc : (2*((x*u)%q))%q=(2*b)%q := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, hue, Nat.mod_eq_of_lt (by omega : 2*b < q)]
    exact hbe.symm
  have hr := cancelMod hq (by omega : 0 < (2:Nat)) (by omega : 2 < q)
    (Nat.mod_lt _ (by omega)) (by omega : b < q) hmc
  exact ⟨u,hu0,by omega,hr.trans (by omega)⟩

theorem primeShapeOdd {q : Nat} (hq : PrimeShape q) (h2 : 2 < q) : q%2=1 := by
  by_cases h : q%2=0
  · have hdisj := hq.2 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  · omega


theorem tinyQuotient {a b q : Nat} (hq : 0 < q) (ha : a < 3*q) (he : a%q=b) :
    a=b ∨ a=b+q ∨ a=b+2*q := by
  have hd : a/q < 3 := (Nat.div_lt_iff_lt_mul hq).2 ha
  have hr := Nat.mod_add_div a q
  rw [he] at hr
  by_cases hz : a/q=0
  · rw [hz,Nat.mul_zero,Nat.add_zero] at hr
    exact Or.inl hr.symm
  by_cases h1 : a/q=1
  · rw [h1,Nat.mul_one] at hr
    exact Or.inr (Or.inl hr.symm)
  have h01 : 1 ≤ a/q := Nat.pos_of_ne_zero hz
  have h12 : 2 ≤ a/q := Nat.lt_of_le_of_ne h01 (fun h => h1 h.symm)
  have h2 : a/q=2 := Nat.le_antisymm (Nat.le_of_lt_succ hd) h12
  rw [h2,Nat.mul_comm q 2] at hr
  exact Or.inr (Or.inr hr.symm)

/-- The base cases are symbolic for unbounded q. -/
theorem rectHalfBase {q H B : Nat} (hq : PrimeShape q) (h3 : 3 ≤ H) (h5 : H ≤ 5)
    (hh : 2*H < q) (hc : Rect q H B) :
     (q=7 ∧ H=3 ∧ B=2) ∨ (q=11 ∧ H=5 ∧ B=4) := by
  obtain ⟨hB0,hBH⟩ := rectBound (by omega : 1 ≤ H) (by omega : H < q) hc
  have hBe := (rectHalve hq (by omega : 2 ≤ H) hh hc).1
  have hqo := primeShapeOdd hq (by omega : 2 < q)
  by_cases hH3 : H=3
  · have hB2 : B=2 := by omega
    obtain ⟨t,ht0,ht,he⟩ := hc 3 (by omega) h3
    rw [hB2] at he
    have hu := tinyQuotient (by omega : 0<q) (by omega : 3*t<3*q) he
    rcases hu with a | a | a <;> omega
  by_cases hH4 : H=4
  · by_cases hB2 : B=2
    · obtain ⟨t,ht0,ht,he⟩ := hc 4 (by omega) (by omega)
      rw [hB2] at he
      have hu := tinyQuotient (by omega : 0<q) (by omega : 4*t<3*q) he
      rcases hu with a | a | a <;> omega
    · have hB4 : B=4 := by omega
      obtain ⟨t,ht0,ht,he⟩ := hc 3 (by omega) h3
      rw [hB4] at he
      have hu := tinyQuotient (by omega : 0<q) (by omega : 3*t<3*q) he
      rcases hu with a | a | a <;> omega
  have hH5 : H=5 := by omega
  obtain ⟨t,ht0,ht,he⟩ := hc 5 (by omega) (by omega)
  by_cases hB2 : B=2
  · rw [hB2] at he
    have hu := tinyQuotient (by omega : 0<q) (by omega : 5*t<3*q) he
    have hcases : q=13 ∨ q=23 := by rcases hu with a | a | a <;> omega
    rcases hcases with hq13 | hq23
    · obtain ⟨u,hu0,hu2,hu3⟩ := hc 4 (by omega) (by omega)
      rw [hB2] at hu3
      have hv := tinyQuotient (by omega : 0<q) (by omega : 4*u<3*q) hu3
      rcases hv with a | a | a <;> omega
    · obtain ⟨u,hu0,hu2,hu3⟩ := hc 3 (by omega) h3
      rw [hB2, Nat.mod_eq_of_lt (by omega : 3*u<q)] at hu3
      omega
  · have hB4 : B=4 := by omega
    rw [hB4] at he
    have hu := tinyQuotient (by omega : 0<q) (by omega : 5*t<3*q) he
    have hn21 : q≠21 := by
      intro hh21
      have hd : 3 ∣ q := by rw [hh21]; decide
      have hx := hq.2 3 hd
      omega
    rcases hu with a | a | a <;> omega

theorem rectHalfNecessary {q H B : Nat} (hq : PrimeShape q) (h1 : 1 ≤ H)
    (hh : 2*H < q) (hc : Rect q H B) :
       (H=1 ∧ B=1) ∨ (H=2 ∧ B=2) ∨
       (q=7 ∧ H=3 ∧ B=2) ∨ (q=11 ∧ H=5 ∧ B=4) := by
  induction H using Nat.strongRecOn generalizing B with
  | ind H ih =>
    by_cases hH1 : H=1
    · have hB := rectBound h1 (by omega : H < q) hc
      exact Or.inl ⟨hH1,by omega⟩
    by_cases hH2 : H=2
    · have hsmall : H*H < q := by simpa [hH2] using hh
      exact Or.inr (Or.inl ((onePrimeRigidity (by omega) hsmall).1 hc))
    by_cases hH5 : H≤5
    · exact Or.inr (Or.inr (rectHalfBase hq (by omega) hH5 hh hc))
    have hhalf := (rectHalve hq (by omega : 2 ≤ H) hh hc).2
    have hu := ih (H/2) (by omega) (B := B/2) (by omega : 1 ≤ H/2) (by omega : 2*(H/2)<q) hhalf
    rcases hu with a | a | a | a <;> omega

private theorem rectFixedOfFin {q H B : Nat}
    (hf : ∀ s : Fin H, ∃ t : Fin H, ((s.val+1)*(t.val+1))%q=B) :
    Rect q H B := by
  intro s hs0 hsH
  have hlt : s-1 < H := by omega
  obtain ⟨t,ht⟩ := hf ⟨s-1,hlt⟩
  have htv := t.isLt
  have he : s-1+1=s := by omega
  refine ⟨t.val+1,by omega,by omega,?_⟩
  rw [← he]
  exact ht

theorem rectHalfClassification {q H B : Nat} (hq : PrimeShape q) (h1 : 1 ≤ H) (hh : 2*H < q) :
    Rect q H B ↔ (H=1 ∧ B=1) ∨ (H=2 ∧ B=2) ∨
        (q=7 ∧ H=3 ∧ B=2) ∨ (q=11 ∧ H=5 ∧ B=4) := by
  constructor
  · exact rectHalfNecessary hq h1 hh
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · intro s hs0 hs
      have he : s=1 := by omega
      subst s
      exact ⟨1, by decide, by decide, Nat.mod_eq_of_lt (by omega)⟩
    · exact (onePrimeRigidity (by decide) (by omega)).2 ⟨rfl,rfl⟩
    · exact rectFixedOfFin (by decide +kernel)
    · exact rectFixedOfFin (by decide +kernel)

theorem rectFullClassification {q D B : Nat} (hq : PrimeShape q) (h1 : 1 ≤ D)
    (hDq : D+1 < q) (hB0 : 0 < B) (hBq : B < q) :
    let H := min D (q-1-D)
    Rect q D B ↔ (H=1 ∧ B=1) ∨ (H=2 ∧ B=2) ∨
        (q=7 ∧ H=3 ∧ B=2) ∨ (q=11 ∧ H=5 ∧ B=4) := by
  dsimp only
  by_cases hle : D ≤ q-1-D
  · rw [Nat.min_eq_left hle]
    exact rectHalfClassification hq h1 (by omega)
  · rw [Nat.min_eq_right (by omega : q-1-D ≤ D)]
    have hrect : Rect q D B ↔ Rect q (q-1-D) B := by
      constructor
      · exact rectComplement hq (by omega) hB0 hBq
      · intro h
        have hr := rectComplement hq (by omega : q-1-D < q) hB0 hBq h
        have he : q-1-(q-1-D)=D := by omega
        rw [he] at hr
        exact hr
    exact hrect.trans (rectHalfClassification hq (by omega) (by omega))

theorem zeroSumModIff {p x q : Nat} (hp0 : 0 < p) (hpq : p < q) :
    (p+x)%q=0 ↔ x%q=q-p := by
  rw [Nat.add_mod p x q, Nat.mod_eq_of_lt hpq]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := Nat.dvd_of_mod_eq_zero h
    have hx := Nat.mod_lt x (by omega : 0 < q)
    have hd1 : 1 ≤ d := by
      by_cases hz : d=0
      · rw [hz, Nat.mul_zero] at hd
        omega
      · omega
    have hd2 : ¬ 2 ≤ d := by
      intro h2
      have hm := Nat.mul_le_mul_left q h2
      omega
    have he : d=1 := by omega
    rw [he, Nat.mul_one] at hd
    omega
  · intro h
    rw [h]
    have he : p+(q-p)=q := by omega
    rw [he, Nat.mod_self]

theorem progressionHitIff {p q P B i k : Nat} (hq : PrimeShape q)
    (hp0 : 0 < p) (hpq : p < q) (hP : 0 < P%q) (hBq : B < q)
    (hB : (P*B)%q=q-p) :
    q ∣ p+(i*P)*k ↔ (i*k)%q=B := by
  rw [Nat.dvd_iff_mod_eq_zero, zeroSumModIff hp0 hpq]
  have he : (i*P)*k=P*(i*k) := by rw [Nat.mul_comm i P, Nat.mul_assoc]
  rw [he, ← Nat.mul_mod_mod P (i*k) q, ← hB]
  rw [← Nat.mod_mul_mod P ((i*k)%q) q, ← Nat.mod_mul_mod P B q]
  constructor
  · exact cancelMod hq hP (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hBq
  · intro h
    rw [h]

theorem progressionCoverRect {p q P B : Nat} (hq : PrimeShape q) (hp0 : 0 < p) (hpq : p < q)
    (hP : 0 < P%q) (hB0 : 0 < B) (hBq : B < q) (hB : (P*B)%q=q-p) :
    (∀ k : Nat, 1 ≤ k → k < p → ∃ i : Nat, i < p ∧ q ∣ p+(i*P)*k) ↔ Rect q (p-1) B := by
  constructor
  · intro h k hk hk2
    obtain ⟨i,hi,he⟩ := h k hk (by omega)
    have hr := (progressionHitIff hq hp0 hpq hP hBq hB).1 he
    have hki : (k*i)%q=B := by rw [Nat.mul_comm k i]; exact hr
    have hi0 : 1 ≤ i := by
      by_cases hh : i=0
      · rw [hh,Nat.zero_mul,Nat.zero_mod] at hr
        omega
      · omega
    exact ⟨i,hi0,by omega,hki⟩
  · intro h k hk hk2
    obtain ⟨i,_,hi,hki⟩ := h k hk (by omega)
    have hki' : (i*k)%q=B := by rw [Nat.mul_comm i k]; exact hki
    exact ⟨i,by omega,(progressionHitIff hq hp0 hpq hP hBq hB).2 hki'⟩

theorem negProductResidue {q s k B : Nat} (hs : s ≤ q) (hB0 : 0 < B) (hBq : B < q) :
    ((q-s)*k)%q=B ↔ (s*k)%q=q-B := by
  have hsum : (q-s)*k+s*k=q*k := by rw [← Nat.add_mul,Nat.sub_add_cancel hs]
  have ha : (((q-s)*k)%q+(s*k)%q)%q=0 := by
    rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
  constructor
  · intro h
    rw [h] at ha
    have hb := (zeroSumModIff (x := (s*k)%q) hB0 hBq).1 ha
    rw [Nat.mod_mod] at hb
    exact hb
  · intro h
    rw [h, Nat.add_comm] at ha
    have hb := (zeroSumModIff (x := ((q-s)*k)%q) (by omega : 0 < q-B)
       (by omega : q-B < q)).1 ha
    rw [Nat.mod_mod] at hb
    have he : q-(q-B)=B := by omega
    rw [he] at hb
    exact hb

theorem progressionMissOffset {p q P B k : Nat} (hq : PrimeShape q)
    (hp0 : 0 < p) (hpq : p < q) (hP : 0 < P%q) (hB0 : 0 < B) (hBq : B < q)
    (hB : (P*B)%q=q-p) (hk0 : 0 < k) (hkq : k < q) :
    (¬ ∃ i : Nat, i < p ∧ q ∣ p+(i*P)*k) ↔
      ∃ s : Nat, 1 ≤ s ∧ s ≤ q-p ∧ (s*k)%q=q-B := by
  constructor
  · intro hn
    obtain ⟨i,hi0,hiq,hi⟩ := positiveSolution hq hk0 hkq hB0 hBq
    have hik : (i*k)%q=B := by rw [Nat.mul_comm i k]; exact hi
    have hip : p ≤ i := by
      by_cases h : i < p
      · exact False.elim (hn ⟨i,h,(progressionHitIff hq hp0 hpq hP hBq hB).2 hik⟩)
      · omega
    have hqi : q-(q-i)=i := by omega
    have hneg : ((q-(q-i))*k)%q=B := by rw [hqi]; exact hik
    exact ⟨q-i,by omega,by omega,(negProductResidue (by omega) hB0 hBq).1 hneg⟩
  · rintro ⟨s,hs0,hs,hsk⟩ ⟨i,hi,hd⟩
    have hneg := (negProductResidue (by omega : s ≤ q) hB0 hBq).2 hsk
    have hr := (progressionHitIff hq hp0 hpq hP hBq hB).1 hd
    have hc : (k*i)%q=(k*(q-s))%q := by
      rw [Nat.mul_comm k i,Nat.mul_comm k (q-s),hr,hneg]
    have he := cancelMod hq hk0 hkq (by omega : i < q) (by omega : q-s < q) hc
    omega

/-- For prime p >= 13 and prime q > p not dividing P, a single q covers all
multipliers k = 1,...,p-1 iff q is the twin and P = 1 mod q.
This concerns divisibility, not existence of an all-prime progression. -/
theorem progressionOnePrimeClassification {p q P : Nat}
    (hp : PrimeShape p) (hq : PrimeShape q) (h13 : 13 ≤ p) (hpq : p < q)
    (hP : 0 < P%q) :
    (∀ k : Nat, 1 ≤ k → k < p → ∃ i : Nat, i < p ∧ q ∣ p+(i*P)*k) ↔
      q=p+2 ∧ P%q=1 := by
  have hp0 : 0 < p := by omega
  have hpo := primeShapeOdd hp (by omega)
  have hqo := primeShapeOdd hq (by omega)
  have hgap2 : (q-p)%2=0 := by omega
  constructor
  · intro hc
    obtain ⟨B,hB0,hBq,hBr⟩ := positiveSolution hq hP (Nat.mod_lt _ (by omega))
      (by omega : 0 < q-p) (by omega : q-p < q)
    have hB : (P*B)%q=q-p := by rwa [Nat.mod_mul_mod] at hBr
    have hr := (progressionCoverRect hq hp0 hpq hP hB0 hBq hB).1 hc
    have hg : Rect q (q-p) B := by
      have hh := rectComplement hq (by omega : p-1<q) hB0 hBq hr
      have he : q-1-(p-1)=q-p := by omega
      rw [he] at hh
      exact hh
    have hlow : 2*(q-p)<q := by
      by_cases hwide : 2*(p-1)<q
      · have hv := rectHalfNecessary hq (by omega : 1≤p-1) hwide hr
        rcases hv with a | a | a | a <;> omega
      · omega
    have htype := rectHalfNecessary hq (by omega : 1≤q-p) hlow hg
    have he : q=p+2 ∧ B=2 := by
      rcases htype with a | a | a | a <;> omega
    have hleft : (2*(P%q))%q=2 := by
      calc
        (2*(P%q))%q = (P*2)%q := by rw [Nat.mul_comm 2 (P%q), Nat.mod_mul_mod]
        _ = (P*B)%q := by rw [he.2]
        _ = q-p := hB
        _ = 2 := by omega
    have hright : (2*1)%q=2 := Nat.mod_eq_of_lt (by omega)
    have hP1 := cancelMod hq (by decide : 0<(2:Nat)) (by omega : 2<q)
      (Nat.mod_lt _ (by omega)) (by omega : 1<q) (hleft.trans hright.symm)
    exact ⟨he.1,hP1⟩
  · rintro ⟨he,hP1⟩
    have hB : (P*2)%q=q-p := by
      rw [← Nat.mod_mul_mod P 2 q,hP1,Nat.one_mul,Nat.mod_eq_of_lt (by omega : 2<q)]
      omega
    have htwo : Rect q 2 2 := (onePrimeRigidity (by decide) (by omega)).2 ⟨rfl,rfl⟩
    have hh := rectComplement hq (by omega : 2<q) (by decide : 0<(2:Nat))
      (by omega : 2<q) htwo
    have hw : q-1-2=p-1 := by omega
    rw [hw] at hh
    exact (progressionCoverRect hq hp0 hpq hP (by decide) (by omega) hB).2 hh

#print axioms gcdPrimeOne
#print axioms cancelMod
#print axioms positiveSolution
#print axioms rectBound
#print axioms reflectedProduct
#print axioms rectComplement
#print axioms rectHalve
#print axioms tinyQuotient
#print axioms rectHalfBase
#print axioms rectHalfNecessary
#print axioms rectHalfClassification
#print axioms rectFullClassification
#print axioms zeroSumModIff
#print axioms progressionHitIff
#print axioms progressionCoverRect
#print axioms negProductResidue
#print axioms progressionMissOffset
#print axioms primeShapeOdd
#print axioms progressionOnePrimeClassification

end PrimorialGap
