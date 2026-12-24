import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Decide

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

end PrimorialGap
