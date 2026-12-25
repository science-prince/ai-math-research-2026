import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

-- Adaptive finite-window certificate. Credits: @science-prince; earlier lcm/support checker
-- architecture by @bigdegenenergy, PR #348036, and exact target by PR #348094.

namespace OMA.P_FibAdjacent3031to4500
open Finset

private def smallT (B a : ℕ) : ℚ :=
  (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ B), (1 - (p : ℚ)⁻¹)

private def sizeC (B u v : ℕ) : Prop :=
  (B : ℚ) * smallT B (Nat.fib v) ^ (if v % 2 = 1 then 4 else 2) ≤
    ((B : ℚ) + (((if v % 2 = 1 then 4 else 2 : ℕ)) : ℚ) *
      (((Nat.fib v).primeFactors.filter (fun p => ¬ p ≤ B)).card : ℚ)) *
      smallT B (Nat.fib u) ^ (if v % 2 = 1 then 4 else 2)

private def lcmTree (B : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if a ≤ B then a else 1
  | k + 1, a => Nat.lcm (lcmTree B k a) (lcmTree B k (a + 2 ^ k))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem dvd_lcmTree (B k : ℕ) : ∀ a d, a ≤ d → d < a + 2 ^ k → d ≤ B → d ∣ lcmTree B k a := by
  induction k with
  | zero =>
    intro a d h1 h2 h3
    have : d = a := by simp at h2; omega
    subst this
    simp [lcmTree, h3]
  | succ k ih =>
    intro a d h1 h2 h3
    rw [lcmTree]
    by_cases h : d < a + 2 ^ k
    · exact (ih a d h1 h h3).trans (Nat.dvd_lcm_left _ _)
    · have h2' : d < a + 2 ^ k + 2 ^ k := by rw [pow_succ] at h2; omega
      exact (ih (a + 2 ^ k) d (by omega) h2' h3).trans (Nat.dvd_lcm_right _ _)

private def tdLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if p < d * d then true else (p % d != 0 && tdLoop p fuel (d + 1))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem tdLoop_sound (p : ℕ) : ∀ fuel d, tdLoop p fuel d = true →
    ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [tdLoop] at h
  | succ fuel ih =>
    intro d h e hde hep hdvd
    simp only [tdLoop] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [hlt, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with heq | hlt2
      · subst heq; exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 e hlt2 hep hdvd

private def isPrimeTD (p : ℕ) : Bool := decide (2 ≤ p) && tdLoop p 1450 2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime_of_td {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  exact tdLoop_sound p 1450 2 h.2 _ hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

private def Info (B cap f : ℕ) (L : List ℕ) : Prop :=
  0 < f ∧ f < (B + 1) ^ (cap + 1) ∧ L.Nodup ∧ (∀ p ∈ L, 1 ≤ p) ∧
    f.primeFactors.filter (fun p => p ≤ B) = L.toFinset

private def goodSet (B cap Q f : ℕ) (L : List ℕ) : Bool :=
  decide (0 < f) && decide (f < (B + 1) ^ (cap + 1)) && decide (L.Nodup) &&
    L.all (fun p => isPrimeTD p && decide (p ≤ B) && f % p == 0) &&
    (L.prod ^ 22 % Nat.gcd f Q == 0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem goodSet_sound {B cap Q f : ℕ} {L : List ℕ}
    (hQ : ∀ d, 1 ≤ d → d ≤ B → d ∣ Q) (h : goodSet B cap Q f L = true) :
    Info B cap f L := by
  simp only [goodSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hf, hfb⟩, hnd⟩, hall⟩, hprod⟩ := h
  refine ⟨hf, hfb, hnd, fun p hp => (prime_of_td (hall p hp).1.1).one_lt.le, ?_⟩
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, hpf, -⟩, hpB⟩
    have hpg : p ∣ Nat.gcd f Q := Nat.dvd_gcd hpf (hQ p hp.one_lt.le hpB)
    have hg : Nat.gcd f Q ∣ L.prod ^ 22 := Nat.dvd_of_mod_eq_zero hprod
    have h1 : p ∣ L.prod := hp.dvd_of_dvd_pow (hpg.trans hg)
    obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_prod_iff.mp h1
    have hqp := prime_of_td (hall q hq).1.1
    rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
  · intro hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hall p hp
    exact ⟨⟨prime_of_td h1, Nat.dvd_of_mod_eq_zero h3, by omega⟩, h2⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prod_ratio (L : List ℕ) (h : ∀ p ∈ L, 1 ≤ p) :
    (L.map (fun p : ℕ => (1 - (p : ℚ)⁻¹))).prod * ((L.prod : ℕ) : ℚ) =
      (((L.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : 1 ≤ a := h a (by simp)
    have ih' := ih (fun p hp => h p (by simp [hp]))
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [Nat.cast_sub ha]
    rw [mul_mul_mul_comm, sub_mul, one_mul, inv_mul_cancel₀ ha0, ih', Nat.cast_one]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem smallT_eq {B cap f : ℕ} {L : List ℕ} (h : Info B cap f L) :
    smallT B f * ((L.prod : ℕ) : ℚ) = (f : ℚ) * (((L.map (fun p => p - 1)).prod : ℕ) : ℚ) := by
  obtain ⟨-, -, hnd, hone, hset⟩ := h
  unfold smallT
  rw [hset, List.prod_toFinset _ hnd, mul_assoc, prod_ratio L hone]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem tail_card_le {B cap f : ℕ} (hB : 0 < B) (hf : 0 < f)
    (hb : f < (B + 1) ^ (cap + 1)) :
    (f.primeFactors.filter (fun p => ¬ p ≤ B)).card ≤ cap := by
  set s := f.primeFactors.filter (fun p => ¬ p ≤ B)
  have h1 : (B + 1) ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id (B + 1) (fun x hx => by
      have := (mem_filter.mp hx).2; show B + 1 ≤ x; omega)
  have h2 : ∏ p ∈ s, p ∣ f :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd f)
  have h4 : (B + 1) ^ s.card < (B + 1) ^ (cap + 1) := h1.trans_lt ((Nat.le_of_dvd hf h2).trans_lt hb)
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < B + 1)).mp h4
  omega

private def failB (B cap fu fv : ℕ) (Lu Lv : List ℕ) (d : ℕ) : Bool :=
  decide ((B + d * cap) * (fu * (Lu.map (fun p => p - 1)).prod) ^ d * Lv.prod ^ d <
    B * (fv * (Lv.map (fun p => p - 1)).prod) ^ d * Lu.prod ^ d)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem algebra_step (b x y P R c : ℚ) (d : ℕ)
    (hP : 0 < P) (hR : 0 < R) (X Y : ℚ) (hx : x * P = X) (hy : y * R = Y)
    (h : b * y ^ d ≤ c * x ^ d) : b * Y ^ d * P ^ d ≤ c * X ^ d * R ^ d := by
  rw [← hx, ← hy, mul_pow, mul_pow]
  have hPd : 0 ≤ P ^ d * R ^ d := mul_nonneg (pow_nonneg hP.le _) (pow_nonneg hR.le _)
  have hh := mul_le_mul_of_nonneg_right h hPd
  calc b * (y ^ d * R ^ d) * P ^ d = b * y ^ d * (P ^ d * R ^ d) := by ac_rfl
    _ ≤ c * x ^ d * (P ^ d * R ^ d) := hh
    _ = (c * x ^ d * P ^ d) * R ^ d :=
      (mul_assoc (c * x ^ d) (P ^ d) (R ^ d)).symm
    _ = (c * (x ^ d * P ^ d)) * R ^ d :=
      congrArg (fun z : ℚ => z * R ^ d) (mul_assoc c (x ^ d) (P ^ d))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem fail_dir {B cap : ℕ} (hB : 0 < B) (u v : ℕ) (Lu Lv : List ℕ)
    (hu : Info B cap (Nat.fib u) Lu) (hv : Info B cap (Nat.fib v) Lv)
    (hfail : failB B cap (Nat.fib u) (Nat.fib v) Lu Lv (if v % 2 = 1 then 4 else 2) = true) :
    ¬ sizeC B u v := by
  intro hs
  unfold sizeC at hs
  set d := (if v % 2 = 1 then 4 else 2 : ℕ) with hd
  have ht := tail_card_le hB hv.1 hv.2.1
  set t := ((Nat.fib v).primeFactors.filter (fun p => ¬ p ≤ B)).card
  have hc : (B : ℚ) + (d : ℚ) * (t : ℚ) ≤ (B : ℚ) + (d : ℚ) * (cap : ℚ) := by
    have htc : (t : ℚ) ≤ (cap : ℚ) := Nat.cast_le.mpr ht
    simpa only [add_comm (B : ℚ)] using
      (add_le_add_left (mul_le_mul_of_nonneg_left htc (Nat.cast_nonneg d)) (B : ℚ))
  have hsu : 0 ≤ smallT B (Nat.fib u) ^ d := by
    unfold smallT
    refine pow_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) _
    refine Finset.prod_nonneg ?_
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
    have h1 : (1 : ℚ) ≤ (p : ℚ) := by simpa only [Nat.cast_one] using
      (Nat.cast_le.mpr hp1 : ((1 : ℕ) : ℚ) ≤ (p : ℚ))
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  have hs2 : (B : ℚ) * smallT B (Nat.fib v) ^ d ≤ ((B : ℚ) + (d : ℚ) * cap) * smallT B (Nat.fib u) ^ d :=
    hs.trans (mul_le_mul_of_nonneg_right hc hsu)
  have hPu : (0 : ℚ) < (Lu.prod : ℚ) :=
    Nat.cast_pos.mpr (List.prod_pos (fun p hp => hu.2.2.2.1 p hp))
  have hPv : (0 : ℚ) < (Lv.prod : ℚ) :=
    Nat.cast_pos.mpr (List.prod_pos (fun p hp => hv.2.2.2.1 p hp))
  have key := algebra_step _ _ _ _ _ _ d hPu hPv _ _ (smallT_eq hu) (smallT_eq hv) hs2
  simp only [failB, decide_eq_true_eq] at hfail
  have hfq : ((B * (Nat.fib v * (Lv.map (fun p => p - 1)).prod) ^ d * Lu.prod ^ d : ℕ) : ℚ) ≤
      (((B + d * cap) * (Nat.fib u * (Lu.map (fun p => p - 1)).prod) ^ d * Lv.prod ^ d : ℕ) : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using key
  have := (Nat.cast_le.mp hfq)
  omega

/-
Wheel certificate: if a prime divides the cofactor C, its residue modulo 210
is a unit. The checked product in that residue class includes the prime.
-/
private def apProd (r : ℕ) : ℕ → ℕ → ℕ
  | 0, a => 210 * a + r
  | k + 1, a => apProd r k a * apProd r k (a + 2 ^ k)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem dvd_apProd {p r : ℕ} (k : ℕ) :
    ∀ a j, a ≤ j → j < a + 2 ^ k → p ∣ 210 * j + r → p ∣ apProd r k a := by
  induction k with
  | zero =>
    intro a j h1 h2 hj
    have h : j = a := by simp at h2; omega
    subst j
    simpa only [apProd] using hj
  | succ k ih =>
    intro a j h1 h2 hj
    simp only [apProd]
    by_cases hb : j < a + 2 ^ k
    · exact dvd_mul_of_dvd_left (ih a j h1 hb hj) _
    · exact dvd_mul_of_dvd_right (ih (a + 2 ^ k) j (by omega)
        (by rw [pow_succ] at h2; omega) hj) _

private def wheelChecks (C : ℕ) : Prop :=
  ∀ r : Fin 210, Nat.Coprime r.val 210 →
    C.Coprime (apProd r.val 13 0) ∧ C.Coprime (apProd r.val 11 8192)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel_sound {C : ℕ} (hc : C.Coprime 210) (hwa : wheelChecks C)
    (p : ℕ) (hp : p.Prime) (hB : p ≤ 2150399) (hpC : p ∣ C) : False := by
  have hpc : Nat.Coprime p 210 :=
    hp.coprime_iff_not_dvd.mpr (fun hd => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpC hd))
  let r : Fin 210 := ⟨p % 210, Nat.mod_lt _ (by decide)⟩
  let j := p / 210
  have hform : 210 * j + r.val = p := Nat.div_add_mod _ _
  have hrc : Nat.Coprime r.val 210 := by
    apply (Nat.coprime_mul_left_add_left r.val 210 j).mp
    rwa [hform]
  obtain ⟨h0, h1⟩ := hwa r hrc
  have hj : j < 10240 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 210)).2 (by omega)
  have hd : p ∣ 210 * j + r.val := by simpa only [hform] using (dvd_refl p)
  by_cases hfirst : j < 8192
  · have hj' : j < 0 + (2 : ℕ) ^ 13 := by
      simpa only [Nat.zero_add, show (2 : ℕ) ^ 13 = 8192 by decide] using hfirst
    have d := dvd_apProd (r := r.val) 13 0 j (Nat.zero_le _) hj' hd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h0 hpC d)
  · have hlo : 8192 ≤ j := by omega
    have hj' : j < 8192 + (2 : ℕ) ^ 11 := by
      simpa only [show 8192 + (2 : ℕ) ^ 11 = 10240 by decide] using hj
    have d := dvd_apProd (r := r.val) 11 8192 j hlo hj' hd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h1 hpC d)

private def goodList (B cap f : ℕ) (L : List ℕ) : Bool :=
  decide (0 < f) && decide (f < (B + 1) ^ (cap + 1)) && decide (L.Nodup) &&
    L.all (fun p => isPrimeTD p && decide (p ≤ B) && f % p == 0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info_of_wheel {B cap f K C : ℕ} {L : List ℕ}
    (hB : B ≤ 2150399) (hc : C.Coprime 210) (hW : wheelChecks C)
    (hK : K ∣ C) (hF : f = L.prod * K) (hL : goodList B cap f L = true) :
    Info B cap f L := by
  simp only [goodList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
  obtain ⟨⟨⟨hf, hb⟩, hnd⟩, hall⟩ := hL
  refine ⟨hf, hb, hnd, fun p hp => (prime_of_td (hall p hp).1.1).one_lt.le, ?_⟩
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, hpf, -⟩, hpB⟩
    rw [hF] at hpf
    rcases hp.dvd_mul.mp hpf with hd | hd
    · obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_prod_iff.mp hd
      have hp' := (Nat.prime_dvd_prime_iff_eq hp (prime_of_td (hall q hq).1.1)).mp hpq
      simpa only [hp'] using hq
    · exact (wheel_sound hc hW p hp (hpB.trans hB) (hd.trans hK)).elim
  · intro hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hall p hp
    exact ⟨⟨prime_of_td h1, Nat.dvd_of_mod_eq_zero h3, by omega⟩, h2⟩

private def wheelBool (C r : ℕ) : Bool :=
  if Nat.Coprime r 210 then
    decide (C.Coprime (apProd r 13 0) ∧ C.Coprime (apProd r 11 8192))
  else true

private theorem wheelBool_sound {C r : Nat} (hr : Nat.Coprime r 210)
    (h : wheelBool C r = true) : C.Coprime (apProd r 13 0) ∧ C.Coprime (apProd r 11 8192) := by
  unfold wheelBool at h
  rw [if_pos hr] at h
  exact of_decide_eq_true h





private def C0 : ℕ := 2630930347619099906662275559973987666064009268409370315890618435450715856125506267793892771233200427853673845983320019168007792283288761849125854452625199589746509630047367089365698563034638514205474530912849914249203005835498383007779566610664185689949444191266721909812821475752246477345928049282785895979461387331951164675881776886169198464773310683092962557719392314071574867497318773099353763281799753714638800358099591388031694099575861306991846694028393096776015582966476326087709785429034542413253446654454517564288588765266172641831463295914670006216723446991749655907994958429627203846310659412478943253014007045586882981395315470932572793309511207475640911645336556750702545363844741782243412690581260740865563438463699149825695574120657017188393083192116261730348434659547265197225708976070122067491909307831440389792032454363127443253030406593669324221998619106425039286011438132566488354691138654588510820902096392496069028089025922943819165913038616534579586376841057010912974534037795636447877438233101398068428194526214505020785938993307099721121830312894157882900626890100097942827967662890284684641312727316584499271718250438882226295726363287796364793228830941372812246287192846924952876373547633449325360275358143836674293688329182743263
private def R0a : ℕ := 95084394056265490538196833512179166850412204856687136817767653794286280131311061913575177912597373559580170438028700004964775963147254143448738621760623248515966878533816355939727168041622417052635159426262821448283470259294080373493841851938153981598580869381893765511317699643350249633521710075826325085055335570173896253965522114599993136428100186930252691277239554016036313829897689470767607040922475408679834533421384847787416560808768447642844164574986466297969689054203583104767124684299564404746592048230415977407906284766590069816555075862827951132266673279652642407240337671517930737410873208105696708528269417141963903713
private def R0b : ℕ := 27669423292136312423900149100327218218603352474556279934359255854880228578819422205618807440148101584028154173758296223663250824832119228047976751511183896191769446163156877527310178627099915503855269789527899744801572024309145754445942849978975077521314229745506871093021308956537198768705231103987558417478954726855154340703462457574302710922745999343496858763497197001939446585212942879071229185613682180444804190851056950066891341823650511836590687129542185450755510084527044267871006547297453953721297995393827848829076968456351515593393992175714659966809738167410094183113453961999211290623461230776707768405783123580351

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem cof0 : C0 = R0a * R0b := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem reg0 : C0.Coprime 210 := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_0 : (List.range 10).all (fun k => wheelBool C0 (0 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_1 : (List.range 10).all (fun k => wheelBool C0 (10 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_2 : (List.range 10).all (fun k => wheelBool C0 (20 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_3 : (List.range 10).all (fun k => wheelBool C0 (30 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_4 : (List.range 10).all (fun k => wheelBool C0 (40 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_5 : (List.range 10).all (fun k => wheelBool C0 (50 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_6 : (List.range 10).all (fun k => wheelBool C0 (60 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_7 : (List.range 10).all (fun k => wheelBool C0 (70 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_8 : (List.range 10).all (fun k => wheelBool C0 (80 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_9 : (List.range 10).all (fun k => wheelBool C0 (90 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_10 : (List.range 10).all (fun k => wheelBool C0 (100 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_11 : (List.range 10).all (fun k => wheelBool C0 (110 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_12 : (List.range 10).all (fun k => wheelBool C0 (120 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_13 : (List.range 10).all (fun k => wheelBool C0 (130 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_14 : (List.range 10).all (fun k => wheelBool C0 (140 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_15 : (List.range 10).all (fun k => wheelBool C0 (150 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_16 : (List.range 10).all (fun k => wheelBool C0 (160 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_17 : (List.range 10).all (fun k => wheelBool C0 (170 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_18 : (List.range 10).all (fun k => wheelBool C0 (180 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_19 : (List.range 10).all (fun k => wheelBool C0 (190 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_20 : (List.range 10).all (fun k => wheelBool C0 (200 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem okWheel0 : wheelChecks C0 := by
  intro r hr
  have rh : r.val < 210 := r.isLt
  have hc : (0 ≤ r.val ∧ r.val < 10) ∨ (10 ≤ r.val ∧ r.val < 20) ∨ (20 ≤ r.val ∧ r.val < 30) ∨ (30 ≤ r.val ∧ r.val < 40) ∨ (40 ≤ r.val ∧ r.val < 50) ∨ (50 ≤ r.val ∧ r.val < 60) ∨ (60 ≤ r.val ∧ r.val < 70) ∨ (70 ≤ r.val ∧ r.val < 80) ∨ (80 ≤ r.val ∧ r.val < 90) ∨ (90 ≤ r.val ∧ r.val < 100) ∨ (100 ≤ r.val ∧ r.val < 110) ∨ (110 ≤ r.val ∧ r.val < 120) ∨ (120 ≤ r.val ∧ r.val < 130) ∨ (130 ≤ r.val ∧ r.val < 140) ∨ (140 ≤ r.val ∧ r.val < 150) ∨ (150 ≤ r.val ∧ r.val < 160) ∨ (160 ≤ r.val ∧ r.val < 170) ∨ (170 ≤ r.val ∧ r.val < 180) ∨ (180 ≤ r.val ∧ r.val < 190) ∨ (190 ≤ r.val ∧ r.val < 200) ∨ (200 ≤ r.val ∧ r.val < 210) := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20
  · have h := List.all_eq_true.mp wheel0_0 (r.val - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (r.val - 0) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_1 (r.val - 10) (List.mem_range.mpr (by omega))
    rw [show 10 + (r.val - 10) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_2 (r.val - 20) (List.mem_range.mpr (by omega))
    rw [show 20 + (r.val - 20) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_3 (r.val - 30) (List.mem_range.mpr (by omega))
    rw [show 30 + (r.val - 30) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_4 (r.val - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (r.val - 40) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_5 (r.val - 50) (List.mem_range.mpr (by omega))
    rw [show 50 + (r.val - 50) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_6 (r.val - 60) (List.mem_range.mpr (by omega))
    rw [show 60 + (r.val - 60) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_7 (r.val - 70) (List.mem_range.mpr (by omega))
    rw [show 70 + (r.val - 70) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_8 (r.val - 80) (List.mem_range.mpr (by omega))
    rw [show 80 + (r.val - 80) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_9 (r.val - 90) (List.mem_range.mpr (by omega))
    rw [show 90 + (r.val - 90) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_10 (r.val - 100) (List.mem_range.mpr (by omega))
    rw [show 100 + (r.val - 100) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_11 (r.val - 110) (List.mem_range.mpr (by omega))
    rw [show 110 + (r.val - 110) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_12 (r.val - 120) (List.mem_range.mpr (by omega))
    rw [show 120 + (r.val - 120) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_13 (r.val - 130) (List.mem_range.mpr (by omega))
    rw [show 130 + (r.val - 130) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_14 (r.val - 140) (List.mem_range.mpr (by omega))
    rw [show 140 + (r.val - 140) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_15 (r.val - 150) (List.mem_range.mpr (by omega))
    rw [show 150 + (r.val - 150) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_16 (r.val - 160) (List.mem_range.mpr (by omega))
    rw [show 160 + (r.val - 160) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_17 (r.val - 170) (List.mem_range.mpr (by omega))
    rw [show 170 + (r.val - 170) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_18 (r.val - 180) (List.mem_range.mpr (by omega))
    rw [show 180 + (r.val - 180) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_19 (r.val - 190) (List.mem_range.mpr (by omega))
    rw [show 190 + (r.val - 190) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_20 (r.val - 200) (List.mem_range.mpr (by omega))
    rw [show 200 + (r.val - 200) = r.val by omega] at h
    exact wheelBool_sound hr h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info0a : Info 2000001 149 (Nat.fib 3031) [13] := by
  apply info_of_wheel (K := R0a) (C := C0) (by decide) reg0 okWheel0
  · rw [cof0]; exact dvd_mul_right _ _
  · rw [← Nat.fastFib_eq]; decide +kernel
  · rw [← Nat.fastFib_eq]; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info0b : Info 2000001 149 (Nat.fib 3032) [3, 7, 757, 4547] := by
  apply info_of_wheel (K := R0b) (C := C0) (by decide) reg0 okWheel0
  · rw [cof0]; exact dvd_mul_left _ _
  · rw [← Nat.fastFib_eq]; decide +kernel
  · rw [← Nat.fastFib_eq]; decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem exception0 : ¬ (sizeC 2000001 3031 3032 ∧ sizeC 2000001 3032 3031) := by
  have test : failB 2000001 149 (Nat.fastFib 3031) (Nat.fastFib 3032) [13] [3, 7, 757, 4547]
      (if (3032 : ℕ) % 2 = 1 then 4 else 2) = true := by decide +kernel
  simp only [Nat.fastFib_eq] at test
  rintro ⟨ha, _⟩
  exact fail_dir (by decide) 3031 3032 [13] [3, 7, 757, 4547] info0a info0b test ha

private def C1 : ℕ := 991613423409319961453629867090459090966668286693163147009323690308649762087813622614960752072347288743521002124577086710359226173689702881213471732792183307376049478196654241078157689007398095322443936829112296460144305119379318994162453286311882003708367196099121976333625109888217109832092554350206904737752232257315426122758434103918381959785543967146149192444502016077442430771500915198066550601548825507455771738484318250331325005121208354493865119263172314497501150928307770929880722092085601081509083236551297241738826445655807053364748343496991889642947989687504569713420587237673055197052926376559795043985932626664970386395833027584629676975770227049910733129801509016636592057134515747368662860737352699177398309811428585250155195329757896510347322290213434912246268998994789555620991116495788663022710313709801437004568958025100783885170418278952453626914066023756357432056852788888482013019654336643800751444392645243027550493435212356929963304025711803266710890434060997137289353282634241798170048446470184845586185647370027744402124137298748589777140794765979952859382825025027459961574083579170266491509756810046370612817718625678485406337620571697878128828564096648607862646577376828921220119861133367434127261293327335832372600726831376107175308228592185628537898548868144068361053799651501608462410589240865125584796814024275609180840651166134465708246645585025478623895315953736992562935756503412702534054675241049080710470596568027416557107518170722899402427639661381667613342207464381662318040519776290480393461
private def R1a : ℕ := 105051700752543759601243387155195154357576952531978909347733028659190162519429810257184743434077723778087145618118318739294063658525634934414221853811349998425332650821950104613282061140039606344151579358518989351053389656267890477083286115104224952035750771823531695359596112089477823851085144360156283680291351245443880222090597347747901086333222267139172573500862525251075367181429948047178906047867751566690229012711015960375283169152357176248764432915588297395177309972171907912764340676420963741865128191877670012795739241336010116931147095176079544787422654671409746869876935575191905453660415088983564890801203054477762970779363404306366596119807582648539296358657411476650562621332410048775532493755132520497309779403647499585976272032440488782813876420429
private def R1b : ℕ := 9439289571761727788843479449401542560692296802575567622445358384352970338962770997816021202748954086212318045236881175835819413098198159097311207319439182492023290749495073156340679649064233996037451957041781296125071110996659274443348017489008550040276919744178662048008528936769189348448300902700946077810144373824400819335950347443368233530332829300904174894006872338343683164373716648413241286111508240318023895625596087970794912931872401829686170622444533565502210768101204296509792734015258339862034760086045425583349848644423754902541695496951879109662434040335572575050114975934257215078922869996563343519144946044049841493525634458332215036521731477951431777180926048865503242483791998542624101059654299028345473632450018989150467295196297647325997670475022409

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem cof1 : C1 = R1a * R1b := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem reg1 : C1.Coprime 210 := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_0 : (List.range 10).all (fun k => wheelBool C1 (0 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_1 : (List.range 10).all (fun k => wheelBool C1 (10 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_2 : (List.range 10).all (fun k => wheelBool C1 (20 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_3 : (List.range 10).all (fun k => wheelBool C1 (30 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_4 : (List.range 10).all (fun k => wheelBool C1 (40 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_5 : (List.range 10).all (fun k => wheelBool C1 (50 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_6 : (List.range 10).all (fun k => wheelBool C1 (60 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_7 : (List.range 10).all (fun k => wheelBool C1 (70 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_8 : (List.range 10).all (fun k => wheelBool C1 (80 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_9 : (List.range 10).all (fun k => wheelBool C1 (90 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_10 : (List.range 10).all (fun k => wheelBool C1 (100 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_11 : (List.range 10).all (fun k => wheelBool C1 (110 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_12 : (List.range 10).all (fun k => wheelBool C1 (120 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_13 : (List.range 10).all (fun k => wheelBool C1 (130 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_14 : (List.range 10).all (fun k => wheelBool C1 (140 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_15 : (List.range 10).all (fun k => wheelBool C1 (150 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_16 : (List.range 10).all (fun k => wheelBool C1 (160 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_17 : (List.range 10).all (fun k => wheelBool C1 (170 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_18 : (List.range 10).all (fun k => wheelBool C1 (180 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_19 : (List.range 10).all (fun k => wheelBool C1 (190 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_20 : (List.range 10).all (fun k => wheelBool C1 (200 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem okWheel1 : wheelChecks C1 := by
  intro r hr
  have rh : r.val < 210 := r.isLt
  have hc : (0 ≤ r.val ∧ r.val < 10) ∨ (10 ≤ r.val ∧ r.val < 20) ∨ (20 ≤ r.val ∧ r.val < 30) ∨ (30 ≤ r.val ∧ r.val < 40) ∨ (40 ≤ r.val ∧ r.val < 50) ∨ (50 ≤ r.val ∧ r.val < 60) ∨ (60 ≤ r.val ∧ r.val < 70) ∨ (70 ≤ r.val ∧ r.val < 80) ∨ (80 ≤ r.val ∧ r.val < 90) ∨ (90 ≤ r.val ∧ r.val < 100) ∨ (100 ≤ r.val ∧ r.val < 110) ∨ (110 ≤ r.val ∧ r.val < 120) ∨ (120 ≤ r.val ∧ r.val < 130) ∨ (130 ≤ r.val ∧ r.val < 140) ∨ (140 ≤ r.val ∧ r.val < 150) ∨ (150 ≤ r.val ∧ r.val < 160) ∨ (160 ≤ r.val ∧ r.val < 170) ∨ (170 ≤ r.val ∧ r.val < 180) ∨ (180 ≤ r.val ∧ r.val < 190) ∨ (190 ≤ r.val ∧ r.val < 200) ∨ (200 ≤ r.val ∧ r.val < 210) := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20
  · have h := List.all_eq_true.mp wheel1_0 (r.val - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (r.val - 0) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_1 (r.val - 10) (List.mem_range.mpr (by omega))
    rw [show 10 + (r.val - 10) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_2 (r.val - 20) (List.mem_range.mpr (by omega))
    rw [show 20 + (r.val - 20) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_3 (r.val - 30) (List.mem_range.mpr (by omega))
    rw [show 30 + (r.val - 30) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_4 (r.val - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (r.val - 40) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_5 (r.val - 50) (List.mem_range.mpr (by omega))
    rw [show 50 + (r.val - 50) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_6 (r.val - 60) (List.mem_range.mpr (by omega))
    rw [show 60 + (r.val - 60) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_7 (r.val - 70) (List.mem_range.mpr (by omega))
    rw [show 70 + (r.val - 70) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_8 (r.val - 80) (List.mem_range.mpr (by omega))
    rw [show 80 + (r.val - 80) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_9 (r.val - 90) (List.mem_range.mpr (by omega))
    rw [show 90 + (r.val - 90) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_10 (r.val - 100) (List.mem_range.mpr (by omega))
    rw [show 100 + (r.val - 100) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_11 (r.val - 110) (List.mem_range.mpr (by omega))
    rw [show 110 + (r.val - 110) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_12 (r.val - 120) (List.mem_range.mpr (by omega))
    rw [show 120 + (r.val - 120) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_13 (r.val - 130) (List.mem_range.mpr (by omega))
    rw [show 130 + (r.val - 130) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_14 (r.val - 140) (List.mem_range.mpr (by omega))
    rw [show 140 + (r.val - 140) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_15 (r.val - 150) (List.mem_range.mpr (by omega))
    rw [show 150 + (r.val - 150) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_16 (r.val - 160) (List.mem_range.mpr (by omega))
    rw [show 160 + (r.val - 160) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_17 (r.val - 170) (List.mem_range.mpr (by omega))
    rw [show 170 + (r.val - 170) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_18 (r.val - 180) (List.mem_range.mpr (by omega))
    rw [show 180 + (r.val - 180) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_19 (r.val - 190) (List.mem_range.mpr (by omega))
    rw [show 190 + (r.val - 190) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_20 (r.val - 200) (List.mem_range.mpr (by omega))
    rw [show 200 + (r.val - 200) = r.val by omega] at h
    exact wheelBool_sound hr h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info1a : Info 2000001 149 (Nat.fib 3703) [13, 8693, 28657] := by
  apply info_of_wheel (K := R1a) (C := C1) (by decide) reg1 okWheel1
  · rw [cof1]; exact dvd_mul_right _ _
  · rw [← Nat.fastFib_eq]; decide +kernel
  · rw [← Nat.fastFib_eq]; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info1b : Info 2000001 149 (Nat.fib 3704) [3, 7, 2777] := by
  apply info_of_wheel (K := R1b) (C := C1) (by decide) reg1 okWheel1
  · rw [cof1]; exact dvd_mul_left _ _
  · rw [← Nat.fastFib_eq]; decide +kernel
  · rw [← Nat.fastFib_eq]; decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem exception1 : ¬ (sizeC 2000001 3703 3704 ∧ sizeC 2000001 3704 3703) := by
  have test : failB 2000001 149 (Nat.fastFib 3703) (Nat.fastFib 3704) [13, 8693, 28657] [3, 7, 2777]
      (if (3704 : ℕ) % 2 = 1 then 4 else 2) = true := by decide +kernel
  simp only [Nat.fastFib_eq] at test
  rintro ⟨ha, _⟩
  exact fail_dir (by decide) 3703 3704 [13, 8693, 28657] [3, 7, 2777] info1a info1b test ha


theorem checkedEnd3031 :
    sizeC 99989 3031 3032 → sizeC 99989 3032 3031 →
    sizeC 2000001 3031 3032 → sizeC 2000001 3032 3031 →
    (Nat.fib 3031).totient ≠ (Nat.fib 3032).totient := by
  intro _ _ h0 h1
  exact (exception0 ⟨h0,h1⟩).elim

theorem checkedEnd3703 :
    sizeC 99989 3703 3704 → sizeC 99989 3704 3703 →
    sizeC 2000001 3703 3704 → sizeC 2000001 3704 3703 →
    (Nat.fib 3703).totient ≠ (Nat.fib 3704).totient := by
  intro _ _ h0 h1
  exact (exception1 ⟨h0,h1⟩).elim

#print axioms wheelBool_sound
#print axioms okWheel0
#print axioms okWheel1
#print axioms exception0
#print axioms exception1
#print axioms checkedEnd3031
#print axioms checkedEnd3703

end OMA.P_FibAdjacent3031to4500
