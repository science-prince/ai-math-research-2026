import Init
namespace CubicEvenPrimitiveOrder
private theorem least_nat_witness (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ d, P d ∧ ∀ e, P e → d ≤ e := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases B : ∃ e, e < n ∧ P e
    · obtain ⟨e, he, Pe⟩ := B
      exact ih e he Pe
    · refine ⟨n, hn, ?_⟩
      intro e Pe
      exact Nat.le_of_not_gt (fun he => B ⟨e, he, Pe⟩)
theorem odd_proper_divisor_three_mul_le {d n : Nat} (_hd : 0 < d)
    (hn : n % 2 = 1) (hdiv : d ∣ n) (hlt : d < n) : 3 * d ≤ n := by
  obtain ⟨j, rfl⟩ := hdiv
  have hj : 3 ≤ j := by
    by_cases H : 3 ≤ j
    · exact H
    · have ej : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases ej with rfl | rfl | rfl
      · simp at hlt
      · simp at hlt
      · rw [Nat.mul_mod] at hn
        simp at hn
  have H := Nat.mul_le_mul_left d hj
  simpa [Nat.mul_comm] using H
theorem power_lt_of_exponent_third {p q m d : Nat} (hq : 1 < q) (hpq : q < p)
    (hm : 1 ≤ m) (heq : p^3 - p = q^m - q)
    (hd : 3*d ≤ m) : q^d < p := by
  have hp : 0 < p := by omega
  have hpp : p ≤ p^3 := by
    simpa using Nat.pow_le_pow_right hp (show 1≤3 by decide)
  have hqq : q ≤ q^m := by
    simpa using Nat.pow_le_pow_right (show 0 < q by omega) hm
  have pcub : q^m < p^3 := by omega
  have cb : (q^d)^3 ≤ q^m := by
    rw [← Nat.pow_mul, Nat.mul_comm d]
    exact Nat.pow_le_pow_right (show 0<q by omega) hd
  by_cases hr : q^d < p
  · exact hr
  · have hr' : p≤q^d := Nat.le_of_not_gt hr
    have X := Nat.pow_le_pow_left hr' 3
    omega
private theorem mod_dvd_pred {p a : Nat} (hp : 1<p) (ha : 0<a)
    (h : p ∣ a-1) : a % p = 1 := by
  obtain ⟨k,hk⟩ := h
  have ha' : a = p*k+1 := by omega
  rw [ha', Nat.add_mod]
  simp [Nat.mod_eq_of_lt hp]
theorem power_residue_reduces {p q n t : Nat} (hp : 1 < p)
    (h : q^n % p = 1) : q^t % p = q^(t%n) % p := by
  calc
    q^t % p = ((q^n)^(t/n)*q^(t%n)) % p := by
      have hd : n*(t/n)+t%n=t := Nat.div_add_mod t n
      rw [← Nat.pow_mul, ← Nat.pow_add, hd]
    _ = q^(t%n) % p := by
      rw [Nat.mul_mod, Nat.pow_mod (q^n)]
      simp only [h,Nat.one_pow,Nat.mod_eq_of_lt hp,Nat.one_mul,Nat.mod_mod]
private theorem p_dvd_quotient_pow_pred {p q m : Nat} (hm : 1≤m)
    (hcop : p.gcd q = 1) (heq : p^3-p=q^m-q) : p∣q^(m-1)-1 := by
  have D : p∣p^3-p := Nat.dvd_sub (Nat.dvd_mul_left p (p^2)) (Nat.dvd_refl p)
  have E : (q^(m-1)-1)*q=q^m-q := by
    rw [Nat.sub_mul,Nat.one_mul,← Nat.pow_succ]
    have H : (m-1).succ = m := by omega
    rw [H]
  rw [heq,← E] at D
  have H := Nat.dvd_gcd (Nat.dvd_mul_left p (q^(m-1)-1)) D
  simpa only [Nat.gcd_mul_left,hcop,Nat.mul_one] using H
/-- For even m, m-1 is the least positive exponent giving residue 1 modulo p.
    Primality is not used: coprimality suffices for this statement. -/
theorem exact_positive_period {p q m : Nat} (hq : 1 < q) (hpq : q < p)
    (hm : 2≤m) (he : m%2=0) (hcop : p.gcd q = 1)
    (heq : p^3-p=q^m-q) :
    q^(m-1)%p=1 ∧ ∀ t : Nat, q^t%p=1 → (m-1)∣t := by
  let n := m-1
  have hnpos : 0<n := by dsimp [n]; omega
  have hnodd : n%2=1 := by dsimp [n]; omega
  have hp : 1<p := by omega
  have hn : q^n%p=1 :=
    mod_dvd_pred hp (Nat.pow_pos (show 0<q by omega)) (p_dvd_quotient_pow_pred (by omega) hcop heq)
  change q^n%p=1 ∧ _
  refine ⟨hn,?_⟩
  obtain ⟨d, ⟨hd,hD⟩,hmin⟩ :=
    least_nat_witness (fun e => 0<e ∧ q^e%p=1) n ⟨hnpos,hn⟩
  have dvd_any (t : Nat) (ht : q^t%p=1) : d ∣ t := by
    have HH := power_residue_reduces (n:=d) (t:=t) hp hD
    rw [ht] at HH
    apply Nat.dvd_of_mod_eq_zero
    by_cases hzero : t%d=0
    · exact hzero
    · have hmin' := hmin (t%d) ⟨by omega, HH.symm⟩
      have hlt := Nat.mod_lt t hd
      omega
  have hdn : d ∣ n := dvd_any n hn
  have d_le : d ≤ n := Nat.le_of_dvd hnpos hdn
  have deq : d=n := by
    by_cases H : d=n
    · exact H
    · have hsmall := odd_proper_divisor_three_mul_le hd hnodd hdn (by omega)
      have hlt := power_lt_of_exponent_third hq hpq (by omega) heq (show 3*d≤m by dsimp [n] at hsmall; omega)
      rw [Nat.mod_eq_of_lt hlt] at hD
      have H : 1 < q^d := by
        have hh := Nat.pow_le_pow_right (show 0<q by omega) (show 1≤d by omega)
        simp only [Nat.pow_one] at hh
        omega
      omega
  simpa only [deq] using dvd_any
/-- Fermat's residue condition, when available, yields the extra modulus of p-1. -/
theorem period_dvd_p_pred {p q m : Nat} (hq : 1<q) (hpq : q<p)
    (hm : 2≤m) (he : m%2=0) (hcop : p.gcd q=1)
    (heq : p^3-p=q^m-q) (hfermat : q^(p-1)%p=1) :
    (m-1)∣p-1 :=
  (exact_positive_period hq hpq hm he hcop heq).2 (p-1) hfermat

private theorem pred_dvd_cubic (p : Nat) : p-1 ∣ p^3-p := by
  have H : (p-1)*(p+1)=p^2-1 := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    omega
  refine ⟨(p+1)*p,?_⟩
  rw [← Nat.mul_assoc,H,Nat.sub_mul,Nat.one_mul]
  rw [Nat.pow_succ]
/-- At any auxiliary modulus dividing m-1 and coprime to q, the cubic RHS
    must vanish: it is not sufficient for it merely to be in the cubic image. -/
theorem aux_residue_when_dvd_period {p q m r : Nat} (hq : 1<q) (hpq : q<p)
    (hm : 2≤m) (he : m%2=0) (hcop : p.gcd q=1)
    (heq : p^3-p=q^m-q) (hfermat : q^(p-1)%p=1)
    (hr : 1<r) (hd : r∣m-1) (hc : r.gcd q=1) : q^(m-1)%r=1 := by
  have hP := period_dvd_p_pred hq hpq hm he hcop heq hfermat
  have fp : r ∣ p^3-p := Nat.dvd_trans (Nat.dvd_trans hd hP) (pred_dvd_cubic p)
  have E : (q^(m-1)-1)*q = q^m-q := by
    rw [Nat.sub_mul,Nat.one_mul,←Nat.pow_succ]
    have H:(m-1).succ=m := by omega
    rw [H]
  rw [heq,←E] at fp
  have g := Nat.dvd_gcd (Nat.dvd_mul_left r (q^(m-1)-1)) fp
  apply mod_dvd_pred hr (Nat.pow_pos (show 0<q by omega))
  simpa only [Nat.gcd_mul_left,hc,Nat.mul_one] using g
/-- Modulo 5, a nonzero residue whose odd power is 1 must itself be 1. -/
theorem odd_power_one_mod_five {q n : Nat} (hn : n%2=1)
    (h : q^n%5=1) : q%5=1 := by
  have hn4 : n%4=1 ∨ n%4=3 := by omega
  have p5 : 1<5 := by decide
  have hq5 : q%5<5 := Nat.mod_lt _ (by decide)
  have cases : q%5=0 ∨ q%5=1 ∨ q%5=2 ∨ q%5=3 ∨ q%5=4 := by omega
  have np : 0<n := by omega
  rcases cases with c | c | c | c | c
  · rw [Nat.pow_mod,c,Nat.zero_pow np] at h
    simp at h
  · exact c
  all_goals
    have H : q^4%5=1 := by rw [Nat.pow_mod,c]
    rw [power_residue_reduces (n:=4) (t:=n) p5 H,Nat.pow_mod,c] at h
    rcases hn4 with d|d <;> rw [d] at h <;> contradiction
/-- Concrete 5-mask, without enumerating p, q, or m. -/
theorem five_dvd_period_forces_base_one {p q m : Nat} (hq : 1<q) (hpq : q<p)
    (hm : 2≤m) (he : m%2=0) (hcop : p.gcd q=1)
    (heq : p^3-p=q^m-q) (hfermat : q^(p-1)%p=1)
    (hd : 5∣m-1) (hc : (5:Nat).gcd q=1) : q%5=1 :=
  odd_power_one_mod_five (by omega)
    (aux_residue_when_dvd_period hq hpq hm he hcop heq hfermat (by decide) hd hc)

/-- The known odd m=7 solution does not have period m-1: the parity cannot be dropped. -/
theorem odd_solution_negative_fixture :
    (1:Nat)<3 ∧ 3<13 ∧ Nat.gcd 13 3 = 1 ∧
    (13:Nat)^3-13=3^7-3 ∧ (3:Nat)^3%13=1 ∧ ¬ (7-1:Nat) ∣ 3 := by decide
/-- The order-linked mask is strictly stronger than the bare cubic image at 5:
    q=73 and m=26 pass the latter, but violate the base-residue requirement. -/
theorem five_mask_strict_fixture :
    (73:Nat)%24=1 ∧ (26:Nat)%2=0 ∧ 5 ∣ (26-1:Nat) ∧ Nat.gcd 5 73=1 ∧
    ((2:Nat)^3-2)%5 = ((73:Nat)^26-73)%5 ∧ (73:Nat)%5≠1 := by decide
end CubicEvenPrimitiveOrder
#print axioms CubicEvenPrimitiveOrder.odd_proper_divisor_three_mul_le
#print axioms CubicEvenPrimitiveOrder.power_lt_of_exponent_third
#print axioms CubicEvenPrimitiveOrder.power_residue_reduces
#print axioms CubicEvenPrimitiveOrder.exact_positive_period
#print axioms CubicEvenPrimitiveOrder.period_dvd_p_pred
#print axioms CubicEvenPrimitiveOrder.aux_residue_when_dvd_period
#print axioms CubicEvenPrimitiveOrder.odd_power_one_mod_five
#print axioms CubicEvenPrimitiveOrder.five_dvd_period_forces_base_one
#print axioms CubicEvenPrimitiveOrder.odd_solution_negative_fixture
#print axioms CubicEvenPrimitiveOrder.five_mask_strict_fixture

namespace CubicEvenOrderMasks
open CubicEvenPrimitiveOrder

theorem power_one_at_gcd_of_periods {p q u v : Nat} (hp : 1<p)
    (hu : q^u%p=1) (hv : q^v%p=1) : q^(u.gcd v)%p=1 := by
  induction u using Nat.strongRecOn generalizing v with
  | ind u ih =>
    by_cases hz : u=0
    · subst u
      simpa only [Nat.gcd_zero_left] using hv
    · rw [Nat.gcd_rec]
      have hr := power_residue_reduces (n:=u) (t:=v) hp hu
      have h' : q^(v%u)%p=1 := hr.symm.trans hv
      exact ih (v%u) (Nat.mod_lt v (Nat.pos_of_ne_zero hz)) h' hu

theorem gcd_only_needs_base_residue (r q : Nat) : r.gcd (q%r) = r.gcd q := by
  calc
    r.gcd (q%r) = (q%r).gcd r := Nat.gcd_comm _ _
    _ = r.gcd q := (Nat.gcd_rec r q).symm

/-- The opaque lookup can be a reusable table.  At run time this helper uses
    no modular power: it computes q mod r, activated divisibility, and the
    gcd index into the prevalidated row. -/
def orderAuxMask (r q m f : Nat) (lookup : Nat → Nat → Bool) : Bool :=
  let a := q%r
  let n := m-1
  if n%r=0 ∧ r.gcd a=1 then lookup a (n.gcd f) else true

theorem orderAux_lookup_pos_index {r q f : Nat} (hr : 1<r) (hf : 0<f) (n : Nat) :
    q%r<r ∧ n.gcd f≤f :=
  ⟨Nat.mod_lt _ (by omega), Nat.gcd_le_right n hf⟩

/-- With an odd exponent phase, only odd divisors of the common period can
    ever index the table. No even-exponent cells need to be certified. -/
theorem gcd_index_is_odd_divisor (n f : Nat) (hn : n%2=1) :
    n.gcd f ∣ f ∧ (n.gcd f)%2=1 := by
  refine ⟨Nat.gcd_dvd_right n f,?_⟩
  by_cases h : (n.gcd f)%2=1
  · exact h
  · have he : 2∣n.gcd f := Nat.dvd_of_mod_eq_zero (by omega)
    have hx := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans he (Nat.gcd_dvd_left n f))
    omega

/-- Two independent readiness facts are the base-row's known period and the
    correctness of its stored truth values.  No assumption that a test
    passes is made; a false read is an obstruction. -/
theorem orderAuxMask_sound {p q m r f : Nat} (lookup : Nat → Nat → Bool)
    (hq : 1<q) (hpq : q<p) (hm : 2≤m) (he : m%2=0)
    (hcop : p.gcd q=1) (heq : p^3-p=q^m-q) (hfermat : q^(p-1)%p=1)
    (hr : 1<r) (hf : 0<f)
    (periodReady : (q%r)^f%r=1)
    (rowReady : ∀ k, k∣f → k%2=1 → lookup (q%r) k = (((q%r)^k%r)==1)) :
    orderAuxMask r q m f lookup=true := by
  unfold orderAuxMask
  dsimp only
  by_cases H : (m-1)%r=0 ∧ r.gcd (q%r)=1
  · rw [if_pos H]
    have hd : r∣m-1 := Nat.dvd_of_mod_eq_zero H.1
    have hc : r.gcd q=1 := by simpa only [gcd_only_needs_base_residue] using H.2
    have HP := aux_residue_when_dvd_period hq hpq hm he hcop heq hfermat hr hd hc
    rw [Nat.pow_mod] at HP
    have J := power_one_at_gcd_of_periods hr HP periodReady
    have oddn : (m-1)%2=1 := by omega
    have I := gcd_index_is_odd_divisor (m-1) f oddn
    rw [rowReady _ I.1 I.2, beq_iff_eq]
    exact J
  · rw [if_neg H]

/-- Chosen one-row diagnostic, not a search: raw cubic image at 17 accepts the
    base/exponent (73,52) via residue 13, but the linked mask rejects it. -/
theorem seventeen_strict_fixture :
    ((73:Nat)%17)^16%17=1 ∧ (17:Nat)∣52-1 ∧
    ((13:Nat)^3-13)%17=((73:Nat)^52-73)%17 ∧
    orderAuxMask 17 73 52 16 (fun a k => (a^k%17)==1)=false := by decide

theorem lookup_requires_enabled_phase_fixture :
    orderAuxMask 17 73 50 16 (fun _ _ => false)=true ∧
    orderAuxMask 17 170 52 16 (fun _ _ => false)=true := by decide

end CubicEvenOrderMasks
#print axioms CubicEvenOrderMasks.power_one_at_gcd_of_periods
#print axioms CubicEvenOrderMasks.gcd_only_needs_base_residue
#print axioms CubicEvenOrderMasks.orderAux_lookup_pos_index
#print axioms CubicEvenOrderMasks.gcd_index_is_odd_divisor
#print axioms CubicEvenOrderMasks.orderAuxMask_sound
#print axioms CubicEvenOrderMasks.seventeen_strict_fixture
#print axioms CubicEvenOrderMasks.lookup_requires_enabled_phase_fixture
