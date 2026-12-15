import Witness
set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Supplemental consequences for the two classical Wieferich exponents.
   This is not a proof of the official large-exponent branch. -/
namespace Witness46

theorem incompatible {p q r : Nat} (hp : p.Prime)
    (bq : bad p q) (br : bad p r) (rq : r≠q)
    (nq : ¬q^2∣2^p-1) (nr : ¬r^2∣2^p-1)
    (neq : ¬p^2∣r-q) (opp : ¬p^2∣r*q-1) :
    4*good p (2^p-1) ≤ tau (2^p-1) := by
  obtain ⟨d,dp,h,aq,ar⟩ := pairSplit hp bq br rq nq nr
  have mpos := Nat.mul_pos br.1.pos dp
  have bound (x : Nat) (dx : x∈divs d) :
      chi p x+chi p (x*q)+(chi p (x*r)+chi p (x*r*q)) ≤ 1 := by
    have xp := Nat.pos_of_dvd_of_pos ((divMem dp).mp dx) dp
    have qx := Nat.mul_pos xp bq.1.pos
    have rx := Nat.mul_pos xp br.1.pos
    have t0 := adj hp bq xp
    have t1 := adj hp br xp
    have t2 := adj hp bq rx
    have t3 := adj hp br qx
    rw [Nat.mul_right_comm x q r] at t3
    by_cases u : p^2∣x-1
    · have hx : chi p x=1 := if_pos u
      have n : ¬p^2∣x*r*q-1 := by
        rw [Nat.mul_assoc]
        exact fun g => opp ((complement xp (Nat.mul_pos br.1.pos bq.1.pos) g).mp u)
      have hqr : chi p (x*r*q)=0 := if_neg n
      omega
    have hx : chi p x=0 := if_neg u
    by_cases v : p^2∣x*q-1
    · have nn : ¬p^2∣x*r-1 := by
        intro z
        have np : ¬p∣x := by
          intro f
          have e := Nat.dvd_trans (Nat.pow_dvd_pow p (by decide : 1≤2)) v
          rw [Nat.pow_one] at e
          have := Nat.le_of_dvd (by decide)
            ((Nat.dvd_sub_iff_right qx (Nat.dvd_mul_right_of_dvd f q)).mp e)
          have := hp.one_lt
          omega
        have g := Nat.dvd_sub z v
        rw [show x*r-1-(x*q-1)=x*r-x*q by omega,←Nat.mul_sub] at g
        exact neq (((cop hp np).symm.pow_left 2).dvd_of_dvd_mul_left g)
      have hr : chi p (x*r)=0 := if_neg nn
      omega
    have hq : chi p (x*q)=0 := if_neg v
    omega
  rw [good,h,sumPrime bq.1 mpos aq,sumPrime br.1 dp ar,tauPrime bq.1 mpos aq,tauPrime br.1 dp ar]
  have := sumBound _ bound
  omega

theorem third {p q r : Nat} (hp : p.Prime)
    (w : p^2∣2^(p-1)-1) (bq : bad p q) (br : bad p r) (rq : r≠q)
    (nq : ¬q^2∣2^p-1) (nr : ¬r^2∣2^p-1) (opp : ¬p^2∣q*r-1) :
    ∃ s : Nat, bad p s ∧ s≠q ∧ s≠r := by
  obtain ⟨d,dp,h,aq,ar⟩ := pairSplit hp bq br rq nq nr
  rw [←Nat.mul_assoc] at h
  have nd : ¬p^2∣d-1 := fun g => opp ((complement (Nat.mul_pos bq.1.pos br.1.pos)
    dp (m:=p^2) (by rw [←h];exact wieferich hp w)).mpr g)
  have du : d∣2^p-1 := by rw [h];exact Nat.dvd_mul_left _ _
  obtain ⟨s,ps,sd,sm,no⟩ := seek dp du nd
  exact ⟨s,⟨ps,sm,no⟩,fun e => aq (Nat.dvd_mul_left_of_dvd (e ▸ sd) _),
    fun e => ar (e ▸ sd)⟩

theorem trial (p b : Nat) (lp : 1<p) (up : p<b*b)
    (test : ∀ i : Fin b, i.val∣p → i.val=1 ∨ i.val=p) : p.Prime := by
  refine ⟨lp,?_⟩
  intro u d
  by_cases sm : u<b
  · exact test ⟨u,sm⟩ d
  obtain ⟨v,ev⟩ := d
  have lv : v<b := by
    by_cases g : b≤v
    · have := Nat.mul_le_mul (show b≤u by omega) g
      omega
    omega
  rcases test ⟨v,lv⟩ (by rw [ev];exact Nat.dvd_mul_left _ _) with z|z
  · change v=1 at z
    rw [z,Nat.mul_one] at ev
    exact .inr ev.symm
  · change v=p at z
    rw [z] at ev
    exact .inl (Nat.eq_of_mul_eq_mul_right (show 0<p by omega) (by rw [Nat.one_mul];exact ev.symm))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem trialQ : Nat.Prime 43721 := trial _ 210 (by decide) (by decide) (by decide)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem trialR : Nat.Prime 111487 := trial _ 334 (by decide) (by decide) (by decide)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem trialM : Nat.Prime 35111 := trial _ 188 (by decide) (by decide) (by decide)
theorem trialP : Nat.Prime 1093 := trial _ 34 (by decide) (by decide) (by decide)
theorem trialW : Nat.Prime 3511 := trial _ 60 (by decide) (by decide) (by decide)
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

theorem example1093 : 4*good 1093 (2^1093-1) ≤ tau (2^1093-1) := by
  have bq : bad 1093 43721 := ⟨trialQ,by decide,by decide⟩
  have br : bad 1093 111487 := ⟨trialR,by decide,by decide⟩
  exact incompatible trialP bq br (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem example3511 : 2*good 3511 (2^3511-1) ≤ tau (2^3511-1) := by
  have bq : bad 3511 35111 := ⟨trialM,by decide,by decide⟩
  have h := (criterion trialW (by decide) (by decide)).mp ⟨35111,bq⟩
  omega


theorem third1093 : ∃ s : Nat, bad 1093 s ∧ s≠43721 ∧ s≠111487 := by
  have bq : bad 1093 43721 := ⟨trialQ,by decide,by decide⟩
  have br : bad 1093 111487 := ⟨trialR,by decide,by decide⟩
  exact third trialP (by decide) bq br (by decide) (by decide) (by decide) (by decide)

end Witness46

#print axioms Witness46.incompatible
#print axioms Witness46.third
#print axioms Witness46.example1093
#print axioms Witness46.third1093
#print axioms Witness46.example3511
