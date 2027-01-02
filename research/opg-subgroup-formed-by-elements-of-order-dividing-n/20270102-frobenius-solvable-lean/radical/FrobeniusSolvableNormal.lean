import FrobeniusElementary
import Mathlib.GroupTheory.GroupAction.ConjAct

namespace FrobeniusSolvableNormal

open FrobeniusElementary

theorem exists_elementary_characteristic (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] :
    ∃ (A : Subgroup G) (p k : ℕ), A.Characteristic ∧ A≠⊥ ∧ p.Prime ∧ Nat.card A=p^k ∧
      ∀ a : A, a^p=1 := by
  classical
  let ex := Group.IsSolvable.solvable (G:=G)
  let j := Nat.find ex
  have hj : derivedSeries G j=⊥ := Nat.find_spec ex
  have jpos : 0<j := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,derivedSeries_zero] at hj
    exact top_ne_bot hj
  let k := j-1
  have hk : k+1=j := by omega
  let D := derivedSeries G k
  have dn : D.Normal := derivedSeries_normal G _
  letI : D.Normal := dn
  have hD : D≠⊥ := by
    intro hh
    have minimal := Nat.find_min' ex hh
    omega
  have cD : ⁅D,D⁆=⊥ := by
    change derivedSeries G (k+1)=⊥
    rw [hk]; exact hj
  have comm {a b : G} (ha : a∈D) (hb : b∈D) : Commute a b := by
    have e := Subgroup.commutator_mem_commutator ha hb
    rw [cD] at e
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp e)
  have hDcard : 1<Nat.card D :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot D).mpr hD)
  let p := (Nat.card D).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : Nat.card D ≠ 1)
  letI : Fact p.Prime := ⟨pp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=D) p (Nat.minFac_dvd (Nat.card D))
  let A : Subgroup G :=
    { carrier := {a | a∈D ∧ a^p=1}
      one_mem' := ⟨D.one_mem,one_pow _⟩
      mul_mem' := fun ha hb => ⟨D.mul_mem ha.1 hb.1,by
        rw [(comm ha.1 hb.1).mul_pow,ha.2,hb.2,mul_one]⟩
      inv_mem' := fun ha => ⟨D.inv_mem ha.1, by rw [inv_pow,ha.2,inv_one]⟩ }
  have An : A.Characteristic := Subgroup.characteristic_iff_le_comap.mpr
    fun e x hx => by
      change e x ∈ D ∧ (e x)^p=1
      have eD : D ≤ D.comap e.toMonoidHom := Subgroup.characteristic_iff_le_comap.mp
        (inferInstance : D.Characteristic) e
      refine ⟨eD hx.1,?_⟩
      change (e.toMonoidHom x)^p=1
      rw [← map_pow,hx.2,map_one]
  have hzp : z^p=1 := by rw [← hz,pow_orderOf_eq_one]
  have hz' : (z:G)∈A := ⟨z.2, congrArg Subtype.val hzp⟩
  have Anz : A≠⊥ := by
    intro ha
    rw [ha] at hz'
    have zz : z=1 := Subtype.ext (Subgroup.mem_bot.mp hz')
    exact pp.ne_one (by rw [← hz,zz,orderOf_one])
  have hexp (a : A) : a^p=1 := Subtype.ext a.2.2
  have pg : IsPGroup p A := fun g => ⟨1,by simpa using hexp g⟩
  obtain ⟨m,hm⟩ := pg.exists_card_eq
  exact ⟨A,p,m,An,Anz,pp,hm,hexp⟩


private theorem transfer_eq {G W : Type} [Group G] [Finite G] [Group W] [Finite W]
    (e : G ≃* W) : Equality G → Equality W := by
  intro eq n hn hd hc
  let R : roots G n ≃ roots W n :=
    { toFun := fun x => ⟨e x,by
        change (e.toMonoidHom (x:G))^n=1
        have hx : (x:G)^n=1 := x.2
        rw [← map_pow,hx,map_one]⟩
      invFun := fun x => ⟨e.symm x,by
        change (e.symm.toMonoidHom (x:W))^n=1
        have hx : (x:W)^n=1 := x.2
        rw [← map_pow,hx,map_one]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply _) }
  have hdiv : n∣Nat.card G := by rw [Nat.card_congr e.toEquiv]; exact hd
  have hcount : (roots G n).ncard=n := (Nat.card_congr R).trans hc
  obtain ⟨H,hH⟩ := eq n hn hdiv hcount
  exact ⟨e.mapSubgroup H,(H.card_mapSubgroup e).trans hH⟩

/-- The Frobenius equality property lifts through any solvable normal subgroup,
    conditional only on the general classical lower-count theorem. -/
theorem of_solvable_normal
    (lower : ∀ (G : Type) [Group G] [Finite G], Lower G)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (qeq : Equality (G ⧸ N)) : Equality G := by
  have all : ∀ k : ℕ, ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G)
      [N.Normal] [Group.IsSolvable N], Nat.card N=k → Equality (G ⧸ N) → Equality G := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W _ _ N hnormal _ hN hquot
      by_cases hb : N=⊥
      · exact transfer_eq ((QuotientGroup.quotientMulEquivOfEq hb).trans QuotientGroup.quotientBot)
          hquot
      · letI : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hb
        obtain ⟨D,p,t,Dchar,Dnz,pp,Dcard,Dexp⟩ := exists_elementary_characteristic N
        letI : D.Characteristic := Dchar
        let A := D.map N.subtype
        letI : A.Normal := inferInstanceAs (D.map N.subtype).Normal
        have A_sub : A≤N := Subgroup.map_subtype_le D
        let F := QuotientGroup.mk' A
        let Q := N.map F
        letI : Q.Normal := hnormal.map F (QuotientGroup.mk'_surjective A)
        let P := F.subgroupMap N
        have ps : Function.Surjective P := F.subgroupMap_surjective N
        letI : Group.IsSolvable Q := Group.isSolvable_of_surjective ps
        have hker : P.ker=D := by
          rw [N.ker_subgroupMap F,QuotientGroup.ker_mk']
          change (D.map N.subtype).subgroupOf N = D
          exact Subgroup.comap_map_eq_self_of_injective N.subtype_injective D
        have iCard : Nat.card Q = Nat.card (N ⧸ D) :=
          (Nat.card_congr (((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective P ps)).toEquiv)).symm
        have ho : Nat.card Q < k := by
          have hD1 := (D.one_lt_card_iff_ne_bot).mpr Dnz
          have m := Nat.mul_lt_mul_of_pos_left hD1 (Nat.card_pos (α:=N ⧸ D))
          rw [mul_one,← D.card_eq_card_quotient_mul_card_subgroup,hN,← iCard] at m
          exact m
        have Qeq : Equality ((W ⧸ A) ⧸ Q) :=
          transfer_eq (QuotientGroup.quotientQuotientEquivQuotient A N A_sub).symm hquot
        have rest := ih _ ho (W ⧸ A) Q rfl Qeq
        have ak : Nat.card A = p^t := (N.card_subtype D).trans Dcard
        have ae (z : A) : z^p=1 := by
          have zmem := z.2
          obtain ⟨x,hx,he⟩ := zmem
          apply Subtype.ext
          change (z:W)^p=1
          rw [← he,← map_pow]
          exact congrArg N.subtype (congrArg Subtype.val (Dexp ⟨x,hx⟩))
        exact lift_elementary A pp ak ae (lower _) rest
  exact all (Nat.card N) G N rfl qeq

#print axioms exists_elementary_characteristic
#print axioms of_solvable_normal

end FrobeniusSolvableNormal
