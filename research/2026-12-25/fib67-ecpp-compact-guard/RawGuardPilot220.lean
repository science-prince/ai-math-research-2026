import FibECPP.Core

namespace Fib67Check

/-- A failed exceptional case still fails. A regular finite output records its projective denominator
rather than computing a gcd at every scalar-multiplication step. Identity and infinity have factor 1. -/
private def rawGuard {N : Nat} (P : JT (ZMod N)) : Option (JF (ZMod N) × ZMod N) :=
  some (some P,P.Z)
private def rawAdd {N : Nat} (a : ZMod N) : JF (ZMod N) → JF (ZMod N) → Option (JF (ZMod N) × ZMod N)
  | none, p => some (p,1)
  | p, none => some (p,1)
  | some P, some Q =>
    let U₁ := P.X*Q.Z^2
    let U₂ := Q.X*P.Z^2
    let S₁ := P.Y*Q.Z^3
    let S₂ := Q.Y*P.Z^3
    if U₁ = U₂ then
      if S₁ = -S₂ then some (none,1)
      else if S₁ = S₂ then rawGuard (jDouble a P)
      else none
    else rawGuard (jPair P Q)

private theorem unit_val_coprime {N : Nat} [NeZero N] {u : ZMod N} (hu : IsUnit u) : Nat.Coprime u.val N := by
  exact (ZMod.isUnit_iff_coprime u.val N).mp (by simpa only [ZMod.natCast_zmod_val] using hu)
private theorem rawGuard_sound {N : Nat} [NeZero N] (P : JT (ZMod N)) {R : JF (ZMod N)} {g : ZMod N}
    (h : rawGuard P = some (R,g)) (hg : IsUnit g) : jGuard P = some R := by
  cases h
  simp [jGuard,unit_val_coprime hg]
private theorem rawAdd_sound {N : Nat} [NeZero N] (a : ZMod N) (P Q : JF (ZMod N))
    {R : JF (ZMod N)} {g : ZMod N} (h : rawAdd a P Q = some (R,g)) (hg : IsUnit g) : jAdd a P Q = some R := by
  cases P with
  | none => cases h; rfl
  | some P =>
    cases Q with
    | none => cases h; rfl
    | some Q =>
      by_cases hxy : P.X*Q.Z^2 = Q.X*P.Z^2
      · by_cases hneg : P.Y*Q.Z^3 = -(Q.Y*P.Z^3)
        · simp [rawAdd,hxy,hneg] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [jAdd,hxy,hneg]
        · by_cases heq : P.Y*Q.Z^3 = Q.Y*P.Z^3
          · have hn' : Q.Y*P.Z^3 ≠ -(Q.Y*P.Z^3) := fun hh => hneg (heq.trans hh)
            simp only [rawAdd,hxy,if_true,heq,hn',if_false] at h
            simpa only [jAdd,hxy,if_true,heq,hn',if_false] using rawGuard_sound _ h hg
          · simp [rawAdd,hxy,hneg,heq] at h
      · simp only [rawAdd,hxy,if_false] at h
        simpa only [jAdd,hxy,if_false] using rawGuard_sound _ h hg

private def rawAppend {N : Nat} (a : ZMod N) (P : JF (ZMod N)) (b : Bool) :
    Option (JF (ZMod N) × ZMod N) → Option (JF (ZMod N) × ZMod N)
  | none => none
  | some (Q,g) =>
    match rawAdd a Q Q with
    | none => none
    | some (D,d) =>
      if b then
        match rawAdd a D P with
        | none => none
        | some (R,r) => some (R,g*d*r)
      else some (D,g*d)
private def rawMul {N : Nat} (a : ZMod N) (P : JF (ZMod N)) (k : Nat) : Option (JF (ZMod N) × ZMod N) :=
  Nat.binaryRec (motive := fun _ => Option (JF (ZMod N) × ZMod N)) (some (none,1)) (fun b _ T => rawAppend a P b T) k
private theorem rawMul_bit {N : Nat} (a : ZMod N) (P : JF (ZMod N)) (b : Bool) (k : Nat) :
    rawMul a P (k.bit b) = rawAppend a P b (rawMul a P k) := Nat.binaryRec_eq b k (Or.inl (by simp [rawAppend,rawAdd]))
private theorem rawMul_sound {N : Nat} [NeZero N] (a : ZMod N) (P : JF (ZMod N)) (k : Nat) :
    ∀ {R : JF (ZMod N)} {g : ZMod N}, rawMul a P k = some (R,g) → IsUnit g → jMul a P k = some R := by
  induction k using Nat.binaryRec with
  | zero =>
    intro R g h hg
    change some (none,1) = some (R,g) at h
    cases h; rfl
  | bit b k ih =>
    intro R g h hg
    rw [rawMul_bit] at h
    cases hr : rawMul a P k with
    | none => simp [rawAppend,hr] at h
    | some Qg =>
      rcases Qg with ⟨Q,v⟩
      simp only [rawAppend,hr] at h
      cases hd : rawAdd a Q Q with
      | none => simp [hd] at h
      | some Dd =>
        rcases Dd with ⟨D,d⟩
        simp only [hd] at h
        cases b with
        | false =>
          simp only [Bool.false_eq_true,if_false,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨hv,hu⟩ := IsUnit.mul_iff.mp hg
          rw [jMul_bit,ih hr hv]
          simp [jAppendBit,rawAdd_sound a Q Q hd hu]
        | true =>
          simp only [if_true] at h
          cases hf : rawAdd a D P with
          | none => simp [hf] at h
          | some Rr =>
            rcases Rr with ⟨T,t⟩
            simp only [hf,Option.some.injEq,Prod.mk.injEq] at h
            obtain ⟨rfl,rfl⟩ := h
            obtain ⟨hvd,ht⟩ := IsUnit.mul_iff.mp hg
            obtain ⟨hv,hu⟩ := IsUnit.mul_iff.mp hvd
            rw [jMul_bit,ih hr hv]
            simp [jAppendBit,rawAdd_sound a Q Q hd hu,rawAdd_sound a D P hf ht]

/-- All arithmetic computed from the four input certificate integers. It is legitimate to use
kernel reduction on this Boolean predicate, with no untrusted solver result assumed. -/
private def rawPass {N : Nat} (s q : Nat) (a x y : ZMod N) : Bool :=
  match rawMul a (some ⟨x,y,1⟩) s with
  | some (some Q,g) =>
    match rawMul a (some Q) q with
    | some (none,h) => decide (Nat.Coprime g.val N ∧ Nat.Coprime h.val N)
    | _ => false
  | _ => false
private theorem val_coprime_unit {N : Nat} [NeZero N] (u : ZMod N) (hu : Nat.Coprime u.val N) : IsUnit u := by
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime u.val N).mpr hu
private theorem rawPass_sound {N q s : Nat} [NeZero N] (hN : 1 < N) (hq : Nat.Prime q)
    (hsz : 4*N < (q-1)^2) {a x y : ZMod N} (hy : Nat.Coprime (2*y : ZMod N).val N)
    (h : rawPass s q a x y = true) : Nat.Prime N := by
  unfold rawPass at h
  split at h
  next Q g hs =>
    split at h
    next hval hm =>
      have hc := of_decide_eq_true h
      exact checkPrimeJ hN hq hsz hy
        (rawMul_sound a _ s hs (val_coprime_unit _ hc.1))
        (rawMul_sound a _ q hm (val_coprime_unit _ hc.2))
    all_goals contradiction
  all_goals contradiction

#print axioms rawMul_sound
#print axioms rawPass_sound

set_option maxRecDepth 60000
set_option maxHeartbeats 2500000
private abbrev pn : Nat := 709258872332972754025491029172302776797756480255228876067510804028371365357677732841307738602943422331745705215518026186772639556002091211253064231316818769457312463437749289253032293280472231255578150484031825900457943971439579686282977932658142780639173278210796761377435839404380733447060632889186006090058205387645248837036695301941711060017027877056622087059939152083129883828603
private abbrev ps : Nat := 437791307153
private abbrev pq : Nat := 1620084411783671709640843228523159695433863529989753213576437145544272952156640175501113346116013857662083694579205568639018653593850910363996503351368175423131418239190031013240191058098654756961656686084042060466885657504217948774149675650487940631524755505510737515274449916907271698119882286077921922500027686220570618889452185216995969372827184897417710168363542854653
private abbrev pa : ZMod pn := 709258872332972754025491029172302776797756480255228876067510804028371365357677732841307738602943422331745705215518026186772639556002091211253064231316818769457312463437749289253032293280472231255578150484031825900457943971439579686282977932658142780639173278210796761377435839404380733447060632889186006090058205387645248837036695301941711060017027877056622086994937440101072788660603
private abbrev px : ZMod pn := 573289392885653532906812220086260756975572364419498035469706211145201805024835196297563322292460146057487034570605648320263977074750366286263257242651723403590773390967319995459273752452096935472889654345206584112240505647925253784690915106680184317201095783584951321641575412134355525667876738180776110250324871505329703825185552839181854197618014530861671381726664593409827852265436
private abbrev py : ZMod pn := 336687997933801271201951082074449228199602397482785419718795713750374373348953831840853199949844099818337295030381461820017851532618625829418615257036287773388249635832936298383502176030451283526058553002520067804340223022982438370331715619527707411517571356952517136485848081270096557438335918101839072314184780112467458158574925945549980058346184612145698367916432716834667250392755
private theorem pilot_raw : rawPass ps pq pa px py = true := by decide +kernel
private theorem pilot_edge (hq : Nat.Prime pq) : Nat.Prime pn := by
  have : NeZero pn := ⟨by decide⟩
  exact rawPass_sound (by decide) hq (by decide +kernel) (by decide +kernel) pilot_raw
#print axioms pilot_raw
#print axioms pilot_edge
end Fib67Check
