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

private def na (n a b : Nat) : Nat := (a+b)%n
private def nm (n a b : Nat) : Nat := (a*b)%n
private def ns (n a b : Nat) : Nat := (a+n-b%n)%n
private def np (n a k : Nat) : Nat := (a^k)%n
private def ne (n a b : Nat) : Prop := a%n=b%n
private instance (n a b : Nat) : Decidable (ne n a b) := inferInstanceAs (Decidable (a%n=b%n))

private theorem cast_na (n a b : Nat) : ((na n a b : Nat) : ZMod n) = (a:ZMod n)+b := by
  simp [na, ZMod.natCast_mod]
private theorem cast_nm (n a b : Nat) : ((nm n a b : Nat) : ZMod n) = (a:ZMod n)*b := by
  simp [nm, ZMod.natCast_mod]
private theorem cast_ns (n a b : Nat) (hn : 0<n) : ((ns n a b : Nat) : ZMod n) = (a:ZMod n)-b := by
  have h : b%n ≤ a+n := by have := Nat.mod_lt b hn; omega
  rw [ns,ZMod.natCast_mod,Nat.cast_sub h,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_mod]
private theorem cast_np (n a k : Nat) : ((np n a k : Nat) : ZMod n) = (a:ZMod n)^k := by
  simp [np,ZMod.natCast_mod]
private theorem cast_ne (n a b : Nat) : ne n a b ↔ (a:ZMod n) = b := by
  constructor
  · intro h
    rw [← ZMod.natCast_mod a n,← ZMod.natCast_mod b n,h]
  · intro h
    simpa only [ne,ZMod.val_natCast] using congrArg ZMod.val h

private def natDouble (n a : Nat) (P : JT Nat) : JT Nat :=
  let d := nm n 2 P.Y
  let m := na n (nm n 3 (np n P.X 2)) (nm n a (np n P.Z 4))
  let X := ns n (np n m 2) (nm n (nm n 2 P.X) (np n d 2))
  ⟨X, ns n (nm n m (ns n (nm n P.X (np n d 2)) X)) (nm n P.Y (np n d 3)), nm n P.Z d⟩
private def natPair (n : Nat) (P Q : JT Nat) : JT Nat :=
  let U₁ := nm n P.X (np n Q.Z 2)
  let U₂ := nm n Q.X (np n P.Z 2)
  let S₁ := nm n P.Y (np n Q.Z 3)
  let S₂ := nm n Q.Y (np n P.Z 3)
  let d := ns n U₁ U₂
  let m := ns n S₁ S₂
  let X := ns n (np n m 2) (nm n (na n U₁ U₂) (np n d 2))
  ⟨X,ns n (nm n m (ns n (nm n U₁ (np n d 2)) X)) (nm n S₁ (np n d 3)),nm n (nm n P.Z Q.Z) d⟩
private def castJT (n : Nat) (P : JT Nat) : JT (ZMod n) := ⟨P.X,P.Y,P.Z⟩
private def castJF (n : Nat) : JF Nat → JF (ZMod n) := Option.map (castJT n)
private def castRes (n : Nat) : Option (JF Nat) → Option (JF (ZMod n)) := Option.map (castJF n)
private theorem cast_double (n a : Nat) (hn : 0<n) (P : JT Nat) :
    castJT n (natDouble n a P) = jDouble (a:ZMod n) (castJT n P) := by
  simp [castJT,natDouble,jDouble,cast_na,cast_nm,cast_ns _ _ _ hn,cast_np]
private theorem cast_pair (n : Nat) (hn : 0<n) (P Q : JT Nat) :
    castJT n (natPair n P Q) = jPair (castJT n P) (castJT n Q) := by
  simp [castJT,natPair,jPair,cast_na,cast_nm,cast_ns _ _ _ hn,cast_np]

private def castPair (n : Nat) : JF Nat × Nat → JF (ZMod n) × ZMod n := fun (P,g) => (castJF n P, g)
private def castRaw (n : Nat) := Option.map (castPair n)
private def rawNGuard (_n : Nat) (P : JT Nat) : Option (JF Nat × Nat) := some (some P,P.Z)
private def rawNAdd (n a : Nat) : JF Nat → JF Nat → Option (JF Nat × Nat)
  | none, p => some (p,1)
  | p, none => some (p,1)
  | some P, some Q =>
    let U₁ := nm n P.X (np n Q.Z 2)
    let U₂ := nm n Q.X (np n P.Z 2)
    let S₁ := nm n P.Y (np n Q.Z 3)
    let S₂ := nm n Q.Y (np n P.Z 3)
    if ne n U₁ U₂ then
      if ne n S₁ (ns n 0 S₂) then some (none,1)
      else if ne n S₁ S₂ then rawNGuard n (natDouble n a P)
      else none
    else rawNGuard n (natPair n P Q)
private theorem cast_rawGuard (n : Nat) (P : JT Nat) :
    castRaw n (rawNGuard n P) = rawGuard (castJT n P) := rfl
private theorem cast_rawAdd (n a : Nat) (hn : 0<n) (P Q : JF Nat) :
    castRaw n (rawNAdd n a P Q) = rawAdd (a:ZMod n) (castJF n P) (castJF n Q) := by
  cases P with
  | none => simp [rawNAdd,rawAdd,castRaw,castPair,castJF]
  | some P =>
    cases Q with
    | none => simp [rawNAdd,rawAdd,castRaw,castPair,castJF]
    | some Q =>
      simp only [rawNAdd,cast_ne,cast_nm,cast_np,cast_ns _ _ _ hn,Nat.cast_zero,zero_sub]
      change _ = rawAdd (a:ZMod n) (some (castJT n P)) (some (castJT n Q))
      simp only [rawAdd,castJT]
      split
      · rename_i hxy
        split
        · rename_i hneg
          simp [castRaw,castPair,castJF,hxy,hneg]
        · rename_i hneg
          split
          · rename_i heq
            rw [cast_rawGuard,cast_double n a hn]
            have hn' : (Q.Y : ZMod n)*P.Z^3 ≠ -((Q.Y:ZMod n)*P.Z^3) := fun hh => hneg (heq.trans hh)
            simp [castJT,hxy,heq,hn']
          · rename_i heq
            simp [castRaw,hxy,hneg,heq]
      · rename_i hxy
        rw [cast_rawGuard,cast_pair n hn]
        simp [castJT,hxy]

private def rawNAppend (n a : Nat) (P : JF Nat) (b : Bool) : Option (JF Nat × Nat) → Option (JF Nat × Nat)
  | none => none
  | some (Q,g) =>
    match rawNAdd n a Q Q with
    | none => none
    | some (D,d) =>
      if b then
        match rawNAdd n a D P with
        | none => none
        | some (R,r) => some (R,nm n (nm n g d) r)
      else some (D,nm n g d)
private def rawNMul (n a : Nat) (P : JF Nat) (k : Nat) : Option (JF Nat × Nat) :=
  Nat.binaryRec (motive := fun _ => Option (JF Nat × Nat)) (some (none,1%n)) (fun b _ T => rawNAppend n a P b T) k
private theorem rawNMul_bit (n a : Nat) (P : JF Nat) (b : Bool) (k : Nat) :
    rawNMul n a P (k.bit b) = rawNAppend n a P b (rawNMul n a P k) :=
  Nat.binaryRec_eq b k (Or.inl (by simp [rawNAppend,rawNAdd,nm]))
private theorem cast_rawAppend (n a : Nat) (hn : 0<n) (P : JF Nat) (b : Bool) (T : Option (JF Nat × Nat)) :
    castRaw n (rawNAppend n a P b T) = rawAppend (a:ZMod n) (castJF n P) b (castRaw n T) := by
  cases T with
  | none => rfl
  | some Qg =>
    rcases Qg with ⟨Q,g⟩
    cases hd : rawNAdd n a Q Q with
    | none =>
      have hh : rawAdd (a:ZMod n) (castJF n Q) (castJF n Q) = none := by
        simpa [hd,castRaw] using (cast_rawAdd n a hn Q Q).symm
      simp [rawNAppend,rawAppend,castRaw,castPair,hd,hh]
    | some Dd =>
      rcases Dd with ⟨D,d⟩
      have hh : rawAdd (a:ZMod n) (castJF n Q) (castJF n Q) = some (castJF n D,(d:ZMod n)) := by
        simpa [hd,castRaw,castPair] using (cast_rawAdd n a hn Q Q).symm
      cases b
      · simp [rawNAppend,rawAppend,castRaw,castPair,hd,hh,cast_nm]
      · cases hr : rawNAdd n a D P with
        | none =>
          have ht : rawAdd (a:ZMod n) (castJF n D) (castJF n P) = none := by
            simpa [hr,castRaw] using (cast_rawAdd n a hn D P).symm
          simp [rawNAppend,rawAppend,castRaw,castPair,hd,hh,hr,ht]
        | some Rr =>
          rcases Rr with ⟨R,r⟩
          have ht : rawAdd (a:ZMod n) (castJF n D) (castJF n P) = some (castJF n R,(r:ZMod n)) := by
            simpa [hr,castRaw,castPair] using (cast_rawAdd n a hn D P).symm
          simp [rawNAppend,rawAppend,castRaw,castPair,hd,hh,hr,ht,cast_nm]

private theorem cast_rawMul (n a : Nat) (hn : 0<n) (P : JF Nat) (k : Nat) :
    castRaw n (rawNMul n a P k) = rawMul (a:ZMod n) (castJF n P) k := by
  induction k using Nat.binaryRec with
  | zero => simp [rawNMul,rawMul,castRaw,castPair,castJF,ZMod.natCast_mod]
  | bit b k ih => rw [rawNMul_bit,cast_rawAppend n a hn,ih,rawMul_bit]
private def rawNPass (n s q a x y : Nat) : Bool :=
  match rawNMul n a (some ⟨x,y,1⟩) s with
  | some (some Q,g) =>
    match rawNMul n a (some Q) q with
    | some (none,h) => decide (Nat.Coprime (g%n) n ∧ Nat.Coprime (h%n) n)
    | _ => false
  | _ => false
private theorem rawNPass_sound (n s q a x y : Nat) (hn : 1<n) (hq : Nat.Prime q)
    (hsz : 4*n < (q-1)^2) (hy : Nat.Coprime ((2*(y:ZMod n)).val) n)
    (h : rawNPass n s q a x y = true) : Nat.Prime n := by
  have : NeZero n := ⟨by omega⟩
  have hp : 0<n := by omega
  unfold rawNPass at h
  split at h
  next Q g hs =>
    split at h
    next hval hm =>
      have hc := of_decide_eq_true h
      have hs' := cast_rawMul n a hp (some ⟨x,y,1⟩) s
      rw [hs] at hs'
      have hm' := cast_rawMul n a hp (some Q) q
      rw [hm] at hm'
      have hs'' : rawMul (a:ZMod n) (some ⟨x,y,1⟩) s = some (some (castJT n Q), (g:ZMod n)) := by
        simpa [castRaw,castPair,castJF,castJT] using hs'.symm
      have hm'' : rawMul (a:ZMod n) (some (castJT n Q)) q = some (none, (hval:ZMod n)) := by
        simpa [castRaw,castPair,castJF] using hm'.symm
      exact checkPrimeJ hn hq hsz hy
        (rawMul_sound _ _ _ hs'' (val_coprime_unit _ (by simpa [ZMod.val_natCast] using hc.1)))
        (rawMul_sound _ _ _ hm'' (val_coprime_unit _ (by simpa [ZMod.val_natCast] using hc.2)))
    all_goals contradiction
  all_goals contradiction
#print axioms cast_rawMul
#print axioms rawNPass_sound

set_option maxRecDepth 60000
set_option maxHeartbeats 2500000
private abbrev pn : Nat := 709258872332972754025491029172302776797756480255228876067510804028371365357677732841307738602943422331745705215518026186772639556002091211253064231316818769457312463437749289253032293280472231255578150484031825900457943971439579686282977932658142780639173278210796761377435839404380733447060632889186006090058205387645248837036695301941711060017027877056622087059939152083129883828603
private abbrev ps : Nat := 437791307153
private abbrev pq : Nat := 1620084411783671709640843228523159695433863529989753213576437145544272952156640175501113346116013857662083694579205568639018653593850910363996503351368175423131418239190031013240191058098654756961656686084042060466885657504217948774149675650487940631524755505510737515274449916907271698119882286077921922500027686220570618889452185216995969372827184897417710168363542854653
private abbrev pa : Nat := 709258872332972754025491029172302776797756480255228876067510804028371365357677732841307738602943422331745705215518026186772639556002091211253064231316818769457312463437749289253032293280472231255578150484031825900457943971439579686282977932658142780639173278210796761377435839404380733447060632889186006090058205387645248837036695301941711060017027877056622086994937440101072788660603
private abbrev px : Nat := 573289392885653532906812220086260756975572364419498035469706211145201805024835196297563322292460146057487034570605648320263977074750366286263257242651723403590773390967319995459273752452096935472889654345206584112240505647925253784690915106680184317201095783584951321641575412134355525667876738180776110250324871505329703825185552839181854197618014530861671381726664593409827852265436
private abbrev py : Nat := 336687997933801271201951082074449228199602397482785419718795713750374373348953831840853199949844099818337295030381461820017851532618625829418615257036287773388249635832936298383502176030451283526058553002520067804340223022982438370331715619527707411517571356952517136485848081270096557438335918101839072314184780112467458158574925945549980058346184612145698367916432716834667250392755
private theorem pilot_raw : rawNPass pn ps pq pa px py = true := by decide +kernel
private theorem pilot_edge (hq : Nat.Prime pq) : Nat.Prime pn := by
  exact rawNPass_sound pn ps pq pa px py (by decide) hq (by decide +kernel) (by decide +kernel) pilot_raw
#print axioms pilot_raw
#print axioms pilot_edge
end Fib67Check
