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
private abbrev pn : Nat := 16529268671737552893499313166467453937728986689492369905796271815418624268657631669159470667932253167435918211071518362906215129893667733423788729678690415347918084476672242482171796404427117136956809750401699816417103339099242628352567515008596088535967813805596856602560224300134194913821325224120938880568446327928326860218748028076188009389133771587250287429029142230206351529854680201105599393387810932074603686630413231603741240913340211661169839873407722847281705647681058537096651866281079688585587896258160700503724158764337904735692166321997634159854599443969262741952814644492538793903763660637307099546744561632992722890604765843792946808293351893238111319927251986150366583749484176742016286520704946234346016304638650806642746114267643427953204199280762312395498375396049884955696696188757582313791903058124115541005296459275730467054383940937209716040715744818322299222342830306258974604489605761045870365649345536121461279252976477582241188215597560881133162658988057124986808833290957100588494889457382477443511680695390476333459239698717859694257250496892973981856576133730400258020795797256013846037922774133185231990253136745608752586096660208881666577296894074583734695877516808713617341293923609951403131167499762584502647901906941717323683
private abbrev ps : Nat := 37490120248
private abbrev pq : Nat := 440896656569655740345047963594023144402078384325708495812245062271922544532288523620407638334344058128343995571158680240523701451043362186224928260963373993708244573157610280764223928194937304671533678522804075920847746305666707509797889486049110965656772886368920152377960553617859255094201617939844887972802277257937880706974360518092409437532241323294095597775985619191454120989051467315144243316160060028266348563844521910580702518138805294908261876359925695357073628975495371878612275457780219830080388603670095662364922664900434670264708891205198306672942614989749145227996779630188898985037036753900013779084760049313585303775623018513159641132743997626131098340945448927500539824687595799626346005991586403982841496286494063762216135147488369145681998380175227681385627551740613193053567269874871431752797101832279271797590473328321811876087293608492212096579061470826908520574601304839155530305534159823325560097791849117015276979679322042695882353636350400297642902361645745661641893017148064218122301629814070055753581920296569751239886341276380014390238381109563688661010842103236922500196462595596995964780338093276423069580319971143702859742225016587624748406869613388279004234596986024765729838628367143152588523534889440967756471570229
private abbrev pa : Nat := 10949626145928028740400234124648824370945478545986472464674845142934147780113343896980091561924550446565777425829651632415605993423821005404889582864467727498513033310059075044905000597324945271834908928991416996648650010823331337754294305520544861769031166527813199202623598700621495601497413295332807717560722004045845542770975351922280798070062737633973827072117525780194213687860936845059765279744898698898383270534848582650863511454875679351536038759462114024412040742947913180979649694222253138424095843780984645533993358401082009658427571338296340970518006487065688038280827244861555288737926133788377858204481965035134815117794541480523798625339272963105266511158807891588950555948309244207609059350017220093934040353298338543618265031981240778789424785829898558516860592258720701013883496179858686592549573616502279409133640780264998380971083450882750250745625373600023970316683834143163046536316971400363774410338875260562857251982838098248369316601604859965828337934284284378174117023108860856041900648273317528685261038641289586613087163566691248319920795711185797375351990502313551816870226960223062983757172236501758552845233452031933390302537191820050097953700172271261974234858182781963544222854539958410350805538103845203740499777880596114937031
private abbrev px : Nat := 5362086989308108213794554839096892743819266042815276885741415643764893696887245908028408962982299693082313949973748289360838181815875323008421975747141272379065508032591450600666776100151104334132790927876809010212277621806292599686240607876757542925860315042441245706491441381362030191205466895472854933826934833727702945988677257733079445125904922298318853328968140310048260274109465181036391848983708701080621506474499247235911893019950739201963144042925578179950439353686852641443431096188603852253990806488459396253015813512581416564533453487760132469240322350791313239152193138744180707400362974993915088644076895376825722687665617195806829420672416362183504864126764198134411989554267504162066871208609747385526699687293015886958206500811939947723854850651243176593281794551318953166356020812958733148227515555225061883163954361555200986145837280242822171004323215012800594377731492184770947984613458629368793434920684431553461209307018624177620594185590035289286470274263222971524203294825911230712688664355520356489093041851292117137350399806813267910961359026108582580349315591301742863207542169574840853704512360043658785371632477373637928443897799978688286104359380921315731123218055662828947440966894423991231885944293406401589057132958153965509198
private abbrev py : Nat := 1988296375696762927252470343798362539987459966991596360356853931146634845553721498425131908324949051072064108830139910836033095206016420187876156735499410365389187511223314811154774210889028717108478370763734584850411415926865314384644487081479197588548544641388423610537700535624567689703221169833894732813712417650823845707957052951491769036711215600840595401393877545635719044180192473962505082940593394349232514136746631824032590785071264213308033331521331091786872298160389230512320301467959949920693012222399106122325903599914186203599516044107209846701982165904356125572091616420601176706442353695191207524208965014859552213913174570458230107778449491146626358032336622666091368795956510397262256370219127138810378930930457694178048387781592126802382288113616492512050006640547038892861552930509474832211889069403035362971443367193802849900096019933543613521390186093361771532541564326157918436847959861842408723468227493551357298374346457761096857601439833103547371090398545527768277882400098477124912548290406251218003454769944757886912790471080627660780720390730487869992124913061153197953418025988923692283506196559158050869625176050198322558595201176553459833517723527196698386812720601102237207416927699155610571431028072181797140125424159787720426
private theorem pilot_raw : rawNPass pn ps pq pa px py = true := by decide +kernel
private theorem pilot_edge (hq : Nat.Prime pq) : Nat.Prime pn := by
  exact rawNPass_sound pn ps pq pa px py (by decide) hq (by decide +kernel) (by decide +kernel) pilot_raw
#print axioms pilot_raw
#print axioms pilot_edge
end Fib67Check
