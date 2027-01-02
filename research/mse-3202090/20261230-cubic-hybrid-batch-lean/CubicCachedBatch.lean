
namespace CubicCachedBatch
open CubicExponentLift CubicBatchLift

structure CachedLocal where
  l : Nat
  image : Nat
  patterns : Array Nat

def data7 : CachedLocal := ⟨7,0x5b,#[0x67,0x7f,0x4d,0x7f,0x6f,0x15]⟩

def data5 : CachedLocal := ⟨5,0x13,#[0x13,0x1f,0xb,0x1f]⟩

def data13 : CachedLocal := ⟨13,0xded,#[0x17bb,0x1fff,0x1fc3,0x1fff,0x17bf,0x1aaf,0x1ef3,0x1aaf,0x13db,0x1bef,0x1ef7,0x1fff]⟩

def data11 : CachedLocal := ⟨11,0x667,#[0x56b,0x7ff,0x6ff,0x7ff,0x4a3,0x623,0x7b7,0x7ff,0x5ff,0x6ab]⟩

def data31 : CachedLocal := ⟨31,0x2f9e79f5,#[0x67a7e7e7,0x7fffffff,0x6e54efff,0x7fffffff,0x7c7ed39f,0x478fa72f,0x5dd676ff,0x6fdeeabb,0x747d76ff,0x7cfef27b,0x77275b8f,0x7cfecf9b,0x7ef7f6fb,0x6fdf4f97,0x6e7df3f3,0x57afafaf,0x5f77f7f7,0x6cdfefbf,0x77fed3f7,0x7cffdfdf,0x6705ef6f,0x6fdf7af7,0x7f57eebb,0x7cff7af7,0x7effda73,0x57af1fc7,0x5e74cfdb,0x7cfefafb,0x775f6fd7,0x7cfefffb]⟩

def data41 : CachedLocal := ⟨41,0xde65fe99ed,#[0x199ebff4e67,0x1ffffffffff,0x1367feb35ff,0x1ffffffffff,0x17f68bf67a7,0x1dc21df586b,0x17727ffbb0d,0x1df27dffcff,0x161efe3ff77,0x12eaba7d4af,0x1fff3dfb39b,0x1f7ff7f484b,0x17ebc5bdca3,0x1b5fd6f448b,0x13ff3bfbedb,0x19eabcff33f,0x1993f7fe975,0x1d7ff5f7b7b,0x1afbf63b8af,0x14e7397733b,0x1ffb8cf4d67,0x1fd75ffffff,0x1b6f7e33ebf,0x1dfafdfd7af,0x1f9b3b747b7,0x19e73cf7b7b,0x1f727f7935d,0x1ffffffffff,0x127bcf3ff77,0x16cf9b7f7bf,0x1df7bffb39b,0x1b7af6f6b5b,0x1d8ef73d4e3,0x1f7ff7f6cdb,0x1ff7ba7bddb,0x15efbd7fb7f,0x1ffe44fea75,0x15575575b6b,0x12fef6b90ff,0x12e73a75b6b]⟩

def data61 : CachedLocal := ⟨61,0x19e6edb5eb6dd9e7,#[0x15c1ffabf57fe0eb,0x1fffffffffffffff,0xf37f67abfdfeff5,0x1fffffffffffffff,0x6d1eac7f3b96bfd,0x1cd653fafe5359ff,0x171477fa9fcfbeff,0x1fed5f9fcfd5bfed,0xb9ef74eebe6f7a3,0x1a7f03fafe07f2e1,0x15bf3676b5ded8f7,0x1fbade1ac3daefe1,0x17ea7f4adfc6f6b9,0xfffbbfffeefffb3,0x1e3bef1fbea64bb5,0x1cfa9fbaefcaf9ff,0x17f59fe2e7ecdfff,0x1f9fb37ff66fcfe1,0x37cdefbbffb9fbf,0x1ee3aabaeaae3bed,0x19dff7ebdd5170ef,0x1f3db7ffff6de7ff,0x7fefff2a7fcfefd,0x1bbcb65fd369eef3,0x6cd83efff83e3f5,0x1c9fb33ae66fc9f3,0x1f12ff5a837eefe5,0x1bf9ff7ff7fcfeed,0x3d67f86ef7fffb7,0x1ab04b3ae6906ae1,0x1173fffea57d89eb,0x1befff9acfffbeff,0x1fb7d66affffe7b5,0xf7ffbbfeefff7bf,0x16f0eef792bd4bbd,0x1cf657faff5379ff,0x13a797cafff1d7ff,0x1fdefbfffefbdfed,0xf3f373b9bfadea3,0x1afde3baee3dfae1,0x119fd663f5e6f9f7,0x1bb93e7ff3e4eee1,0x37b1f5a9ff2bff9,0x1bee5fbfefd3bef3,0xe9b2b6fcfbe63f5,0x1c5b7bbaeef6d1ff,0x17d5bfb2b7ccffff,0x1fbd175fd745efe1,0x7cefeeeffd9f6bf,0x1ef36adadab67bed,0x197c57debd7f58ef,0x1fbcf7baef79efff,0x13fdffa2f7faffbd,0xbbff27ff27feeb3,0x167e07ffbe8d8bb5,0x1cadf75ad77da9f3,0x1fb3ff0ad37ac7e5,0x1f5b5b5fd6d6d7ed,0x7f7ffb38f73deb7,0x1eb3ab5ad6ae6be1]⟩


def cached : Nat→CachedLocal
 | 7=>data7 | 5=>data5 | 13=>data13 | 11=>data11
 | 31=>data31 | 41=>data41 | 61=>data61
 | _=>⟨1,1,#[1]⟩

def cachedWheel (a width e l : Nat) : Nat :=
  let pat := (cached l).patterns.getD (e%(l-1)) 0
  let k := repeatCount (width+l) l
  (repeatPow2 l pat k) >>> (a%l)

def cacheGroup (a width e : Nat) : Nat→List Nat→Nat
  | b,[] => b
  | b,l::ls =>
    if b=0 then 0 else cacheGroup a width e (b &&& cachedWheel a width e l) ls

def cacheLift (a width d : Nat) (s : Stage) (ps : List (Nat×Nat)) : List (Nat×Nat) :=
  ps.flatMap (fun p=>
    ((List.range s.factor).map fun j =>
      let e := p.1+d*j
      (e,cacheGroup a width e p.2 s.tests)).filter (fun x=>decide (x.2≠0)))

def cacheRun (a width : Nat) : Nat→List (Nat×Nat)→List Stage→List (Nat×Nat)
  | _,xs,[] => xs
  | d,xs,s::ss => cacheRun a width (d*s.factor) (cacheLift a width d s xs) ss


def cacheBit (a i : Nat) : Bool := decide (a/2^i%2=1)

theorem cache_bit_testBit (a i : Nat) : cacheBit a i=a.testBit i :=
  (Nat.testBit_eq_decide_div_mod_eq (x:=a) (i:=i)).symm

def cacheScalar (v : CachedLocal) (q e : Nat) : Bool :=
  (q%v.l==0) || cacheBit v.image (subtractMod (((q%v.l)^e)%v.l) q v.l)

def cacheOK (v : CachedLocal) : Bool :=
  decide (v.image=cubicMask v.l) && decide (v.patterns.size=v.l-1) &&
  (List.range (v.l-1)).all (fun e =>
    let p := v.patterns.getD e 0
    decide (p<2^v.l) &&
    (List.range v.l).all (fun j=>cacheBit p j == cacheScalar v (1+24*j) e))

theorem table_scalar_equal (v : CachedLocal) (hk : cacheOK v=true) (q e : Nat) :
    cacheScalar v q e=localTest q e v.l := by
  have z : v.image=cubicMask v.l := by
    have e := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).1).1
    exact of_decide_eq_true e
  have r : ((q%v.l)^e)%v.l=powMod q v.l e := by rw [powMod_eq,Nat.pow_mod q e v.l]
  simp only [cacheScalar,localTest,bitPassAt,cache_bit_testBit,z,r]

theorem cache_localTest_mod (q r e l : Nat) (hr : q%l=r%l) :
    localTest q e l=localTest r e l := by
  have w : powMod q l e=powMod r l e := by
    rw [powMod_eq,powMod_eq,Nat.pow_mod q,Nat.pow_mod r,hr]
  simp only [localTest,bitPassAt,subtractMod,w,hr]

theorem cache_localTest_exponent (q e l : Nat) (hl : 1<l)
    (hf : q%l≠0 → q^(l-1)%l=1) :
    localTest q (e%(l-1)) l=localTest q e l := by
  by_cases h : q%l=0
  · simp [localTest,h]
  · have hp : powMod q l (e%(l-1))=powMod q l e := by
      rw [powMod_eq,powMod_eq,reduce_power q l (l-1) e hl (hf h)]
    simp only [localTest,bitPassAt,hp]

theorem prepared_table_row (l e j : Nat) (hv : (cached l).l=l)
    (hk : cacheOK (cached l)=true) (he : e<l-1) (hj : j<l) :
    let p := (cached l).patterns.getD e 0
    p<2^l ∧ p.testBit j=localTest (1+24*j) e l := by
  have row := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hk).2) e
    (List.mem_range.mpr (by simpa only [hv] using he))
  have ⟨a,b⟩ := Bool.and_eq_true_iff.mp row
  have bit := (List.all_eq_true.mp b) j (List.mem_range.mpr (by simpa only [hv] using hj))
  have e0 := beq_iff_eq.mp bit
  refine ⟨?_,?_⟩
  · simpa only [hv] using (of_decide_eq_true a)
  · rw [cache_bit_testBit,table_scalar_equal _ hk,hv] at e0
    exact e0

theorem prepared_wheel_correct (a width e l j : Nat) (hl : 1<l) (hj : j<width)
    (hv : (cached l).l=l) (hk : cacheOK (cached l)=true)
    (hf : (1+24*(a+j))%l≠0 → (1+24*(a+j))^(l-1)%l=1) :
    (cachedWheel a width e l).testBit j=localTest (1+24*(a+j)) e l := by
  let k := repeatCount (width+l) l
  let w := e%(l-1)
  let pat := (cached l).patterns.getD w 0
  let residue := (a%l+j)%l
  have lp : 0<l := by omega
  obtain ⟨bl,bits⟩ := prepared_table_row l w residue hv hk (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ lp)
  change ((repeatPow2 l pat k) >>> (a%l)).testBit j=localTest (1+24*(a+j)) e l
  rw [Nat.testBit_shiftRight,repeatPow2_bits]
  · have lt0 := Nat.mod_lt a lp
    have lt1 : a%l+j<width+l := by omega
    have lt2 : a%l+j<l*2^k := Nat.lt_trans lt1 (full_wheel_covers (width+l) l lp)
    simp only [lt2,decide_true,Bool.true_and]
    change pat.testBit residue=localTest (1+24*(a+j)) e l
    rw [bits]
    have same : (1+24*residue)%l=(1+24*(a+j))%l := by
      have at0 : residue=(a+j)%l := by
        unfold residue
        rw [Nat.add_mod (a%l) j,Nat.add_mod a j,Nat.mod_mod]
      rw [at0,Nat.add_mod 1 (24*((a+j)%l)),Nat.add_mod 1 (24*(a+j)),
        Nat.mul_mod 24 ((a+j)%l),Nat.mul_mod 24 (a+j),Nat.mod_mod]
    rw [cache_localTest_mod _ _ _ _ same,cache_localTest_exponent _ _ _ hl hf]
  · intro i hi
    have hbb : pat<2^i := Nat.lt_of_lt_of_le bl (Nat.pow_le_pow_right (by decide) hi)
    exact Nat.testBit_lt_two_pow hbb

theorem prefix_cached_tables :
    ((referenceStages.take 4).flatMap fun s=>s.tests).all
      (fun l=>decide ((cached l).l=l) && cacheOK (cached l))=true := by
  have e7 : cacheOK data7=true := by decide +kernel
  have e5 : cacheOK data5=true := by decide +kernel
  have e13 : cacheOK data13=true := by decide +kernel
  have e11 : cacheOK data11=true := by decide +kernel
  have e31 : cacheOK data31=true := by decide +kernel
  have e41 : cacheOK data41=true := by decide +kernel
  have e61 : cacheOK data61=true := by decide +kernel
  change ((true && cacheOK data7) &&
    ((true && cacheOK data5) &&
    ((true && cacheOK data13) &&
    ((true && cacheOK data11) &&
    ((true && cacheOK data31) &&
    ((true && cacheOK data41) &&
    ((true && cacheOK data61) && true)))))))=true
  simp only [e7,e5,e13,e11,e31,e41,e61,Bool.true_and]

theorem prefix_cache_members (l : Nat)
    (hm : l∈(referenceStages.take 4).flatMap (fun s=>s.tests)) :
    (cached l).l=l ∧ cacheOK (cached l)=true := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp prefix_cached_tables) l hm)
  exact ⟨of_decide_eq_true h0,h1⟩

theorem prefix_reference_has (l : Nat)
    (hm : l∈(referenceStages.take 4).flatMap (fun s=>s.tests)) :
    l∈referenceStages.flatMap (fun s=>s.tests) := by
  obtain ⟨s,hs,hl⟩ := List.mem_flatMap.mp hm
  exact List.mem_flatMap.mpr ⟨s,List.take_subset 4 _ hs,hl⟩

theorem cache_group_keeps (a width e j bits : Nat) (ls : List Nat) (hj : j<width)
    (hb : bits.testBit j=true) (hls : ∀ l∈ls,1<l)
    (tab : ∀ l∈ls,(cached l).l=l ∧ cacheOK (cached l)=true)
    (flt : ∀ l∈ls,(1+24*(a+j))%l≠0 → (1+24*(a+j))^(l-1)%l=1)
    (hpass : passStage (1+24*(a+j)) e ls=true) :
    (cacheGroup a width e bits ls).testBit j=true := by
  induction ls generalizing bits with
  | nil => exact hb
  | cons l ls ih =>
    have hb0 : bits≠0 := by
      intro z
      subst bits
      simp at hb
    rw [cacheGroup,if_neg hb0]
    have hll := hls l List.mem_cons_self
    obtain ⟨hv,hk⟩ := tab l List.mem_cons_self
    have t := (List.all_eq_true.mp hpass) l List.mem_cons_self
    have tl : (cachedWheel a width e l).testBit j=true :=
      (prepared_wheel_correct a width e l j hll hj hv hk (flt l List.mem_cons_self)).trans
        (test_true_of_scalar _ _ _ (by omega) t)
    have hs : passStage (1+24*(a+j)) e ls=true := by
      apply List.all_eq_true.mpr
      intro l lm
      exact (List.all_eq_true.mp hpass) l (List.mem_cons_of_mem _ lm)
    have gb : (bits &&& cachedWheel a width e l).testBit j=true := by
      simp only [Nat.testBit_and,hb,tl,Bool.and_self]
    exact ih _ gb (fun l lm=>hls l (List.mem_cons_of_mem _ lm))
      (fun l lm=>tab l (List.mem_cons_of_mem _ lm))
      (fun l lm=>flt l (List.mem_cons_of_mem _ lm)) hs

theorem cache_lift_keeps (p a m width d j : Nat) (s : Stage) (xs : List (Nat×Nat))
    (h : p^3+(1+24*(a+j))=(1+24*(a+j))^m+p)
    (hR : Ready (1+24*(a+j)) d s) (hj : j<width)
    (tab : ∀ l∈s.tests,(cached l).l=l ∧ cacheOK (cached l)=true)
    (hf : ∀ l∈s.tests,(1+24*(a+j))%l≠0 → (1+24*(a+j))^(l-1)%l=1)
    (old : ∃ b,(m%d,b)∈xs ∧ b.testBit j=true) :
    ∃ b,(m%(d*s.factor),b)∈cacheLift a width d s xs ∧ b.testBit j=true := by
  obtain ⟨b,hm,hb⟩ := old
  let r := m%(d*s.factor)
  let bn := cacheGroup a width r b s.tests
  have hb' : bn.testBit j=true := cache_group_keeps a width r j b s.tests hj hb
    (fun l lm=>(hR.2 l lm).1) tab hf (passStage_actual p (1+24*(a+j)) d m s h hR)
  have ne : bn≠0 := by
    intro z
    rw [z] at hb'
    simp at hb'
  refine ⟨bn,List.mem_flatMap.mpr ⟨(m%d,b),hm,List.mem_filter.mpr ⟨?_,decide_eq_true ne⟩⟩,hb'⟩
  have eq : m%d+d*(m/d%s.factor)=r := (Nat.mod_mul (x:=m) (a:=d) (b:=s.factor)).symm
  apply List.mem_map.mpr
  refine ⟨m/d%s.factor,List.mem_range.mpr (Nat.mod_lt _ hR.1),?_⟩
  change (m%d+d*(m/d%s.factor),cacheGroup a width (m%d+d*(m/d%s.factor)) b s.tests)=(r,bn)
  rw [eq]

theorem cache_run_keeps (p a m width d j : Nat) (ss : List Stage) (xs : List (Nat×Nat))
    (h : p^3+(1+24*(a+j))=(1+24*(a+j))^m+p) (hj : j<width)
    (rd : AllReady (1+24*(a+j)) d ss)
    (tab : ∀ l∈ss.flatMap (fun s=>s.tests),(cached l).l=l ∧ cacheOK (cached l)=true)
    (hf : ∀ l∈ss.flatMap (fun s=>s.tests),(1+24*(a+j))%l≠0 → (1+24*(a+j))^(l-1)%l=1)
    (old : ∃ b,(m%d,b)∈xs ∧ b.testBit j=true) :
    ∃ b,(m%finalPeriod d ss,b)∈cacheRun a width d xs ss ∧ b.testBit j=true := by
  induction ss generalizing d xs with
  | nil => exact old
  | cons s ss ih =>
    obtain ⟨rs,rr⟩ := rd
    apply ih _ _ rr (fun l hm=>tab l (by simp [List.flatMap_cons,hm])) (fun l hm=>hf l (by simp [List.flatMap_cons,hm]))
    exact cache_lift_keeps p a m width d j s xs h rs hj
      (fun l hm=>tab l (by simp [List.flatMap_cons,hm]))
      (fun l hm=>hf l (by simp [List.flatMap_cons,hm])) old

theorem actual_cached_prefix_keeps (p a m width j : Nat)
    (h : p^3+(1+24*(a+j))=(1+24*(a+j))^m+p) (hj : j<width) (hm : m%6=2 ∨ m%6=4) :
    ∃ b,(m%120,b)∈cacheRun a width 6 (initial width) (referenceStages.take 4) ∧ b.testBit j=true := by
  have r := cache_run_keeps p a m width 6 j (referenceStages.take 4) (initial width) h hj
    (all_ready_take _ _ _ _ (reference_all_ready _)) prefix_cache_members
    (fun l lm=>reference_fermat_all _ l (prefix_reference_has l lm)) (initial_keeps m width j hj hm)
  have n : finalPeriod 6 (referenceStages.take 4)=120 := by decide +kernel
  simpa only [n] using r

#print axioms cache_bit_testBit
#print axioms table_scalar_equal
#print axioms cache_localTest_mod
#print axioms cache_localTest_exponent
#print axioms prepared_table_row
#print axioms prepared_wheel_correct
#print axioms prefix_cached_tables
#print axioms prefix_cache_members
#print axioms prefix_reference_has
#print axioms cache_group_keeps
#print axioms cache_lift_keeps
#print axioms cache_run_keeps
#print axioms actual_cached_prefix_keeps

def cachedData (width : Nat) : Nat×Nat :=
  let rows := cacheRun 1 width 6 (initial width) (referenceStages.take 4)
  (rows.length,rows.foldl (fun x p=>x ||| p.2) 0)

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

#time theorem cached_prefix_42 : cachedData 42=(38,1853179360049) := by decide +kernel
#time theorem cached_prefix_256 : cachedData 256=(40,53707591398366597023233070436339468188968735381882160931199860347218052051761) := by decide +kernel
#time theorem cached_prefix_1024 : cachedData 1024=(40,153583159948821206256564165106093682244657782831679731917164476144865455929743204464733852166060475857357179537947176916074068088619807382522547895492504921974749204294369670706853504937601738562716745246171636333213498255757345498370536001724673535352801309211832314642846621628741406121814999971719705850673) := by
  decide +kernel

#print axioms cached_prefix_42
#print axioms cached_prefix_256
#print axioms cached_prefix_1024

end CubicCachedBatch
