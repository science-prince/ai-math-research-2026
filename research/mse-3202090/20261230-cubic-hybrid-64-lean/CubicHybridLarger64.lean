
namespace CubicHybridLarger
open CubicExponentLift CubicBatchLift CubicCachedBatch CubicHybridBatch

def nonPrimeBy (q d : Nat) : Bool := decide (1<d ∧ d<q ∧ q%d=0)

theorem nonprime_witness_sound (q d : Nat) (h : nonPrimeBy q d=true) :
    ¬NoFactors q := by
  intro hp
  have ⟨hd,hq,h0⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true h
  obtain ⟨k,e⟩ := Nat.dvd_of_mod_eq_zero h0
  rcases hp d k e.symm with this|this
  · omega
  · rw [this,Nat.mul_one] at e
    omega

def seededOK (a width bits : Nat) (wit : Array Nat) : Bool :=
  (List.range width).all
    (fun j=>cacheBit bits j || nonPrimeBy (1+24*(a+j)) (wit.getD j 0))

theorem seeded_mask_sound (a width bits j : Nat) (wit : Array Nat)
    (hi : j<width) (hp : NoFactors (1+24*(a+j))) (hc : seededOK a width bits wit=true) :
    bits.testBit j=true := by
  have t := (List.all_eq_true.mp hc) j (List.mem_range.mpr hi)
  rcases Bool.or_eq_true_iff.mp t with k|z
  · simpa only [cache_bit_testBit] using k
  · exact False.elim ((nonprime_witness_sound _ _ z) hp)

def initialSeed (bits : Nat) : List (Nat×Nat) := [(2,bits),(4,bits)]

theorem seeded_prefix_keeps (p a width bits m j : Nat)
    (h : p^3+(1+24*(a+j))=(1+24*(a+j))^m+p) (hj : j<width)
    (hb : bits.testBit j=true) (hm : m%6=2 ∨ m%6=4) :
    ∃ b,(m%120,b)∈cacheRun a width 6 (initialSeed bits) (referenceStages.take 4) ∧ b.testBit j=true := by
  have seed : ∃ b,(m%6,b)∈initialSeed bits ∧ b.testBit j=true := by
    refine ⟨bits,?_,hb⟩
    rcases hm with hm|hm <;> simp [initialSeed,hm]
  have g := cache_run_keeps p a m width 6 j (referenceStages.take 4) (initialSeed bits) h hj
    (all_ready_take _ _ _ _ (reference_all_ready _)) prefix_cache_members
    (fun l lm=>reference_fermat_all _ l (prefix_reference_has l lm)) seed
  have n : finalPeriod 6 (referenceStages.take 4)=120 := by decide +kernel
  simpa only [n] using g

def seededHybrid (a width bits : Nat) (tail : List MaskStage) : Bool :=
  (cacheRun a width 6 (initialSeed bits) (referenceStages.take 4)).all
    (fun eb=>(setBitPositions eb.2).all
       (fun j=>!(maskDFS (1+24*(a+j)) 120 eb.1 tail)))

theorem seeded_hybrid_excludes (p a width bits m j : Nat) (tail : List MaskStage) (wit : Array Nat)
    (hj : j<width) (hp : NoFactors (1+24*(a+j))) (hm : m%6=2 ∨ m%6=4)
    (seed : seededOK a width bits wit=true) (good : seededHybrid a width bits tail=true)
    (rd : AllReady (1+24*(a+j)) 120 (tail.map MaskStage.forget))
    (ck : tail.all (fun s=>s.tests.all maskOK)=true) :
    p^3+(1+24*(a+j))≠(1+24*(a+j))^m+p := by
  intro h
  have b := seeded_mask_sound a width bits j wit hj hp seed
  obtain ⟨b,mem,bit⟩ := seeded_prefix_keeps p a width bits m j h hj b hm
  have g := (List.all_eq_true.mp good) (m%120,b) mem
  have av := (List.all_eq_true.mp g) j ((mem_set_bits b j).mpr bit)
  have z := maskDFS_keeps p _ m 120 tail h rd ck
  change (!(maskDFS (1+24*(a+j)) 120 (m%120) tail))=true at av
  rw [z] at av
  exact Bool.false_ne_true av


def seed64Mask : Nat := 0x206ac6408987328c
def seed64Factors : Array Nat := #[5,7,0,0,11,5,13,0,7,0,5,17,0,0,19,5,0,0,0,13,5,23,7,0,0,5,11,0,17,7,5,0,13,19,29,5,7,11,0,31,5,0,0,7,23,5,0,0,11,0,5,0,19,0,0,5,37,7,13,11,5,0,17,29]

def smallTail0 : MaskStage := ⟨7,[(71,0x1fbd5bbcc33ddabdf9),(211,0x4bd7febf6e19db4bede977fba0f05dfee97b7d2db9876fd7febd3),(281,0x1eb6a4faf7fc7effbced75d7709ee1646eefddd89a1de43baebadcf7fdf8ffbd7c95b5f)]⟩
def smallTail1 : MaskStage := ⟨3,[(19,0x7666f),(37,0x15fb9277eb),(73,0xfff04edf33edc83ffd),(127,0x2f9aecff47ffa26bd645ffe2ff3759f5),(181,0x1ffa74fd19eacbf3fcb6d761badb4ff3f4d5e62fcb97ff)]⟩
def smallTail2 : MaskStage := ⟨2,[(113,0x1ee3a93fdf1d3f87f2e3eff2571df)]⟩
def smallTail3 : MaskStage := ⟨11,[(23,0x7742ef),(67,0x6ffb48f999f12dff7),(89,0x1dadf3b9fd3032fe773ed6f),(331,0x3ff757fff976bb6c34c7fb812f7997ffb67cef0bd0bd0f73e6dffe99ef481dfe32c36dd6e9fffeaeffd)]⟩
def terms64 : List MaskStage := [smallTail0,smallTail1,smallTail2,smallTail3]

def auxOf (s : List Stage) : List Nat := s.flatMap fun v=>v.tests


def directLocal (q e : Nat) (v : Nat×Nat) : Bool :=
  if q%v.1=0 then true else
    fastBit v.2 (subtractMod (((q%v.1)^(e%(v.1-1)))%v.1) q v.1)

theorem direct_local_eq (q e : Nat) (v : Nat×Nat) (hl : 1<v.1)
    (hf : q%v.1≠0 → q^(v.1-1)%v.1=1) :
    directLocal q e v=maskLocal q e v := by
  by_cases h : q%v.1=0
  · simp [directLocal,maskLocal,h]
  · have eq := reduce_power q v.1 (v.1-1) e hl (hf h)
    have z : powMod q v.1 e=(q%v.1)^(e%(v.1-1))%v.1 := by
      rw [powMod_eq,eq,Nat.pow_mod q (e%(v.1-1)) v.1]
    simp [directLocal,maskLocal,h,z]

def directDFS (q d e : Nat) : List MaskStage→Bool
  | [] => true
  | s::ss =>
     (List.range s.factor).any fun j=>
       s.tests.all (directLocal q (e+d*j)) && directDFS q (d*s.factor) (e+d*j) ss

theorem direct_dfs_keeps (p q m d : Nat) (ss : List MaskStage)
    (h : p^3+q=q^m+p) (hr : AllReady q d (ss.map MaskStage.forget))
    (hc : ss.all (fun s=>s.tests.all maskOK)=true)
    (hf : ∀ l∈auxOf (ss.map MaskStage.forget),q%l≠0 → q^(l-1)%l=1) :
    directDFS q d (m%d) ss=true := by
  induction ss generalizing d with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨r0,r1⟩ := hr
    obtain ⟨c0,c1⟩ := Bool.and_eq_true_iff.mp hc
    have lift := Nat.mod_mul (x:=m) (a:=d) (b:=s.factor)
    apply List.any_eq_true.mpr
    refine ⟨m/d%s.factor,List.mem_range.mpr (Nat.mod_lt _ r0.1),?_⟩
    rw [←lift]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · have old := maskStagePass_true q (m%(d*s.factor)) s (fun l hl=>(r0.2 l hl).1)
        c0 (passStage_actual p q d m s.forget h r0)
      apply List.all_eq_true.mpr
      intro v hv
      have lmem : v.1∈s.forget.tests := List.mem_map.mpr ⟨v,hv,rfl⟩
      have tail := direct_local_eq q (m%(d*s.factor)) v (r0.2 _ lmem).1
        (hf v.1 (by simp [auxOf,List.flatMap_cons,lmem]))
      rw [tail]
      exact (List.all_eq_true.mp old) v hv
    · exact ih _ r1 c1 (fun l lm=>hf l (by simp [auxOf,List.flatMap_cons] at lm ⊢; exact Or.inr lm))

def directHybrid (a width bits : Nat) (tail : List MaskStage) : Bool :=
  (cacheRun a width 6 (initialSeed bits) (referenceStages.take 4)).all
    (fun eb=>(setBitPositions eb.2).all
       (fun j=>!(directDFS (1+24*(a+j)) 120 eb.1 tail)))

theorem direct_hybrid_excludes (p a width bits m j : Nat) (tail : List MaskStage) (wit : Array Nat)
    (hj : j<width) (hp : NoFactors (1+24*(a+j))) (hm : m%6=2 ∨ m%6=4)
    (seed : seededOK a width bits wit=true) (good : directHybrid a width bits tail=true)
    (rd : AllReady (1+24*(a+j)) 120 (tail.map MaskStage.forget))
    (ck : tail.all (fun s=>s.tests.all maskOK)=true)
    (memref : ∀ l∈auxOf (tail.map MaskStage.forget),l∈auxOf referenceStages) :
    p^3+(1+24*(a+j))≠(1+24*(a+j))^m+p := by
  intro h
  have b := seeded_mask_sound a width bits j wit hj hp seed
  obtain ⟨b,mem,bit⟩ := seeded_prefix_keeps p a width bits m j h hj b hm
  have g := (List.all_eq_true.mp good) (m%120,b) mem
  have av := (List.all_eq_true.mp g) j ((mem_set_bits b j).mpr bit)
  have z := direct_dfs_keeps p _ m 120 tail h rd ck
    (fun l lm=>reference_fermat_all _ l (memref l lm))
  change (!(directDFS (1+24*(a+j)) 120 (m%120) tail))=true at av
  rw [z] at av
  exact Bool.false_ne_true av

#print axioms direct_local_eq
#print axioms direct_dfs_keeps
#print axioms direct_hybrid_excludes

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

#time theorem masks64_0 : smallTail0.tests.all maskOK=true := by decide +kernel
#time theorem masks64_1 : smallTail1.tests.all maskOK=true := by decide +kernel
#time theorem masks64_2 : smallTail2.tests.all maskOK=true := by decide +kernel
#time theorem masks64_3 : smallTail3.tests.all maskOK=true := by decide +kernel
theorem masks64 : terms64.all (fun s=>s.tests.all maskOK)=true := by
  simp only [terms64,List.all_cons,List.all_nil,masks64_0,masks64_1,masks64_2,masks64_3,Bool.true_and]

theorem config64 : configOK 120 (terms64.map MaskStage.forget)=true := by decide +kernel

theorem reference_includes_64 :
    (auxOf (terms64.map MaskStage.forget)).all (fun l=>(auxOf referenceStages).contains l)=true := by
  decide +kernel

theorem ready64 (q : Nat) : AllReady q 120 (terms64.map MaskStage.forget) := by
  apply allReady_of_Fermat q 120 _ config64
  intro l mem h0
  have ht := (List.all_eq_true.mp reference_includes_64) l mem
  apply reference_fermat_all q l _ h0
  exact List.contains_iff_mem.mp ht

#time theorem seeds64 : seededOK 1 64 seed64Mask seed64Factors=true := by decide +kernel

#time theorem closed64 : directHybrid 1 64 seed64Mask terms64=true := by decide +kernel

theorem hybrid_first_64 (p m j : Nat) (hj : j<64) (hp : NoFactors (25+24*j))
    (hm : m%6=2 ∨ m%6=4) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  have eq : 1+24*(1+j)=25+24*j := by omega
  have z := direct_hybrid_excludes p 1 64 seed64Mask m j terms64 seed64Factors hj
    (by rw [eq]; exact hp) hm seeds64 closed64 (ready64 _) masks64
    (fun l lm=>List.contains_iff_mem.mp ((List.all_eq_true.mp reference_includes_64) l lm))
  simpa only [eq] using z

#print axioms nonprime_witness_sound
#print axioms seeded_mask_sound
#print axioms seeded_prefix_keeps
#print axioms seeded_hybrid_excludes
#print axioms masks64
#print axioms ready64
#print axioms seeds64
#print axioms closed64
#print axioms hybrid_first_64

end CubicHybridLarger
