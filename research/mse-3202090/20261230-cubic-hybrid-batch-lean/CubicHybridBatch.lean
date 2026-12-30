
namespace CubicHybridBatch

open CubicExponentLift CubicBatchLift CubicCachedBatch

/-- Sparse enumeration by taking the highest set bit and retaining just
    the lower bit positions; no scan over all grid slots is needed. -/
def setBitPositions (b : Nat) : List Nat :=
  if h : b=0 then [] else b.log2::setBitPositions (b%2^b.log2)
termination_by b
decreasing_by
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.log2_self_le h)

theorem mem_set_bits (b j : Nat) : j∈setBitPositions b ↔ b.testBit j=true := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : b=0
    · subst b
      simp [setBitPositions]
    · have bb : b%2^b.log2<b :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.log2_self_le h)
      rw [setBitPositions,dif_neg h,List.mem_cons,ih _ bb,Nat.testBit_mod_two_pow]
      by_cases e : j=b.log2
      · subst j
        simp only [Nat.testBit_log2 h, true_or]
      · by_cases lt : j<b.log2
        · simp [e,lt]
        · have i : b.log2+1≤j := by omega
          have m : b<2^j := Nat.lt_of_lt_of_le Nat.lt_log2_self
            (Nat.pow_le_pow_right (by decide) i)
          simp [e,lt,Nat.testBit_lt_two_pow m]

def primeStarts (a width maxD : Nat) : List (Nat×Nat) :=
  let v := periodicPattern width (fun j=>primeCover (1+24*(a+j)) maxD)
  [(2,v),(4,v)]

theorem prime_start_keeps (a width maxD m j : Nat) (hj : j<width)
    (hp : NoFactors (1+24*(a+j))) (hm : m%6=2 ∨ m%6=4) :
    ∃ b,(m%6,b)∈primeStarts a width maxD ∧ b.testBit j=true := by
  let v := periodicPattern width (fun j=>primeCover (1+24*(a+j)) maxD)
  refine ⟨v,?_,?_⟩
  · rcases hm with e|e <;> simp [primeStarts,v,e]
  · have q := noFactors_primeCover _ maxD hp
    simpa only [v,periodicPattern_bits,hj,decide_true,Bool.true_and] using q

theorem prime_cached_prefix_keeps (p a width maxD m j : Nat)
    (h : p^3+(1+24*(a+j))=(1+24*(a+j))^m+p) (hj : j<width)
    (hp : NoFactors (1+24*(a+j))) (hm : m%6=2 ∨ m%6=4) :
    ∃ b,(m%120,b)∈cacheRun a width 6 (primeStarts a width maxD) (referenceStages.take 4) ∧
      b.testBit j=true := by
  have r := cache_run_keeps p a m width 6 j (referenceStages.take 4) (primeStarts a width maxD) h hj
    (all_ready_take _ _ _ _ (reference_all_ready _)) prefix_cache_members
    (fun l lm=>reference_fermat_all _ l (prefix_reference_has l lm)) (prime_start_keeps a width maxD m j hj hp hm)
  have n : finalPeriod 6 (referenceStages.take 4)=120 := by decide +kernel
  simpa only [n] using r

def pilotSuffix : List MaskStage := pilotStages.drop 4

theorem pilot_suffix_ready (q : Nat) :
   AllReady q 120 (pilotSuffix.map MaskStage.forget) :=
  (pilotReady q).2.2.2.2

theorem pilot_suffix_cached : pilotSuffix.all (fun s=>s.tests.all maskOK)=true := by
  apply List.all_eq_true.mpr
  intro s m
  exact (List.all_eq_true.mp pilotMasksOK) s (List.drop_subset 4 _ m)

def hybridBlock (a width maxD : Nat) : Bool :=
  (cacheRun a width 6 (primeStarts a width maxD) (referenceStages.take 4)).all
    (fun eb=>(setBitPositions eb.2).all
       (fun j=>!(maskDFS (1+24*(a+j)) 120 eb.1 pilotSuffix)))

theorem hybrid_block_excludes (p a width maxD m j : Nat) (hj : j<width)
    (hp : NoFactors (1+24*(a+j))) (hm : m%6=2 ∨ m%6=4) (ok : hybridBlock a width maxD=true) :
    p^3+(1+24*(a+j))≠(1+24*(a+j))^m+p := by
  intro h
  obtain ⟨b,mem,bit⟩ := prime_cached_prefix_keeps p a width maxD m j h hj hp hm
  have good := (List.all_eq_true.mp ok) (m%120,b) mem
  have av := (List.all_eq_true.mp good) j ((mem_set_bits b j).mpr bit)
  have z := maskDFS_keeps p _ m 120 pilotSuffix h (pilot_suffix_ready _) pilot_suffix_cached
  change (!(maskDFS (1+24*(a+j)) 120 (m%120) pilotSuffix))=true at av
  rw [z] at av
  exact Bool.false_ne_true av

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

#time theorem hybrid_first_42 : hybridBlock 1 42 35=true := by decide +kernel

theorem hybrid_first_42_exact (p m j : Nat) (hj : j<42) (hp : NoFactors (25+24*j))
    (hm : m%6=2 ∨ m%6=4) : p^3+(25+24*j)≠(25+24*j)^m+p := by
  have eq : 1+24*(1+j)=25+24*j := by omega
  have z := hybrid_block_excludes p 1 42 35 m j hj (by rw [eq]; exact hp) hm hybrid_first_42
  simpa only [eq] using z

#print axioms mem_set_bits
#print axioms prime_start_keeps
#print axioms prime_cached_prefix_keeps
#print axioms pilot_suffix_ready
#print axioms pilot_suffix_cached
#print axioms hybrid_block_excludes
#print axioms hybrid_first_42
#print axioms hybrid_first_42_exact

end CubicHybridBatch
