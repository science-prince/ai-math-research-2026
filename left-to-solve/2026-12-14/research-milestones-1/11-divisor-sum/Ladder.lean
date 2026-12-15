import Complete
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Rank11

variable {F : Nat→Nat} {x n : Nat}

/-- Explicit witness list: increasing, not just lower bounds with repetition. -/
def AtLeast (n p k : Nat) : Prop := ∃ l : List Nat, l.length=k ∧ l.Pairwise (·<·) ∧
  ∀ q ∈ l, p≤q ∧ Nat.Prime q ∧ q∣n

def composite (n : Nat) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41].any fun q => 1<q && q<n && n%q==0

def checked (p : Nat) : List Nat → Bool
  | [] => true
  | t::l => (1<t) && (List.range' p (t-p)).all composite && checked (t+1) l

theorem gap {p q t : Nat} (hp : p≤q) (pq : q.Prime)
    (ok : (List.range' p (t-p)).all composite=true) : t≤q := by
  by_cases h : q<t
  · have m : q∈List.range' p (t-p) := List.mem_range'.mpr ⟨q-p,by omega,by omega⟩
    have b := List.all_eq_true.mp ok q m
    obtain ⟨r,_,dr⟩ := List.any_eq_true.mp b
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at dr
    have := pq.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero dr.2)
    omega
  omega

theorem products (f : Laws F) {p : Nat} (np : 0<n) (large : Large p n)
    {l : List Nat} (ok : checked p l=true) :
    Ratio (F n) n l.prod (l.map (fun t => t-1)).prod ∨ AtLeast n p (l.length+1) := by
  induction l generalizing n p with
  | nil =>
    by_cases u : n=1
    · left;rw [u,f.one];exact Nat.le_refl _
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd u
    exact .inr ⟨[q],rfl,by simp, by intro a h; obtain rfl := List.mem_singleton.mp h;exact ⟨large _ hq dq,hq,dq⟩⟩
  | cons t l ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨q,i,m,pq,bq,_,mp,e,lm,dq⟩ := leastSlot np large
    have tq := gap bq pq ok.1.2
    have ln : Large (t+1) m := fun r pr dr => Nat.le_trans (Nat.succ_le_succ tq) (lm r pr dr)
    rcases ih mp ln ok.2 with sum|⟨L,le,pa,good⟩
    · have nd : ¬q∣m := fun d => by have := lm q pq d;omega
      left;rw [e,f.mul ((cop pq nd).symm.pow_left i),List.prod_cons,List.map_cons,List.prod_cons]
      exact (upper f pq tq ok.1.1).mul sum
    have big : 1<m := by
      cases L with
      | nil => simp at le
      | cons a l =>
        have g := good a (List.mem_cons.mpr (.inl rfl))
        exact Nat.lt_of_lt_of_le g.2.1.one_lt (Nat.le_of_dvd mp g.2.2)
    right
    refine ⟨q::L,by rw [List.length_cons,List.length_cons,le],?_,?_⟩
    · exact List.pairwise_cons.mpr ⟨fun a h => lm _ (good a h).2.1 (good a h).2.2,pa⟩
    intro a h
    rcases List.mem_cons.mp h with rfl|r
    · exact ⟨bq,pq,dq big⟩
    have v := good a r
    exact ⟨Nat.le_trans bq (Nat.le_of_lt (lm a v.2.1 v.2.2)),v.2.1,
      Nat.dvd_trans v.2.2 (by rw [e];exact Nat.dvd_mul_left _ _)⟩

theorem fromProduct (f : Laws F) (u : OddHit F x n) {D p : Nat} (avoid : n.Coprime D)
    (lower : ∀ i : Fin p, 1<i.val → i.val∣D)
    (l : List Nat) (ok : checked p l=true) (steps : Nat)
    (ineq : L*l.prod + 2*(l.map (fun t => t-1)).prod*sieve (forbidden D) 2 3 steps <
      2*(l.map (fun t => t-1)).prod*L) : AtLeast n p (l.length+1) := by
  have large : Large p n := by
    intro r pr dr
    by_cases s : r<p
    · have v := Nat.dvd_gcd dr (lower ⟨r,s⟩ pr.one_lt)
      rw [Nat.coprime_iff_gcd_eq_one.mp avoid] at v
      have := Nat.le_of_dvd (by decide) v
      have := pr.one_lt;omega
    omega
  rcases products f (u.positive f) large ok with h|z
  · have g := overall f (forbidden D) u.pos (oddLarge u.odd) (by decide) (by decide) u.odd
      (fun _ d => admissible avoid (by rwa [u.val])) steps
    rw [←u.val] at g
    rw [u.eqn,Nat.mul_assoc] at h
    exact (crash (u.positive f) g h ineq).elim
  exact z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower5 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 12) : AtLeast (sigma (x^2)) 5 5 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=5) avoid (by decide)
    [5,7,11,13] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower7 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 60) : AtLeast (sigma (x^2)) 7 8 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=7) avoid (by decide)
    [7,11,13,17,19,23,29] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower11 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 2520) : AtLeast (sigma (x^2)) 11 15 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=11) avoid (by decide)
    [11,13,17,19,23,29,31,37,41,43,47,53,59,61] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower13 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 27720) : AtLeast (sigma (x^2)) 13 22 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=13) avoid (by decide)
    [13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower17 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 720720) : AtLeast (sigma (x^2)) 17 46 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=17) avoid (by decide)
    [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower19 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 12252240) : AtLeast (sigma (x^2)) 19 62 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=19) avoid (by decide)
    [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower23 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 232792560) : AtLeast (sigma (x^2)) 23 83 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=23) avoid (by decide)
    [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower29 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 80313433200) : AtLeast (sigma (x^2)) 29 107 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=29) avoid (by decide)
    [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower31 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 2329089562800) : AtLeast (sigma (x^2)) 31 131 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=31) avoid (by decide)
    [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower37 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 144403552893600) : AtLeast (sigma (x^2)) 37 196 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=37) avoid (by decide)
    [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277] (by decide) 399 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lower41 (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x)
    (avoid : Nat.Coprime (sigma (x^2)) 5342931457063200) : AtLeast (sigma (x^2)) 41 235 := by
  obtain ⟨i,e⟩ := odd
  have u : OddHit sigma x (sigma (x^2)) := ⟨by omega,by omega,rfl,hit⟩
  exact fromProduct sigmaLaws u (p:=41) avoid (by decide)
    [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559] (by decide) 399 (by decide)

end Rank11

#print axioms Rank11.products
#print axioms Rank11.fromProduct
#print axioms Rank11.lower5
#print axioms Rank11.lower7
#print axioms Rank11.lower11
#print axioms Rank11.lower13
#print axioms Rank11.lower17
#print axioms Rank11.lower19
#print axioms Rank11.lower23
#print axioms Rank11.lower29
#print axioms Rank11.lower31
#print axioms Rank11.lower37
#print axioms Rank11.lower41
