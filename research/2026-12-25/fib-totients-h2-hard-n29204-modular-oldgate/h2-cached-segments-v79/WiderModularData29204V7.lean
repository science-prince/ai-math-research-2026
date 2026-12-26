import WiderModularStripGenericV4

namespace WiderModularData29204V7
open WiderResidualData WiderModularStripGenericV4

def ex : Exponents := [(3,1),(13,1),(29,1),(97,1),(281,1),(5881,1),(110557,1),
  (162709,1),(183569,1),(952111,1),(1280803,1)]
def r : Row := ⟨29204,1793133,false,
  [3,13,29,97,281,5881,110557,162709,183569,952111,1280803],
  [2,5,17,61,89,197,353,661,1181,1297,3541,7433,7789,19801,35401,75521,86461,
   109441,160481,233641,468577,474541,518101,737501,900241]⟩

def part0 : List Nat := [699686633331530968391872105100639040000, 117185449020601917433350582531875471213]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular0 : part0.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular0

def part1 : List Nat := [1136346917477773178942732284246743713203, 2926941502295236828970050966794481268381]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular1 : part1.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular1

def part2 : List Nat := [732784939506751445188797868886441727269, 30324914675758041192281132037539557679]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular2 : part2.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular2

def part3 : List Nat := [424245566722244859638729967853263291607, 2755491100416560482299846665881929404923]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular3 : part3.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular3

def part4 : List Nat := [24060581762701535131589025916732266917, 106768633290740064373724085541823957261]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular4 : part4.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular4

def part5 : List Nat := [403323543826671667708586382524878143061, 971230541]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular5 : part5.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular5

def part6 : List Nat := [730060616534684409337853373219253569327]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular6 : part6.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular6

def allBlocks : List Nat := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6
theorem factorsExact : allBlocks.prod = WiderRankFastCutoff.q1001 * (keys ex).prod := by decide +kernel
theorem dSmall : WiderFrontRankCore.resIter (powers ex) 15 29204 = 0 := by decide +kernel
#print axioms factorsExact
#print axioms dSmall

private theorem joinAll {p : Nat → Bool} {xs ys : List Nat}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs++ys).all p = true := by
  simp only [List.all_append,hx,hy,Bool.true_and]

theorem allGood : allBlocks.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true :=
  (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part0 (part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6) modular0
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part1 (part2 ++ part3 ++ part4 ++ part5 ++ part6) modular1
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part2 (part3 ++ part4 ++ part5 ++ part6) modular2
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part3 (part4 ++ part5 ++ part6) modular3
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part4 (part5 ++ part6) modular4
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part5 (part6) modular5
    modular6))))))

#print axioms allGood

theorem blocksGood (k : Nat) (hk : k ∈ allBlocks) :
    smallBlock 29204 (powers ex) k :=
  of_decide_eq_true ((List.all_eq_true.mp allGood) k hk)

#print axioms blocksGood


private theorem seqEq : ∀ n, WiderFrontRankCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFrontRankCore.fib_add_two,Nat.fib_add_two,seqEq n,seqEq (n+1)]

private theorem modEq (m modulus : Nat) (hm : m < 2^15) :
    WiderFrontRankCore.resIter modulus 15 m = WiderRankFastCutoff.fastFib m % modulus := by
  rw [WiderFrontRankCore.resIter_eq _ _ _ hm,seqEq,WiderRankFastCutoff.fastFib_eq hm]

private theorem coprimeProduct (C : Nat) (xs : List Nat) (h : ∀ k ∈ xs, C.Coprime k) :
    C.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    exact Nat.coprime_mul_iff_right.mpr
      ⟨h k List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

theorem directWithoutUnsplitResidue {m fuel Q : Nat} {es : Exponents} {ks : List Nat}
    (hm : 0 < m) (hmmax : m < 2^15) (hn : (keys es).Nodup)
    (hp : ∀ p ∈ keys es, p.Prime) (hf : ∀ z ∈ es, z.2 ≤ fuel)
    (eq : ks.prod = Q*(keys es).prod)
    (hd : WiderFrontRankCore.resIter (powers es) 15 m = 0)
    (hs : ∀ k ∈ ks, smallBlock m (powers es) k) :
    WiderRankStripped.stripMany fuel (keys es) (WiderRankFastCutoff.fastFib m) =
      (WiderRankFastCutoff.fastFib m) / powers es ∧
      ((WiderRankFastCutoff.fastFib m) / powers es).Coprime Q := by
  let F := WiderRankFastCutoff.fastFib m
  let D := powers es
  let C := F / D
  have dz : F % D = 0 := calc
    _ = WiderFrontRankCore.resIter D 15 m := (modEq m D hmmax).symm
    _ = 0 := hd
  have dv : D ∣ F := Nat.dvd_of_mod_eq_zero dz
  have e : D*C = F := Nat.mul_div_cancel' dv
  have fp : 0 < F := by
    change 0 < WiderRankFastCutoff.fastFib m
    rw [WiderRankFastCutoff.fastFib_eq hmmax]
    exact Nat.fib_pos.mpr hm
  have cp : 0 < C := by
    by_cases cz : C = 0
    · have fz : F = 0 := by rw [←e,cz,Nat.mul_zero]
      exact False.elim ((Nat.ne_of_gt fp) fz)
    · exact Nat.pos_of_ne_zero cz
  have ck : ∀ k ∈ ks, C.Coprime k := by
    intro k hk
    have h := hs k hk
    change Nat.Coprime (WiderFrontRankCore.resIter (D*k) 15 m / D) k at h
    have eqK : WiderFrontRankCore.resIter (D*k) 15 m / D = C % k := by
      rw [modEq m (D*k) hmmax]
      exact Nat.mod_mul_right_div_self F D k
    rw [eqK] at h
    change C.gcd k = 1
    rw [Nat.gcd_comm C k,Nat.gcd_rec]
    exact h
  have both : C.Coprime Q ∧ C.Coprime (keys es).prod := by
    apply Nat.coprime_mul_iff_right.mp
    rw [←eq]
    exact coprimeProduct C ks ck
  refine ⟨?_,both.1⟩
  change WiderRankStripped.stripMany fuel (keys es) F = C
  calc
    _ = WiderRankStripped.stripMany fuel (keys es) (D*C) :=
      congrArg (WiderRankStripped.stripMany fuel (keys es)) e.symm
    _ = C := stripManyExact es fuel C cp hn hp hf both.2

#print axioms directWithoutUnsplitResidue
end WiderModularData29204V7
