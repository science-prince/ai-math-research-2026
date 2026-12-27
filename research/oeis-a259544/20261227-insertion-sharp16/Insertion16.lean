import NormalizeCoverV2
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace A259544BatchInsertV1

def Good (s : List Nat) : Prop :=
  ∀ u v : List Nat, u.Sublist s → v.Sublist s → 0 < u.length → 0 < v.length →
    u.sum*v.length = v.sum*u.length → u=v

/-- Bad new–old equality. The equation is affine in the inserted value. -/
def mixed (s : List Nat) (x : Nat) : Prop :=
  ∃ u v : List Nat, u.Sublist s ∧ v.Sublist s ∧ 0 < v.length ∧
    v.length*x + v.length*u.sum = (u.length+1)*v.sum

/-- Bad new–new equality, oriented by strictly increasing old cardinalities.
    Equal-cardinality new–new pairs need no additional test. -/
def twoNew (s : List Nat) (x : Nat) : Prop :=
  ∃ u v : List Nat, u.Sublist s ∧ v.Sublist s ∧ u.length < v.length ∧
    (v.length-u.length)*x + (v.length+1)*u.sum = (u.length+1)*v.sum

private theorem mixed_raw (a b k l x : Nat) :
    (x+a)*l = b*(k+1) ↔ l*x+l*a = (k+1)*b := by
  rw [Nat.add_mul, Nat.mul_comm l x, Nat.mul_comm l a, Nat.mul_comm (k+1) b]

private theorem slope_raw (a b k l x : Nat) (kl : k ≤ l) :
    (x+a)*(l+1) = (x+b)*(k+1) ↔ (l-k)*x+(l+1)*a = (k+1)*b := by
  have hs : (l+1)*x = (k+1)*x+(l-k)*x := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm x (l+1), Nat.mul_comm a (l+1),
    Nat.mul_comm x (k+1), Nat.mul_comm b (k+1), hs]
  omega

private theorem same_card {s u v : List Nat} {x : Nat}
    (g : Good s) (hu : u.Sublist s) (hv : v.Sublist s) (card : u.length=v.length)
    (mean : (x+u.sum)*(v.length+1) = (x+v.sum)*(u.length+1)) : u=v := by
  rw [←card] at mean
  have m := Nat.eq_of_mul_eq_mul_right (by omega : 0 < u.length+1) mean
  by_cases hu0 : u.length=0
  · have hv0 : v.length=0 := card.symm.trans hu0
    rw [List.eq_nil_of_length_eq_zero hu0,List.eq_nil_of_length_eq_zero hv0]
  · have up : 0 < u.length := by omega
    have vp : 0 < v.length := by omega
    have ss : u.sum=v.sum := by omega
    exact g _ _ hu hv up vp (by rw [card,ss])

/-- Exact characterization of every new equality produced by inserting a fresh value.
    Overlaps are allowed, and no equality between two old subsets is rechecked. -/
theorem insertion_iff {s : List Nat} {x : Nat} (fresh : x ∉ s) (g : Good s) :
    Good (x::s) ↔ ¬ mixed s x ∧ ¬ twoNew s x := by
  constructor
  · intro e
    refine ⟨?_,?_⟩
    · rintro ⟨u,v,hu,hv,hv0,r⟩
      have ce : x::u = v := e _ _ (.cons_cons _ hu) (.cons _ hv)
        (by simp) hv0 ((mixed_raw u.sum v.sum u.length v.length x).mpr r)
      exact fresh (hv.subset (ce ▸ List.mem_cons_self))
    · rintro ⟨u,v,hu,hv,lt,r⟩
      have ce : x::u = x::v := e _ _ (.cons_cons _ hu) (.cons_cons _ hv)
        (by simp) (by simp) ((slope_raw u.sum v.sum u.length v.length x (by omega)).mpr r)
      have eq := congrArg List.length (List.cons.inj ce).2
      omega
  · intro ⟨m,t⟩ u v hu hv pu pv eq
    rcases List.sublist_cons_iff.mp hu with a | ⟨f,rfl,a⟩
    · rcases List.sublist_cons_iff.mp hv with b | ⟨k,rfl,b⟩
      · exact g _ _ a b pu pv eq
      · have c : (x+k.sum)*u.length = u.sum*(k.length+1) := eq.symm
        exact (m ⟨k,u,b,a,pu,(mixed_raw k.sum u.sum k.length u.length x).mp c⟩).elim
    · rcases List.sublist_cons_iff.mp hv with b | ⟨k,rfl,b⟩
      · have c : (x+f.sum)*v.length = v.sum*(f.length+1) := eq
        exact (m ⟨f,v,a,b,pv,(mixed_raw f.sum v.sum f.length v.length x).mp c⟩).elim
      · have c : (x+f.sum)*(k.length+1) = (x+k.sum)*(f.length+1) := eq
        rcases Nat.lt_trichotomy f.length k.length with lt | ee | gt
        · exact (t ⟨f,k,a,b,lt,(slope_raw f.sum k.sum f.length k.length x (by omega)).mp c⟩).elim
        · exact congrArg (List.cons x) (same_card g a b ee c)
        · exact (t ⟨k,f,b,a,gt,(slope_raw k.sum f.sum k.length f.length x (by omega)).mp c.symm⟩).elim

/-- The linear tableau can be clipped to an arithmetic progression of all possible
    numerators before exact division. No candidate-by-candidate division is required. -/
theorem affine_root_unique {q n r x y : Nat} (hq : 0 < q)
    (a : q*x + r = n) (b : q*y + r = n) : x=y := by
  apply Nat.eq_of_mul_eq_mul_left hq
  exact Nat.add_right_cancel (a.trans b.symm)

end A259544BatchInsertV1
#print axioms A259544BatchInsertV1.insertion_iff
#print axioms A259544BatchInsertV1.affine_root_unique

namespace A259544BatchInsertV1

private theorem sumBound {s : List Nat} {W : Nat} (h : ∀ x∈s,x≤W) :
    s.sum≤s.length*W := by
  induction s with
  | nil => simp
  | cons x tail ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem sumMono {s t : List Nat} (rel : s.Sublist t) : s.sum≤t.sum := by
  induction rel with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.sum_cons]; omega
  | cons_cons a _ ih =>
    simp only [List.sum_cons]; omega

private theorem partitionSum (u v : List Nat) :
    v.sum = (v.filter (fun x => decide (x∈u))).sum +
      (v.filter (fun x => decide (x∉u))).sum := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    by_cases h : x∈u <;> simp [h,ih,Nat.add_assoc] <;> omega

theorem forbiddenMixed_le {s : List Nat} {W x : Nat}
    (upper : ∀ i∈s,i≤W) (bad : mixed s x) : x≤(s.length+1)*W := by
  obtain ⟨u,v,hu,hv,p,e⟩ := bad
  have ub := sumBound (s:=v) (W:=W) (fun i h => upper i (hv.subset h))
  have a : v.length*x ≤ (u.length+1)*v.sum := by omega
  have b : (u.length+1)*v.sum ≤ (u.length+1)*(v.length*W) :=
    Nat.mul_le_mul_left _ ub
  have c : (u.length+1)*(v.length*W) = v.length*((u.length+1)*W) := by ac_rfl
  have q : x≤(u.length+1)*W := Nat.le_of_mul_le_mul_left (by rw [←c]; exact Nat.le_trans a b) p
  exact Nat.le_trans q (Nat.mul_le_mul_right _ (by have obs := hu.length_le; omega))

/-- Cancel all shared entries in the two old sublists. The larger group's
    positive contribution comes solely from elements outside the other one. -/
theorem forbiddenTwoNew_le {s : List Nat} {W x : Nat}
    (nd : s.Nodup) (upper : ∀ i∈s,i≤W)
    (bad : twoNew s x) :
    ∃ k≤s.length, x≤(k+1)*(s.length-k)*W := by
  obtain ⟨u,v,hu,hv,less,e⟩ := bad
  let q := v.filter (fun i => decide (i∈u))
  let r := v.filter (fun i => decide (i∉u))
  have qv : q.Sublist v := List.filter_sublist
  have rv : r.Sublist v := List.filter_sublist
  have ndU := hu.nodup nd
  have ndV := hv.nodup nd
  have ndQ := qv.nodup ndV
  have ndR := rv.nodup ndV
  have qu : q ⊆ u := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  obtain ⟨lift,sub,perm⟩ := MeanGoodPermutationV1.lift_sublist ndU ndQ qu
  have leQ : q.sum≤u.sum := by rw [←perm.sum_nat]; exact sumMono sub
  have rvSum := sumBound (s:=r) (W:=W) (fun i hi => upper i (hv.subset (rv.subset hi)))
  have ndBoth : (u++r).Nodup := List.nodup_append.mpr
    ⟨ndU,ndR,fun i hi j hj eq => (of_decide_eq_true (List.mem_filter.mp hj).2) (eq ▸ hi)⟩
  have incl : u++r ⊆ s := by
    intro i hi
    rcases List.mem_append.mp hi with left | right
    · exact hu.subset left
    · exact hv.subset (rv.subset right)
  have bins := ndBoth.length_le_of_subset incl
  rw [List.length_append] at bins
  have room : r.length ≤ s.length-u.length := by omega
  have rvMax := Nat.le_trans rvSum (Nat.mul_le_mul_right W room)
  have de : v.sum=q.sum+r.sum := partitionSum u v
  have c1 : (u.length+1)*q.sum ≤ (v.length+1)*u.sum :=
    Nat.le_trans (Nat.mul_le_mul_left _ leQ)
      (Nat.mul_le_mul_right _ (by omega))
  have c2 : (v.length-u.length)*x ≤ (u.length+1)*r.sum := by
    apply Nat.le_of_add_le_add_right (b:=(v.length+1)*u.sum)
    rw [e,de,Nat.mul_add]
    omega
  have c3 : x ≤ (v.length-u.length)*x := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right x (show 1≤v.length-u.length by omega)
  refine ⟨u.length,hu.length_le,?_⟩
  exact Nat.le_trans c3 (Nat.le_trans c2 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ rvMax))

private theorem product_le_quarter (a b : Nat) : a*b ≤ (a+b)^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  have forward (c d : Nat) : c*(c+d)*4 ≤ (c+(c+d))^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm d c]
    omega
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact forward a d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [Nat.mul_comm (b+d) b,Nat.add_comm (b+d) b] using forward b d

/-- A uniform generous insertion bound, quadratic rather than depending on
    the number of mean pairs. It is not claimed sharp.
    For seven points it says that appending beyond 16 times the maximum is safe. -/
theorem goodBeyondQuarter (s : List Nat) (W x : Nat) (nd : s.Nodup)
    (good : Good s) (upper : ∀ i∈s,i≤W)
    (far : max (s.length+1) ((s.length+1)^2/4)*W < x) : Good (x::s) := by
  have h0 := Nat.le_max_left (s.length+1) ((s.length+1)^2/4)
  have h1 := Nat.le_max_right (s.length+1) ((s.length+1)^2/4)
  have f : x∉s := by
    intro hx
    have b := upper x hx
    have c := Nat.mul_le_mul_right W (show 1≤s.length+1 by omega)
    rw [Nat.one_mul] at c
    have d := Nat.mul_le_mul_right W h0
    omega
  apply (insertion_iff f good).mpr
  refine ⟨?_,?_⟩
  · intro bad
    have c := forbiddenMixed_le upper bad
    have d := Nat.mul_le_mul_right W h0
    omega
  · intro bad
    obtain ⟨k,kl,e⟩ := forbiddenTwoNew_le nd upper bad
    have p := product_le_quarter (k+1) (s.length-k)
    rw [show k+1+(s.length-k)=s.length+1 by omega] at p
    have c := Nat.mul_le_mul_right W (Nat.le_trans p h1)
    omega

end A259544BatchInsertV1
#print axioms A259544BatchInsertV1.forbiddenMixed_le
#print axioms A259544BatchInsertV1.forbiddenTwoNew_le
#print axioms A259544BatchInsertV1.goodBeyondQuarter

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace A259544QuickWitnessV1
open PackedOuterEightV1 (Good paint block keys keys_subparts parts subparts mem_subparts)

private theorem mark (i j : Nat) : (1 <<< i).testBit j = decide (i=j) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

theorem nonzeroPaint {r u m : Nat} {p : List (Nat×Nat)}
    (ok : paint r u p m ≠ 0) :
    (keys r u p).Nodup ∧ ∀ j ∈ keys r u p, m.testBit j = false := by
  induction p generalizing m with
  | nil => simp [keys]
  | cons a p ih =>
    obtain ⟨k,s⟩ := a
    by_cases e : r+k=0
    · simp only [paint,e,beq_self_eq_true,cond_true] at ok
      rw [keys,if_pos e]
      exact ih ok
    · let i := MeanSlots8V1.code (u+s) (r+k)
      have eb : (r+k == 0) = false := by
        cases hh : (r+k == 0) with
        | false => rfl
        | true => exact (e (beq_iff_eq.mp hh)).elim
      simp only [paint,eb,cond_false] at ok
      change (bif (m &&& (1<<<i)) == 0 then paint r u p (m ||| (1<<<i)) else 0) ≠ 0 at ok
      have inter : (m &&& (1<<<i)) = 0 := by
        by_cases z : (m &&& (1<<<i)) = 0
        · exact z
        · have b : ((m &&& (1<<<i)) == 0) = false := by simp [z]
          rw [b,cond_false] at ok
          contradiction
      rw [beq_iff_eq.mpr inter,cond_true] at ok
      have next := ih ok
      have new : m.testBit i = false := by
        have q := congrArg (fun n => Nat.testBit n i) inter
        simpa [Nat.testBit_and,mark] using q
      have ni : i ∉ keys r u p := by
        intro hi
        have q := next.2 i hi
        simp [Nat.testBit_or] at q
      rw [keys,if_neg e]
      change (i :: keys r u p).Nodup ∧ ∀ j∈i::keys r u p,m.testBit j=false
      refine ⟨List.nodup_cons.mpr ⟨ni,next.1⟩,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | tail
      · exact new
      · have q := next.2 j tail
        rw [Nat.testBit_or,Bool.or_eq_false_iff] at q
        exact q.1

theorem good_of_nonzero_block (s : List Nat) (l : s.length≤8)
    (ok : block (parts s) 0 0 ≠ 0) : Good s := by
  have k := (nonzeroPaint ok).1
  rw [keys_subparts] at k
  simp only [Nat.zero_add] at k
  let S := (subparts s).filter fun a => a.length != 0
  let f := fun a : List Nat => MeanSlots8V1.code a.sum a.length
  have kn : (S.map f).Nodup := k
  have hpair : S.Pairwise (fun a b => f a ≠ f b) := List.pairwise_map.mp kn
  have hp := List.pairwise_iff_getElem.mp hpair
  intro u v hu hv up vp crossed
  have mk (w : List Nat) (hw : w.Sublist s) (pos : 0<w.length) : w∈S :=
    List.mem_filter.mpr ⟨(mem_subparts _ _).mpr hw,bne_iff_ne.mpr (by omega)⟩
  have uv : f u=f v :=
    (MeanSlots8V1.code_eq_iff _ _ _ _ up vp (Nat.le_trans hu.length_le l)
      (Nat.le_trans hv.length_le l)).mpr crossed
  obtain ⟨i,hi,wi⟩ := List.getElem_of_mem (mk _ hu up)
  obtain ⟨j,hj,wj⟩ := List.getElem_of_mem (mk _ hv vp)
  rcases Nat.lt_trichotomy i j with hlt | ee | hgt
  · exact ((hp i j hi hj hlt) (by rw [wi,wj,uv])).elim
  · subst j
    exact wi.symm.trans wj
  · exact ((hp j i hj hi hgt) (by rw [wi,wj,uv])).elim

theorem upper215 : Good [1,5,10,16,45,67,75,215] := by
  apply good_of_nonzero_block _ (by decide)
  decide +kernel

end A259544QuickWitnessV1

namespace A259544BatchInsertV1

def rise (high : Nat→Bool) (T x : Nat) : Nat := bif high x then x+T else x

def marked (high : Nat→Bool) : List Nat → Nat
  | [] => 0
  | a::s => bif high a then marked high s+1 else marked high s

private theorem sumRise (high : Nat→Bool) (T : Nat) (s : List Nat) :
    (s.map (rise high T)).sum = s.sum + T*marked high s := by
  induction s with
  | nil => simp [marked]
  | cons a t ih =>
    cases h : high a <;> simp [rise,marked,h,Nat.mul_succ,ih] <;> omega

/-- A two-cluster realization remains legal after a large translation of
    either cluster. Different slopes cannot meet because the offset
    cross-products have smaller magnitude than the translation. -/
theorem goodAfterClusterShift {s : List Nat} {W T : Nat}
    (high : Nat→Bool) (g : Good s) (hi : ∀ x∈s,x≤W)
    (big : W*s.length*s.length<T) : Good (s.map (rise high T)) := by
  intro u v pu pv up vp eq
  obtain ⟨a,ha,rfl⟩ := List.sublist_map_iff.mp pu
  obtain ⟨b,hb,rfl⟩ := List.sublist_map_iff.mp pv
  simp only [List.length_map] at up vp
  have bounded (s1 s2 : List Nat) (h1 : s1.Sublist s) (h2 : s2.Sublist s) :
      s1.sum*s2.length ≤ W*s.length*s.length := by
    have bd := sumBound (s:=s1) (W:=W) (fun x hx => hi x (h1.subset hx))
    have p := Nat.le_trans bd (Nat.mul_le_mul_right W h1.length_le)
    calc
      _ ≤ (s.length*W)*s2.length := Nat.mul_le_mul_right _ p
      _ ≤ (s.length*W)*s.length := Nat.mul_le_mul_left _ h2.length_le
      _ = _ := by ac_rfl
  have ab := bounded a b ha hb
  have ba := bounded b a hb ha
  simp only [List.length_map,sumRise,Nat.add_mul,Nat.mul_assoc] at eq
  have c : marked high a*b.length = marked high b*a.length := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro gt
      have p := Nat.mul_le_mul_left T
        (show marked high b*a.length+1 ≤ marked high a*b.length by omega)
      rw [Nat.mul_add,Nat.mul_one] at p
      omega
    · apply Nat.le_of_not_gt
      intro gt
      have p := Nat.mul_le_mul_left T
        (show marked high a*b.length+1 ≤ marked high b*a.length by omega)
      rw [Nat.mul_add,Nat.mul_one] at p
      omega
  rw [c] at eq
  exact congrArg (List.map (rise high T)) (g _ _ ha hb up vp (Nat.add_right_cancel eq))

def clusteredSeven (T : Nat) : List Nat :=
  [1,3,13,T+16,T+51,T+71,T+75]

theorem clusteredSeven_good (T : Nat) (large : 3676 ≤ T) : Good (clusteredSeven T) := by
  have initial : Good [1,3,13,16,51,71,75] :=
    A259544QuickWitnessV1.good_of_nonzero_block _ (by decide) (by decide +kernel)
  let markHi : Nat → Bool := fun a => decide (15<a)
  have G := goodAfterClusterShift (W:=75) (T:=T) markHi initial (by simp) (by change 3675<T; omega)
  simpa [rise,clusteredSeven,markHi,Nat.add_comm] using G

/-- A concrete obstruction at 16 times the maximum minus 433. It shows
    asymptotic tightness of the preceding safe-insertion coefficient 16
    for seven old points. This concerns a guarantee for *every* extra point,
    not the minimum good insertion for any fixed support. -/
theorem high_gap_obstruction (T : Nat) (large : 3676 ≤ T) :
    Good (clusteredSeven T) ∧ T+75 < 16*T+767 ∧
      16*T+767 = 16*(T+75)-433 ∧ ¬ Good ((16*T+767)::clusteredSeven T) := by
  have g := clusteredSeven_good T large
  refine ⟨g, by omega, by omega, ?_⟩
  have fresh : 16*T+767 ∉ clusteredSeven T := by
    simp only [clusteredSeven,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have u : ([1,3,13] : List Nat).Sublist (clusteredSeven T) :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
  have v : ([T+16,T+51,T+71,T+75] : List Nat).Sublist (clusteredSeven T) :=
    .cons _ (.cons _ (.cons _ (List.Sublist.refl _)))
  have ht : twoNew (clusteredSeven T) (16*T+767) := by
    refine ⟨_,_,u,v,by change 3 < 4; decide,?_⟩
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
    omega
  exact fun p => (insertion_iff fresh g).mp p |>.2 ht

end A259544BatchInsertV1
#print axioms A259544BatchInsertV1.goodAfterClusterShift
#print axioms A259544BatchInsertV1.clusteredSeven_good
#print axioms A259544BatchInsertV1.high_gap_obstruction
