
namespace CubicBandBounds

open CubicLaurentWindow CubicCapacity Lean.Grind

def positiveDegrees : List Nat→List Nat
  | [] => []
  | 0::xs => positiveDegrees xs
  | (k+1)::xs => k::positiveDegrees xs

theorem positive_degrees_member (a : Nat) (xs : List Nat) :
    a∈positiveDegrees xs ↔ a+1∈xs := by
  induction xs with
  | nil => simp [positiveDegrees]
  | cons h ts ih =>
    cases h with
    | zero => simp [positiveDegrees,ih]
    | succ h => simp [positiveDegrees,ih]

theorem positive_degrees_count (a : Nat) (xs : List Nat) :
    (positiveDegrees xs).count a=xs.count (a+1) := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    cases h with
    | zero => simp [positiveDegrees,ih]
    | succ h => simp [positiveDegrees,List.count_cons,ih]

theorem positive_degrees_length_sum (xs : List Nat) :
    (positiveDegrees xs).length+xs.count 0=xs.length ∧
    (positiveDegrees xs).sum+(positiveDegrees xs).length=xs.sum := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases a with
    | zero => simp only [positiveDegrees,List.count_cons_self,List.length_cons,List.sum_cons,Nat.zero_add]; omega
    | succ a =>
      simp only [positiveDegrees,List.count_cons_of_ne (Nat.succ_ne_zero a),List.length_cons,List.sum_cons]
      omega

theorem multiplicity_minimum_weight (L K : Nat) (xs : List Nat)
    (hb : ∀ x∈xs,x<K) (hm : ∀ x,xs.count x≤L) :
    xs.length^2≤2*L*xs.sum+L*xs.length := by
  induction K generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xx => exact False.elim (Nat.not_lt_zero _ (hb x List.mem_cons_self))
  | succ K ih =>
    let ys := positiveDegrees xs
    let n := ys.length
    let q := xs.count 0
    have hq : q≤L := hm 0
    have hy := ih ys (fun x hx=>by
      have b := hb (x+1) ((positive_degrees_member x xs).mp hx)
      omega) (fun x=>by rw [show ys.count x=xs.count (x+1) from positive_degrees_count x xs]; exact hm _)
    have hs := positive_degrees_length_sum xs
    change n+q=xs.length ∧ ys.sum+n=xs.sum at hs
    change n^2≤2*L*ys.sum+L*n at hy
    rw [←hs.1,←hs.2]
    have id : 2*L*(ys.sum+n)+L*(n+q) =
        (2*L*ys.sum+L*n)+2*L*n+L*q := by grind only
    rw [id]
    have hl : 2*n*q+q*q≤2*L*n+L*q := by
      have b := Nat.mul_le_mul_right q hq
      have a' : (2*n)*L=2*L*n := by ac_rfl
      have a'' := Nat.mul_le_mul_left (2*n) hq
      rw [a'] at a''
      omega
    have sq : (n+q)^2 = n^2+2*n*q+q*q := by grind only
    omega

def span (m R S : Nat) : Nat := (R-1)*m+(S-1)

def leftTail (m W h : Nat) (p : Nat×Nat) : Bool :=
  decide (40*(p.1*m+p.2)+h*W < 20*W)

def rightTail (m W h : Nat) (p : Nat×Nat) : Bool :=
  decide (20*W+h*W < 40*(p.1*m+p.2))

def band (m W h : Nat) (xs : List (Nat×Nat)) : List (Nat×Nat) :=
  xs.filter fun p => !(leftTail m W h p || rightTail m W h p)

def reflect (R S : Nat) (p : Nat×Nat) : Nat×Nat :=
  (R-1-p.1,S-1-p.2)

def tailCap (m W h : Nat) : Nat := ((20-h)*W)/(40*m)

theorem reflected_coordinate (m R S : Nat) (p : Nat×Nat) (hr : p.1<R) (hw : p.2<S) :
    p.1*m+p.2+(reflect R S p).1*m+(reflect R S p).2=span m R S := by
  have z : p.1+(R-1-p.1)=R-1 := by omega
  have w : p.2+(S-1-p.2)=S-1 := by omega
  have zr := congrArg (fun x:Nat=>x*m) z
  change (p.1+(R-1-p.1))*m=(R-1)*m at zr
  rw [Nat.add_mul] at zr
  unfold reflect span
  simp only at *
  omega

theorem left_tail_small (m W h : Nat) (p : Nat×Nat) (hm : 0<m) (hh : h≤20)
    (ht : leftTail m W h p=true) : p.1<tailCap m W h+1 := by
  have t : 40*(p.1*m+p.2)+h*W<20*W := _root_.of_decide_eq_true ht
  have w : (20-h)*W+h*W=20*W := by rw [←Nat.add_mul,Nat.sub_add_cancel hh]
  have u : 40*(p.1*m+p.2)=p.1*(40*m)+40*p.2 := by grind only
  have le : p.1*(40*m)≤(20-h)*W := by omega
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hm)).mpr le)

theorem reflect_right_tail (m R S h : Nat) (p : Nat×Nat) (hr : p.1<R) (hw : p.2<S)
    (ht : rightTail m (span m R S) h p=true) :
    leftTail m (span m R S) h (reflect R S p)=true := by
  have eq := reflected_coordinate m R S p hr hw
  have t : 20*span m R S+h*span m R S<40*(p.1*m+p.2) := _root_.of_decide_eq_true ht
  apply decide_eq_true_eq.mpr
  change 40*((reflect R S p).1*m+(reflect R S p).2)+h*span m R S<20*span m R S
  omega

theorem left_tail_census (m R S h : Nat) (xs : List (Nat×Nat)) (hnd : xs.Nodup)
    (hm : 0<m) (hh : h≤20) (hrect : ∀ p∈xs,p.1<R ∧ p.2<S) :
    (xs.filter (leftTail m (span m R S) h)).length≤(tailCap m (span m R S) h+1)*S := by
  let ys := xs.filter (leftTail m (span m R S) h)
  have nd : ys.Nodup := hnd.filter _
  have sub : ys ⊆ rect (tailCap m (span m R S) h+1) S := by
    intro p h
    obtain ⟨e,t⟩ := List.mem_filter.mp h
    exact (rect_member _ _ _ _).mpr ⟨left_tail_small _ _ _ p hm hh t,(hrect p e).2⟩
  have zz := nd.length_le_of_subset sub
  simpa only [ys,rect_length] using zz

theorem right_tail_census (m R S h : Nat) (xs : List (Nat×Nat)) (hnd : xs.Nodup)
    (hm : 0<m) (hh : h≤20) (hrect : ∀ p∈xs,p.1<R ∧ p.2<S) :
    (xs.filter (rightTail m (span m R S) h)).length≤(tailCap m (span m R S) h+1)*S := by
  let ys := xs.filter (rightTail m (span m R S) h)
  let zs := ys.map (reflect R S)
  have nd : ys.Nodup := hnd.filter _
  have nd' : zs.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb no e => no ?_) (List.nodup_iff_pairwise_ne.mp nd)
    have ar := hrect a (List.mem_filter.mp ha).1
    have br := hrect b (List.mem_filter.mp hb).1
    have a0 : R-1-a.1=R-1-b.1 := congrArg Prod.fst e
    have a1 : S-1-a.2=S-1-b.2 := congrArg Prod.snd e
    exact Prod.ext (by omega) (by omega)
  have sub : zs ⊆ rect (tailCap m (span m R S) h+1) S := by
    intro p hp
    obtain ⟨v,vh,rfl⟩ := List.mem_map.mp hp
    obtain ⟨h0,h1⟩ := List.mem_filter.mp vh
    obtain ⟨hr,hw⟩ := hrect v h0
    have z := reflect_right_tail m R S h v hr hw h1
    exact (rect_member _ _ _ _).mpr ⟨left_tail_small _ _ _ _ hm hh z,by change S-1-v.2<S; omega⟩
  simpa only [zs,ys,List.length_map,rect_length] using nd'.length_le_of_subset sub

theorem partition_band_census (m W h : Nat) (xs : List (Nat×Nat)) :
    xs.length≤(band m W h xs).length+(xs.filter (leftTail m W h)).length+
      (xs.filter (rightTail m W h)).length := by
  induction xs with
  | nil => simp [band]
  | cons p xs ih =>
    cases a : leftTail m W h p <;> cases b : rightTail m W h p <;>
      simp [band,a,b] at ih ⊢ <;> omega

theorem normalized_column_bands (m R S h : Nat) (xs : List (Nat×Nat)) (hnd : xs.Nodup)
    (hm : 0<m) (hR : 0<R) (hS : S≤m) (hh : h≤20) (hrect : ∀ p∈xs,p.1<R ∧ p.2<S) :
    20*xs.length≤20*(band m (span m R S) h xs).length+(20-h)*R*S+40*S := by
  let W := span m R S
  let d := tailCap m W h
  have t0 := left_tail_census m R S h xs hnd hm hh hrect
  have t1 := right_tail_census m R S h xs hnd hm hh hrect
  have sep := partition_band_census m W h xs
  change (xs.filter (leftTail m W h)).length≤(d+1)*S at t0
  change (xs.filter (rightTail m W h)).length≤(d+1)*S at t1
  have u : xs.length≤(band m W h xs).length+2*((d+1)*S) := by omega
  have u20 := Nat.mul_le_mul_left 20 u
  have ue : (20:Nat)*((band m W h xs).length+2*((d+1)*S)) =
      20*(band m W h xs).length+40*d*S+40*S := by grind only
  rw [ue] at u20
  have ed : (40*m)*d≤(20-h)*W := by
    unfold d tailCap
    exact Nat.mul_div_le _ _
  have ww : W≤R*m := by
    have rlt : R-1+1=R := by omega
    have re : (R-1)*m+m=R*m := by
      have e0 := congrArg (fun k : Nat => k*m) rlt
      change (R-1+1)*m=R*m at e0
      simpa only [Nat.add_mul,Nat.one_mul] using e0
    unfold W span
    omega
  have wr := Nat.mul_le_mul_left (20-h) ww
  have es := Nat.mul_le_mul_right S (Nat.le_trans ed wr)
  have es' : (40*d*S)*m≤((20-h)*R*S)*m := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using es
  have ds := Nat.le_of_mul_le_mul_right es' hm
  change 20*xs.length≤20*(band m W h xs).length+(20-h)*R*S+40*S
  omega

theorem actual_selected_column_bands {N : Nat} (m R S h : Nat) (cols : Fin N→Fin R×Fin S)
    (inj : Function.Injective cols) (hm : 0<m) (hR : 0<R) (hS : S≤m) (hh : h≤20) :
    let xs := colPairs (fun i=>(cols i).1.val) (fun i=>(cols i).2.val)
    20*N≤20*(band m (span m R S) h xs).length+(20-h)*R*S+40*S := by
  let r := fun i => (cols i).1.val
  let w := fun i => (cols i).2.val
  have fi : Function.Injective (fun i=>(r i,w i)) := by
    intro i j eq
    exact inj (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
  have nd := pair_list_nodup r w fi
  have z := normalized_column_bands m R S h (colPairs r w) nd hm hR hS hh (by
    intro p mem
    obtain ⟨j,jh,rfl⟩ := List.mem_map.mp mem
    exact ⟨(cols j).1.isLt,(cols j).2.isLt⟩)
  simpa only [colPairs,List.length_map,List.length_finRange,r,w] using z


theorem quotient_degree_count {K L : Nat} (hL : 0<L) (ids : List (Fin (K*L)))
    (hd : ids.Nodup) (k : Nat) : (ids.map (fun i=>i.val/L)).count k≤L := by
  let bs := ids.filter (fun i=>i.val/L == k)
  let cs := bs.map (fun i=>i.val%L)
  have bnd : bs.Nodup := hd.filter _
  have cnd : cs.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj ne e => ne ?_) (List.nodup_iff_pairwise_ne.mp bnd)
    have ai : i.val/L=k := beq_iff_eq.mp (List.mem_filter.mp hi).2
    have aj : j.val/L=k := beq_iff_eq.mp (List.mem_filter.mp hj).2
    have u := Nat.mod_add_div i.val L
    have v := Nat.mod_add_div j.val L
    rw [ai] at u
    rw [aj] at v
    change i.val%L=j.val%L at e
    apply Fin.ext
    omega
  have inc : cs ⊆ List.range L := by
    intro d h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (Nat.mod_lt _ hL)
  have nn := cnd.length_le_of_subset inc
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  simpa only [cs,bs,List.length_map,List.length_range,Function.comp_def] using nn

theorem actual_subset_degree_weight {K L : Nat} (hL : 0<L) (ids : List (Fin (K*L)))
    (hd : ids.Nodup) :
    ids.length^2≤2*L*(ids.map (fun i=>i.val/L)).sum+L*ids.length := by
  have wb : ∀ k∈ids.map (fun i=>i.val/L),k<K := by
    intro k h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact (Nat.div_lt_iff_lt_mul hL).mpr j.isLt
  simpa only [List.length_map] using multiplicity_minimum_weight L K
    (ids.map (fun i=>i.val/L)) wb (quotient_degree_count hL ids hd)

def centralRows {N R S : Nat} (cols : Fin N→Fin R×Fin S) (m h : Nat) : List (Fin N) :=
  (List.finRange N).filter fun i =>
    let p : Nat×Nat := ((cols i).1.val,(cols i).2.val)
    !(leftTail m (span m R S) h p || rightTail m (span m R S) h p)

/-- The two integer estimates applied to the very same selected and
    row-labeled columns. A permutation of the columns can be composed into cols. -/
theorem actual_selected_band_weights {K L R S : Nat} (hL : 0<L) (m h : Nat)
    (cols : Fin (K*L)→Fin R×Fin S) (inj : Function.Injective cols)
    (hm : 0<m) (hR : 0<R) (hS : S≤m) (hh : h≤20) :
    let ids := centralRows cols m h
    20*(K*L)≤20*ids.length+(20-h)*R*S+40*S ∧
    ids.length^2≤2*L*(ids.map (fun i=>i.val/L)).sum+L*ids.length := by
  let ids := centralRows cols m h
  have nd : ids.Nodup := (List.nodup_finRange _).filter _
  refine ⟨?_,actual_subset_degree_weight hL ids nd⟩
  have q := actual_selected_column_bands m R S h cols inj hm hR hS hh
  simpa only [band,colPairs,List.filter_map,Function.comp_def,List.length_map,ids,centralRows] using q

#print axioms quotient_degree_count
#print axioms actual_subset_degree_weight
#print axioms actual_selected_band_weights


theorem actual_band_membership (m W h : Nat) (xs : List (Nat×Nat)) (p : Nat×Nat) :
    p∈band m W h xs ↔ p∈xs ∧
       20*((2*(p.1*m+p.2)-W)+(W-2*(p.1*m+p.2)))≤h*W := by
  let u := p.1*m+p.2
  simp only [band,List.mem_filter,Bool.not_eq_true',Bool.or_eq_false_iff,leftTail,rightTail,
    decide_eq_false_iff_not,Nat.not_lt]
  change (p∈xs ∧ 20*W≤40*u+h*W ∧ 40*u≤20*W+h*W) ↔
    (p∈xs ∧ 20*((2*u-W)+(W-2*u))≤h*W)
  by_cases c : W≤2*u
  · have w : W-2*u=0 := Nat.sub_eq_zero_of_le c
    rw [w,Nat.add_zero]
    constructor
    · rintro ⟨hp,hl,hr⟩; exact ⟨hp,by omega⟩
    · rintro ⟨hp,hh⟩; exact ⟨hp,by omega,by omega⟩
  · have w : 2*u-W=0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge c))
    rw [w,Nat.zero_add]
    constructor
    · rintro ⟨hp,hl,hr⟩; exact ⟨hp,by omega⟩
    · rintro ⟨hp,hh⟩; exact ⟨hp,by omega,by omega⟩

#print axioms actual_band_membership

end CubicBandBounds

#print axioms CubicBandBounds.positive_degrees_member
#print axioms CubicBandBounds.positive_degrees_count
#print axioms CubicBandBounds.positive_degrees_length_sum
#print axioms CubicBandBounds.multiplicity_minimum_weight
#print axioms CubicBandBounds.reflected_coordinate
#print axioms CubicBandBounds.left_tail_small
#print axioms CubicBandBounds.reflect_right_tail
#print axioms CubicBandBounds.left_tail_census
#print axioms CubicBandBounds.right_tail_census
#print axioms CubicBandBounds.partition_band_census
#print axioms CubicBandBounds.normalized_column_bands
#print axioms CubicBandBounds.actual_selected_column_bands
