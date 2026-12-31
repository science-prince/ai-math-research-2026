import Init

namespace Cubic645Quantile

def floorPrefix (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => floorPrefix s n + n/s

def corrected (n s r : Int) : Int :=
  n*n-s*n+r*(s-r)

private theorem ordinary_step (n s r : Int) :
    corrected (n+1) s (r+1) = corrected n s r + 2*(n-r) := by
  unfold corrected
  grind only

private theorem wrap_step (n s : Int) :
    corrected (n+1) s 0 = corrected n s (s-1) + 2*(n-(s-1)) := by
  unfold corrected
  grind only

theorem floorPrefix_eq_rangeSum (s n : Nat) :
    floorPrefix s n=((List.range n).map (fun j=>j/s)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [floorPrefix,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ih]

theorem floorPrefix_identity (s n : Nat) (hs : 0<s) :
    2*(s:Int)*(floorPrefix s n:Int) =
      corrected (n:Int) (s:Int) (↑(n%s : Nat):Int) := by
  induction n with
  | zero => simp [floorPrefix,corrected]
  | succ n ih =>
    have qn : (s:Int)*↑(n/s : Nat)+↑(n%s : Nat)=(n:Int) := by
      simpa only [Int.natCast_add,Int.natCast_mul] using
        congrArg (fun v : Nat => (v:Int)) (Nat.div_add_mod n s)
    have hmod : (n+1)%s=(n%s+1)%s := (Nat.mod_add_mod n s 1).symm
    change 2*(s:Int)*↑(floorPrefix s n+n/s : Nat) =
      corrected (↑(n+1 : Nat):Int) (s:Int) (↑((n+1)%s : Nat):Int)
    simp only [Int.natCast_add,Int.natCast_one]
    calc
      _ = 2*(s:Int)*(floorPrefix s n:Int) + 2*((n:Int)-(↑(n%s : Nat):Int)) := by
        rw [←qn]
        grind only
      _ = corrected (n:Int) (s:Int) (↑(n%s : Nat):Int) +
            2*((n:Int)-(↑(n%s : Nat):Int)) := by rw [ih]
      _ = _ := by
        by_cases hc : n%s+1<s
        · have eq : (n+1)%s=n%s+1 := hmod.trans (Nat.mod_eq_of_lt hc)
          rw [eq,Int.natCast_add_one]
          exact (ordinary_step (n:Int) (s:Int) (↑(n%s : Nat):Int)).symm
        · have hm := Nat.mod_lt n hs
          have eq0 : n%s+1=s := by omega
          have eq : (n+1)%s=0 := by rw [hmod,eq0,Nat.mod_self]
          have z : (↑(n%s : Nat):Int)=(s:Int)-1 := by omega
          rw [eq,Int.natCast_zero,z]
          exact (wrap_step (n:Int) (s:Int)).symm

theorem floorPrefix_lower (s n : Nat) (hs : 0<s) :
    (n:Int)*(n:Int)-(s:Int)*(n:Int) ≤ 2*(s:Int)*(floorPrefix s n:Int) := by
  rw [floorPrefix_identity s n hs]
  unfold corrected
  have r0 : (0:Int) ≤ (↑(n%s : Nat):Int) := by omega
  have r1 : (0:Int) ≤ (s:Int)-(↑(n%s : Nat):Int) := by
    have h := Nat.mod_lt n hs
    omega
  have prod := Int.mul_nonneg r0 r1
  omega

def stripBound (r s n : Int) : Int := n*r*s-n*n

theorem six_strip_capacity (r s k a b c : Int)
    (haP : s*a≤stripBound r s k) (haN : -(s*a)≤stripBound r s k)
    (hbP : s*b≤stripBound r s (2*k)) (hbN : -(s*b)≤stripBound r s (2*k))
    (hcP : s*c≤stripBound r s (3*k)) (hcN : -(s*c)≤stripBound r s (3*k)) :
    s*(2*a+2*b+c) ≤ 9*k*r*s-19*k*k ∧ -(s*(2*a+2*b+c)) ≤ 9*k*r*s-19*k*k := by
  have ec : 2*stripBound r s k+2*stripBound r s (2*k)+stripBound r s (3*k) =
      9*k*r*s-19*k*k := by unfold stripBound; grind only
  have ed : s*(2*a+2*b+c)=2*(s*a)+2*(s*b)+s*c := by grind only
  rw [ed,←ec]
  constructor <;> omega

#print axioms floorPrefix_eq_rangeSum
#print axioms floorPrefix_identity
#print axioms floorPrefix_lower
#print axioms six_strip_capacity

end Cubic645Quantile

namespace Cubic645Occupancy

def prefixCount (xs : List Nat) (d : Nat) : Nat :=
  xs.countP (fun x=>decide (x<d))

def deficit (d : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun x=>d-x)).sum

theorem prefixCount_succ (xs : List Nat) (d : Nat) :
    prefixCount xs (d+1)=prefixCount xs d+xs.count d := by
  unfold prefixCount
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.count_cons,ih]
    by_cases lt : x<d
    · have lt' : x<d+1 := by omega
      have ne : x≠d := by omega
      simp [lt,lt',ne] <;> omega
    · by_cases eq : x=d
      · subst x
        simp <;> omega
      · have lt' : ¬x<d+1 := by omega
        simp [lt,lt',eq]

theorem prefix_capacity (xs : List Nat) (d s : Nat)
    (cap : ∀ j, xs.count j≤s) : prefixCount xs d≤d*s := by
  induction d with
  | zero => simp [prefixCount]
  | succ d ih =>
    rw [prefixCount_succ,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih (cap d)

theorem deficit_succ (xs : List Nat) (d : Nat) :
    deficit (d+1) xs=deficit d xs+prefixCount xs (d+1) := by
  unfold deficit prefixCount
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.countP_cons,ih]
    by_cases h : x<d+1 <;> simp [h] <;> omega

theorem support_integral (xs : List Nat) (d : Nat) :
    d*xs.length≤xs.sum+deficit d xs := by
  unfold deficit
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

private theorem deficit_zero (xs : List Nat) : deficit 0 xs=0 := by
  unfold deficit
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.zero_sub,Nat.zero_add]
    simpa only [Nat.zero_sub] using ih

theorem twice_deficit_bound (xs : List Nat) (d s : Nat)
    (cap : ∀ j, xs.count j≤s) : 2*deficit d xs≤s*d*(d+1) := by
  induction d with
  | zero => simp [deficit_zero]
  | succ d ih =>
    have pre := prefix_capacity xs (d+1) s cap
    have ec : s*(d+1)*((d+1)+1)=s*d*(d+1)+2*((d+1)*s) := by grind only
    rw [deficit_succ,ec]
    omega

theorem cap_sum_corrected (s : Nat) (xs : List Nat) (hs : 0<s)
    (cap : ∀ j, xs.count j≤s) :
    Cubic645Quantile.corrected (xs.length:Int) (s:Int) (↑(xs.length%s : Nat):Int)
      ≤2*(s:Int)*(xs.sum:Int) := by
  let S : Int := s
  let N : Int := xs.length
  let D : Int := (↑(xs.length/s : Nat):Int)
  let U : Int := (↑(xs.length%s : Nat):Int)
  let sum : Int := xs.sum
  let Qd : Int := deficit (xs.length/s) xs
  change Cubic645Quantile.corrected N S U ≤ 2*S*sum
  have hS : 0≤S := by dsimp only [S]; omega
  have hU : 0≤U := by dsimp only [U]; omega
  have Ucap : 0≤S-U := by
    have hh := Nat.mod_lt xs.length hs
    dsimp only [S,U]
    omega
  have qn : N=S*D+U := by
    simpa only [N,S,D,U,Int.natCast_add,Int.natCast_mul] using
      (congrArg (fun w : Nat => (w:Int)) (Nat.div_add_mod xs.length s)).symm
  have support : D*N≤sum+Qd := by
    simpa only [D,N,sum,Qd,Int.natCast_add,Int.natCast_mul] using
      Int.ofNat_le.mpr (support_integral xs (xs.length/s))
  have two : ((2:Nat):Int)=2 := by decide
  have dcap : 2*Qd≤S*D*(D+1) := by
    simpa only [S,D,Qd,Int.natCast_add,Int.natCast_mul,Int.natCast_one,two] using
      Int.ofNat_le.mpr (twice_deficit_bound xs (xs.length/s) s cap)
  have p1 := Int.mul_le_mul_of_nonneg_left support (show 0≤2*S by omega)
  have p2 := Int.mul_le_mul_of_nonneg_left dcap hS
  have mulsum : 2*S*(sum+Qd)=2*S*sum+S*(2*Qd) := by grind only
  rw [mulsum] at p1
  have bound : 2*S*(D*N)-S*(S*D*(D+1))≤2*S*sum := by omega
  have alg : 2*S*(D*N)-S*(S*D*(D+1))=Cubic645Quantile.corrected N S U := by
    rw [qn]
    unfold Cubic645Quantile.corrected
    grind only
  rwa [alg] at bound

theorem cap_sum_ge_floorPrefix (s : Nat) (xs : List Nat) (hs : 0<s)
    (cap : ∀ j, xs.count j≤s) : Cubic645Quantile.floorPrefix s xs.length≤xs.sum := by
  have h := cap_sum_corrected s xs hs cap
  rw [←Cubic645Quantile.floorPrefix_identity s xs.length hs] at h
  have hS : (0:Int)<2*(s:Int) := by omega
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_left h hS)

#print axioms prefixCount_succ
#print axioms prefix_capacity
#print axioms deficit_succ
#print axioms support_integral
#print axioms twice_deficit_bound
#print axioms cap_sum_corrected
#print axioms cap_sum_ge_floorPrefix

end Cubic645Occupancy

namespace Cubic645SelectedStrips

open Cubic645Occupancy

theorem fst_count_cap (s : Nat) (cols : List (Nat×Nat))
    (nd : cols.Nodup) (bounds : ∀ p∈cols, p.2<s) (r : Nat) :
    (cols.map Prod.fst).count r≤s := by
  let fiber := cols.filter (fun p=>p.1==r)
  let ws := fiber.map Prod.snd
  have same : (cols.map Prod.fst).count r=ws.length := by
    simp only [List.count_eq_length_filter,List.filter_map,List.length_map,ws,fiber,Function.comp_def]
  have nf : fiber.Nodup := List.Pairwise.filter _ nd
  have nw : ws.Nodup := by
    unfold ws List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nf
    intro a b ha hb ne he
    have a1 : a.1=r := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have b1 : b.1=r := beq_iff_eq.mp (List.mem_filter.mp hb).2
    exact ne (Prod.ext (a1.trans b1.symm) he)
  have hsub : ws ⊆ List.range s := by
    intro w hw
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hw
    rw [←e,List.mem_range]
    exact bounds p (List.mem_filter.mp hp).1
  have h := nw.length_le_of_subset hsub
  rwa [same,←List.length_range (n:=s)]

theorem injected_projection_cap {n r s : Nat}
    (cols : Fin n→Fin r×Fin s) (inj : Function.Injective cols)
    (is : List (Fin n)) (nis : is.Nodup) (a : Nat) :
    (is.map (fun i=>(cols i).1.val)).count a≤s := by
  let f := fun i : Fin n=>((cols i).1.val,(cols i).2.val)
  let v := is.map f
  have fi : Function.Injective f := by
    intro i j h
    apply inj
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have nv : v.Nodup := by
    unfold v List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h h'=>h (fi h')) nis
  have b : ∀ p∈v, p.2<s := by
    intro p hp
    obtain ⟨i,hi,e⟩:=List.mem_map.mp hp
    rw [←e]
    exact (cols i).2.isLt
  simpa only [v,f,List.map_map,Function.comp_def] using fst_count_cap s v nv b a

def reflect (r : Nat) (xs : List Nat) : List Nat :=
  xs.map (fun x=>r-1-x)

private theorem reflect_count_lt (r a : Nat) (ha : a<r) (xs : List Nat)
    (bounds : ∀ x∈xs, x<r) : (reflect r xs).count a=xs.count (r-1-a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := bounds x (List.mem_cons_self ..)
    have ht : ∀ z∈xs, z<r := fun z hz=>bounds z (List.mem_cons_of_mem _ hz)
    unfold reflect at ih ⊢
    rw [List.map_cons,List.count_cons,List.count_cons,ih ht]
    by_cases e : x=r-1-a
    · simp [e] <;> omega
    · have e' : r-1-x≠a := by omega
      simp [e,e']

theorem reflect_cap (r s : Nat) (hr : 0<r) (xs : List Nat)
    (bounds : ∀ x∈xs, x<r) (cap : ∀ x, xs.count x≤s) :
    ∀ a, (reflect r xs).count a≤s := by
  intro a
  by_cases ha : a<r
  · rw [reflect_count_lt r a ha xs bounds]
    exact cap _
  · have notin : a∉reflect r xs := by
      intro hm
      obtain ⟨w,hw,e⟩:=List.mem_map.mp hm
      omega
    rw [List.count_eq_zero_of_not_mem notin]
    exact Nat.zero_le _

theorem reflect_sum (r : Nat) (hr : 0<r) (xs : List Nat)
    (bounds : ∀ x∈xs, x<r) :
    ((reflect r xs).sum:Int)=(xs.length:Int)*((r:Int)-1)-(xs.sum:Int) := by
  unfold reflect
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bounds x (List.mem_cons_self ..)
    have ht : ∀ z∈xs, z<r := fun z hz=>bounds z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ]
    rw [ih ht]
    have hx1 : x≤r-1 := by omega
    rw [Int.natCast_sub hx1,Int.natCast_sub (show 1≤r by omega),Int.natCast_one]
    grind only

private theorem cap_sum_plain (s : Nat) (hs : 0<s) (xs : List Nat)
    (cap : ∀ j, xs.count j≤s) :
    (xs.length:Int)*(xs.length:Int)-(s:Int)*(xs.length:Int)≤2*(s:Int)*(xs.sum:Int) := by
  have low := Cubic645Quantile.floorPrefix_lower s xs.length hs
  have cc := Int.ofNat_le.mpr (cap_sum_ge_floorPrefix s xs hs cap)
  have mul := Int.mul_le_mul_of_nonneg_left cc (show (0:Int)≤2*(s:Int) by omega)
  omega

theorem strip_upper_bound (r s : Nat) (hr : 0<r) (hs : 0<s)
    (p n : List Nat) (eqLen : p.length=n.length)
    (pBounds : ∀ a∈p, a<r)
    (pCap : ∀ a, p.count a≤s) (nCap : ∀ a, n.count a≤s) :
    (s:Int)*((p.sum:Int)-(n.sum:Int))≤Cubic645Quantile.stripBound (r:Int) (s:Int) (p.length:Int) := by
  have pb := cap_sum_plain s hs (reflect r p) (reflect_cap r s hr p pBounds pCap)
  have nb := cap_sum_plain s hs n nCap
  have rp : (reflect r p).length=p.length := by simp [reflect]
  rw [rp] at pb
  rw [←eqLen] at nb
  have eq := reflect_sum r hr p pBounds
  let T : Int := p.length
  let R : Int := r
  let S : Int := s
  let P : Int := p.sum
  let N : Int := n.sum
  let F : Int := (reflect r p).sum
  change T*T-S*T≤2*S*F at pb
  change T*T-S*T≤2*S*N at nb
  change F=T*(R-1)-P at eq
  change S*(P-N)≤Cubic645Quantile.stripBound R S T
  have balance : 2*(S*(P-N))+2*S*F+2*S*N=2*S*(R-1)*T := by
    rw [eq]
    grind only
  have ringId : 2*Cubic645Quantile.stripBound R S T+(T*T-S*T)+(T*T-S*T)=2*S*(R-1)*T := by
    unfold Cubic645Quantile.stripBound
    grind only
  omega

theorem actual_strip_two_sided {n r s : Nat} (hr : 0<r) (hs : 0<s)
    (cols : Fin n→Fin r×Fin s) (inj : Function.Injective cols)
    (positives negatives : List (Fin n)) (pnd : positives.Nodup) (nnd : negatives.Nodup)
    (equal : positives.length=negatives.length) :
    let f := fun i : Fin n=>(cols i).1.val
    let v := ((positives.map f).sum:Int)-((negatives.map f).sum:Int)
    (s:Int)*v≤Cubic645Quantile.stripBound (r:Int) (s:Int) (positives.length:Int) ∧
    -((s:Int)*v)≤Cubic645Quantile.stripBound (r:Int) (s:Int) (positives.length:Int) := by
  let f := fun i : Fin n=>(cols i).1.val
  let p := positives.map f
  let n' := negatives.map f
  have bp : ∀ x∈p, x<r := by
    intro x h
    obtain ⟨i,hi,e⟩:=List.mem_map.mp h
    rw [←e]
    exact (cols i).1.isLt
  have bn : ∀ x∈n', x<r := by
    intro x h
    obtain ⟨i,hi,e⟩:=List.mem_map.mp h
    rw [←e]
    exact (cols i).1.isLt
  have pc := injected_projection_cap cols inj positives pnd
  have nc := injected_projection_cap cols inj negatives nnd
  have nn : p.length=n'.length := by simpa only [p,n',List.length_map]
  have L := strip_upper_bound r s hr hs p n' nn bp pc nc
  have U := strip_upper_bound r s hr hs n' p nn.symm bn nc pc
  simp only [p,n',List.length_map] at L U
  rw [←equal] at U
  constructor
  · exact L
  · have ex : -((s:Int)*((p.sum:Int)-(n'.sum:Int)))=(s:Int)*((n'.sum:Int)-(p.sum:Int)) := by
      grind only
    change -((s:Int)*((p.sum:Int)-(n'.sum:Int)))≤_
    rw [ex]
    exact U

#print axioms fst_count_cap
#print axioms injected_projection_cap
#print axioms reflect_cap
#print axioms reflect_sum
#print axioms strip_upper_bound
#print axioms actual_strip_two_sided

end Cubic645SelectedStrips

namespace Cubic645SixPhase

open Cubic645SelectedStrips Cubic645Quantile

private theorem fin_range_values (n : Nat) :
    (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range] <;> rfl

theorem six_phase_count (k : Nat) (p : Nat→Bool) :
    (List.range (k*6)).countP (fun i=>p (i%6))=k*(List.range 6).countP p := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (List.range ((k+1)*6)).countP (fun i=>p (i%6))=(k+1)*(List.range 6).countP p
    rw [Nat.add_mul,Nat.one_mul,List.range_add,List.countP_append,ih,List.countP_map]
    have er : (List.range 6).countP ((fun i=>p (i%6)) ∘ (fun i=>k*6+i)) =
        (List.range 6).countP p := by
      apply List.countP_congr
      intro i hi
      have il := List.mem_range.mp hi
      have hv : (k*6+i)%6=i := by omega
      simp only [Function.comp_def,hv]
    rw [er,Nat.add_mul,Nat.one_mul]

theorem six_phase_fin_count (k : Nat) (p : Nat→Bool) :
    ((List.finRange (k*6)).filter (fun i=>p (i.val%6))).length=k*(List.range 6).countP p := by
  have h := congrArg (fun l : List Nat=>l.countP (fun i=>p (i%6))) (fin_range_values (k*6))
  rw [List.countP_map] at h
  rw [←List.countP_eq_length_filter]
  exact h.trans (six_phase_count k p)

def phaseTop {I : Type} (j : Nat) (phase : I→Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (6-j≤phase i))

def phaseBottom {I : Type} (j : Nat) (phase : I→Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (phase i<j))

def phaseDelta {I : Type} (j : Nat) (phase coord : I→Nat) (xs : List I) : Int :=
  ((phaseTop j phase xs).map coord).sum - (((phaseBottom j phase xs).map coord).sum:Int)

def phaseWeighted {I : Type} (phase coord : I→Nat) (xs : List I) : Int :=
  (xs.map (fun i=>(2*(phase i:Int)-5)*(coord i:Int))).sum

theorem six_phase_decomp {I : Type} (phase coord : I→Nat) (xs : List I)
    (lt6 : ∀ i∈xs, phase i<6) :
    phaseWeighted phase coord xs =
      2*phaseDelta 1 phase coord xs+2*phaseDelta 2 phase coord xs+phaseDelta 3 phase coord xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := lt6 x (List.mem_cons_self ..)
    have step := ih (fun i hi=>lt6 i (List.mem_cons_of_mem _ hi))
    have split : phase x=0∨phase x=1∨phase x=2∨phase x=3∨phase x=4∨phase x=5 := by omega
    rcases split with h0|h0|h0|h0|h0|h0 <;>
      simp only [phaseWeighted,phaseDelta,phaseTop,phaseBottom,List.map_cons,List.sum_cons,
        List.filter_cons,h0,Int.natCast_add] at step ⊢ <;>
      simp <;> grind only

def canonicalPhase {n : Nat} (i : Fin n) : Nat := i.val%6

theorem canonical_top_count (k j : Nat) (h : j=1∨j=2∨j=3) :
    (phaseTop j canonicalPhase (List.finRange (k*6))).length=k*j := by
  unfold phaseTop canonicalPhase
  rw [six_phase_fin_count k (fun v=>decide (6-j≤v))]
  rcases h with rfl|rfl|rfl
  · have b : (List.range 6).countP (fun i=>decide (6-1≤i))=1 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (6-2≤i))=2 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (6-3≤i))=3 := by decide
    rw [b]

theorem canonical_bottom_count (k j : Nat) (h : j=1∨j=2∨j=3) :
    (phaseBottom j canonicalPhase (List.finRange (k*6))).length=k*j := by
  unfold phaseBottom canonicalPhase
  rw [six_phase_fin_count k (fun v=>decide (v<j))]
  rcases h with rfl|rfl|rfl
  · have b : (List.range 6).countP (fun i=>decide (i<1))=1 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (i<2))=2 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (i<3))=3 := by decide
    rw [b]

def actual_weighted_first {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).1.val) (List.finRange (k*6))

theorem actual_six_phase_first {k r s : Nat} (hr : 0<r) (hs : 0<s)
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols) :
    (s:Int)*actual_weighted_first cols≤9*(k:Int)*(r:Int)*(s:Int)-19*(k:Int)*(k:Int) ∧
    -((s:Int)*actual_weighted_first cols)≤9*(k:Int)*(r:Int)*(s:Int)-19*(k:Int)*(k:Int) := by
  let xs := List.finRange (k*6)
  let ph := canonicalPhase (n:=k*6)
  let coord := fun i=>(cols i).1.val
  have delta (j : Nat) (hj : j=1∨j=2∨j=3) :
      (s:Int)*phaseDelta j ph coord xs≤stripBound (r:Int) (s:Int) ((j:Int)*(k:Int)) ∧
      -((s:Int)*phaseDelta j ph coord xs)≤stripBound (r:Int) (s:Int) ((j:Int)*(k:Int)) := by
    let pp := phaseTop j ph xs
    let nn := phaseBottom j ph xs
    have hp : pp.length=k*j := canonical_top_count k j hj
    have hn : nn.length=k*j := canonical_bottom_count k j hj
    have pnd : pp.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have nnd : nn.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have aa := actual_strip_two_sided hr hs cols inj pp nn pnd nnd (hp.trans hn.symm)
    change (s:Int)*phaseDelta j ph coord xs≤stripBound (r:Int) (s:Int) (pp.length:Int) ∧
        -((s:Int)*phaseDelta j ph coord xs)≤stripBound (r:Int) (s:Int) (pp.length:Int) at aa
    rw [hp,Int.natCast_mul,Int.mul_comm (k:Int) (j:Int)] at aa
    exact aa
  have a := delta 1 (by decide)
  have b := delta 2 (by decide)
  have c := delta 3 (by decide)
  change (s:Int)*phaseWeighted ph coord xs≤_ ∧ -((s:Int)*phaseWeighted ph coord xs)≤_
  have phi : ∀ i∈xs, ph i<6 := by
    intro i hi
    exact Nat.mod_lt _ (by decide)
  rw [six_phase_decomp ph coord xs phi]
  exact six_strip_capacity (r:Int) (s:Int) (k:Int) _ _ _
    (by simpa only [Int.natCast_one,Int.one_mul] using a.1)
    (by simpa only [Int.natCast_one,Int.one_mul] using a.2)
    (by exact b.1) (by exact b.2) (by exact c.1) (by exact c.2)

theorem actual_six_phase_second {k r s : Nat} (hr : 0<r) (hs : 0<s)
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols) :
    let w := phaseWeighted canonicalPhase (fun i=>(cols i).2.val) (List.finRange (k*6))
    (r:Int)*w≤9*(k:Int)*(s:Int)*(r:Int)-19*(k:Int)*(k:Int) ∧
    -((r:Int)*w)≤9*(k:Int)*(s:Int)*(r:Int)-19*(k:Int)*(k:Int) := by
  let sw := fun i : Fin (k*6)=>((cols i).2,(cols i).1)
  have si : Function.Injective sw := by
    intro i j h
    apply inj
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  exact actual_six_phase_first hs hr sw si

#print axioms six_phase_count
#print axioms six_phase_fin_count
#print axioms six_phase_decomp
#print axioms canonical_top_count
#print axioms canonical_bottom_count
#print axioms actual_six_phase_first
#print axioms actual_six_phase_second

end Cubic645SixPhase

namespace Cubic645NormInterface

open Cubic645SixPhase

private theorem normalize494 (k r s t : Int) (hk : 0<k) (hs : 0<s)
    (shape : 768*r*s<4750*k)
    (plus : s*t≤9*k*r*s-19*k*k) (minus : -(s*t)≤9*k*r*s-19*k*k) :
    250*t<247*(6*k*r) ∧ -(250*t)<247*(6*k*r) := by
  have margin : 0<k*(4750*k-768*r*s) :=
    Int.mul_pos hk (by omega)
  have budget : 250*(9*k*r*s-19*k*k)+k*(4750*k-768*r*s)=s*(247*(6*k*r)) := by
    grind only
  have pp := Int.mul_le_mul_of_nonneg_left plus (by decide : (0:Int)≤250)
  have pm := Int.mul_le_mul_of_nonneg_left minus (by decide : (0:Int)≤250)
  have e1 : s*(250*t)=250*(s*t) := by grind only
  have e2 : s*(-(250*t))=250*(-(s*t)) := by grind only
  have h1 : s*(250*t)<s*(247*(6*k*r)) := by omega
  have h2 : s*(-(250*t))<s*(247*(6*k*r)) := by omega
  have hS : 0≤s := by omega
  exact ⟨Int.lt_of_mul_lt_mul_left h1 hS,Int.lt_of_mul_lt_mul_left h2 hS⟩

theorem actual_first_494 {k r s : Nat} (hk : 0<k) (hr : 0<r) (hs : 0<s)
    (shape : (768:Int)*(r:Int)*(s:Int)<4750*(k:Int))
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols) :
    250*actual_weighted_first cols<247*(6*(k:Int)*(r:Int)) ∧
    -(250*actual_weighted_first cols)<247*(6*(k:Int)*(r:Int)) := by
  have h := actual_six_phase_first hr hs cols inj
  exact normalize494 (k:Int) (r:Int) (s:Int) _ (by omega) (by omega) shape h.1 h.2

def actual_weighted_second {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).2.val) (List.finRange (k*6))

theorem actual_second_494 {k r s : Nat} (hk : 0<k) (hr : 0<r) (hs : 0<s)
    (shape : (768:Int)*(r:Int)*(s:Int)<4750*(k:Int))
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols) :
    250*actual_weighted_second cols<247*(6*(k:Int)*(s:Int)) ∧
    -(250*actual_weighted_second cols)<247*(6*(k:Int)*(s:Int)) := by
  have h := actual_six_phase_second hr hs cols inj
  have equiv : (768:Int)*(s:Int)*(r:Int)=768*(r:Int)*(s:Int) := by grind only
  have sh : (768:Int)*(s:Int)*(r:Int)<4750*(k:Int) := by rwa [equiv]
  exact normalize494 (k:Int) (s:Int) (r:Int) _ (by omega) (by omega) sh h.1 h.2

def rawSecondExponent {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  ((List.finRange (k*6)).map (fun i=>(canonicalPhase i:Int)*((cols i).2.val:Int))).sum

def sumSecond {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  ((List.finRange (k*6)).map (fun i=>((cols i).2.val:Int))).sum

theorem second_phase_centering {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) :
    actual_weighted_second cols=2*rawSecondExponent cols-5*sumSecond cols := by
  unfold actual_weighted_second phaseWeighted rawSecondExponent sumSecond
  let ixs := List.finRange (k*6)
  have all (l : List (Fin (k*6))) :
      (l.map (fun i=>(2*(canonicalPhase i:Int)-5)*((cols i).2.val:Int))).sum =
        2*(l.map (fun i=>(canonicalPhase i:Int)*((cols i).2.val:Int))).sum -
        5*(l.map (fun i=>((cols i).2.val:Int))).sum := by
    induction l with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind only
  exact all ixs

theorem norm_exponent_span_494 {k r s : Nat} (hk : 0<k) (hr : 0<r) (hs : 0<s)
    (shape : (768:Int)*(r:Int)*(s:Int)<4750*(k:Int))
    (a b : Fin (k*6)→Fin r×Fin s) (ia : Function.Injective a) (ib : Function.Injective b)
    (same_cols_sum : sumSecond a=sumSecond b) :
    250*(rawSecondExponent a-rawSecondExponent b)<247*(6*(k:Int)*(s:Int)) := by
  have h1 := (actual_second_494 hk hr hs shape a ia).1
  have h2 := (actual_second_494 hk hr hs shape b ib).2
  rw [second_phase_centering,same_cols_sum] at h1
  rw [second_phase_centering] at h2
  omega

private theorem int_perm_sum {xs ys : List Int} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons,Int.add_assoc,Int.add_left_comm,Int.add_comm]
  | trans p q hp hq => exact hp.trans hq

theorem same_columns_sum_of_perm {k r s : Nat} (a b : Fin (k*6)→Fin r×Fin s)
    (perm : ((List.finRange (k*6)).map a).Perm ((List.finRange (k*6)).map b)) :
    sumSecond a=sumSecond b := by
  have h := int_perm_sum (perm.map (fun i : Fin r×Fin s=>(i.2.val:Int)))
  simpa only [sumSecond,List.map_map,Function.comp_def] using h

theorem mapped_bijection_perm {n : Nat} {A : Type} (cols : Fin n→A) (v : Fin n→Fin n)
    (inj : Function.Injective v) (surj : ∀ j, ∃ i, v i=j) :
    ((List.finRange n).map (fun i=>cols (v i))).Perm ((List.finRange n).map cols) := by
  have nd : ((List.finRange n).map v).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h h' => h (inj h')) (List.nodup_finRange n)
  have pv : ((List.finRange n).map v).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
    intro j
    constructor
    · intro h
      exact List.mem_finRange j
    · intro h
      obtain ⟨i,e⟩:=surj j
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩
  simpa only [List.map_map,Function.comp_def] using pv.map cols

theorem norm_span_same_selected_minor {k r s : Nat} (hk : 0<k) (hr : 0<r) (hs : 0<s)
    (shape : (768:Int)*(r:Int)*(s:Int)<4750*(k:Int))
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols)
    (v w : Fin (k*6)→Fin (k*6)) (vi : Function.Injective v) (wi : Function.Injective w)
    (vs : ∀ j,∃ i,v i=j) (ws : ∀ j,∃ i,w i=j) :
    250*(rawSecondExponent (fun i=>cols (v i))-rawSecondExponent (fun i=>cols (w i)))<
      247*(6*(k:Int)*(s:Int)) := by
  let a := fun i=>cols (v i)
  let b := fun i=>cols (w i)
  have pa := mapped_bijection_perm cols v vi vs
  have pb := mapped_bijection_perm cols w wi ws
  exact norm_exponent_span_494 hk hr hs shape a b (inj.comp vi) (inj.comp wi)
    (same_columns_sum_of_perm a b (pa.trans pb.symm))

#print axioms same_columns_sum_of_perm
#print axioms mapped_bijection_perm
#print axioms norm_span_same_selected_minor

#print axioms actual_first_494
#print axioms actual_second_494
#print axioms second_phase_centering
#print axioms norm_exponent_span_494

end Cubic645NormInterface
