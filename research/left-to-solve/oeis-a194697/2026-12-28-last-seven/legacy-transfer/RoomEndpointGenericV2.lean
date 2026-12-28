import OMAReductions.R_oeis_a194433_R1_H1_R1

/- Endpoint exposure of the already-merged A194433 chamber induction.
The original definitions, proof and four inputs are credited to their upstream
authors. This file changes the consequence selected from the final induction,
not the chamber model or any induction step.
-/
namespace OMA.R_oeis_a194433_R1_H1_R1
open OMA.S_oeis_a194433

theorem exposeRoomEndpoints
    (chamber : Bool → ℕ → ℤ → ℕ → Finset Edge × Finset Edge)
    (room : ℕ → Bool → ℕ → Finset Edge × Finset Edge)
    (pulse : ℤ → ℕ → Finset Edge × Finset Edge)
    (chart : ∀ h t, room h false t = chamber false h 0 t)
    (rear : ∀ h d i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
      let v:Point:=(2*((h:ℤ)-d),(h:ℤ)-d)
      ∃ a b, (a,b)∈(room d true 0).1 ∧ (a+v,b+v)=mkEdge p (p+z))
    (shell :
      let R o h c t := (chamber o h c t).2
      ∀ k : ℕ, let d : ℕ := 2^k; let n := 2*d-1
        (∀ j<k, let h : ℕ := 2^j; 2≤h → ∀ o, R o h 0 (2*h)=∅) →
        (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 →
          |p.1|=(n:ℤ) ∨ |p.2|=(n:ℤ)) ∧
        (2≤k → ∀ p u : Point, (p,u)∈R false (2*d) 0 (2*d+2) → p.2<2*(d:ℤ) →
          p=((d:ℤ)-1,2*(d:ℤ)-1) ∧ u=((d:ℤ),2*(d:ℤ)-1)))
    (diamond :
      let R o h c t := (chamber o h c t).2
      let D d t := (pulse d t).2
      ∀ k:ℕ,let L:ℕ:=2^k; let b:ℤ:=L; 4≤L→
       (∀ j<k,let h:ℕ:=2^j; let w:=h-2
         (2≤h →R false h 0 (2*h)=∅) ∧ (8≤h →R false h (h+2) (2*h-4)=∅) ∧
         (4≤h →∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), R true w c (2*w)=∅)) →
       (∀ h:ℕ,4≤h →(h=L ∨ h+2=L) →∀ c:ℤ,c=0 ∨ (h:ℤ)+7<3*(c-h) →
         ∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉R true h c (2*h)) ∧
       D b (2*L-4)=∅ ∧ ∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2) →
       p.1=2*b-2 ∨ |p.1-(3*b-2)|=|p.2|)
    (straight :
      ∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
          (∀ j<k, let w:=2^j; 2≤w → ∀ p q, (p,q)∈(room w true 0).1 →
            let a:Point:=(2*(b-w),b-w); (p+a,q+a)∈(room d false (2*(d-w)+2)).1) ∧
          ((8≤d → (∀ p u, (p,u)∈(room (2*d) false (2*d+2)).2 → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1))) ∧
            (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
            (∀ p u, (p,u)∈(pulse (16*b+20) (2*d-2)).2 → p.1=2*b-2 ∨ p.1+p.2=3*b-2 ∨ p.1-p.2=3*b-2) ∧
            (pulse b (2*d-4)).2=∅ ∧ (room d true (2*d)).2=∅) → ∀ v, (room (2*d) v (4*d)).2=∅))
    (cages :
      let R := chamber
      let stopped (j:ℕ) := let h:ℕ:=2^j; let w:=h-2
        (2≤h → (R true h 0 (2*h)).2=∅) ∧
        (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (R true w c (2*w)).2=∅) ∧
        (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (R false h ((h:ℤ)+e) (2*h-4)).2=∅)
      ∀ k:ℕ, (∀ j<k, let h:ℕ:=2^j; stopped j ∧ (2≤h → (R false h 0 (2*h)).2=∅) ∧
        ∀ l<j,let d:=2^l;2≤d → ∀ i:ℕ,i<d → ∀ z:Point,z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
          let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
          mkEdge p (p+z)∈(R false h 0 (2*(h-d)+2)).1) →
        (∀ i≤k, ∀ h:ℕ, 4≤h → (h=2^i ∨ h+2=2^i) → ∀ c:ℤ, (c=0 ∨ (h:ℤ)+7<3*(c-h)) →
          ∀ p u:Point, p.1<p.2 → p.1≤2*((h:ℤ)+1-p.2) → (p,u)∉(R true h c (2*h)).2) →
        stopped k)
    :
    ∀ k : ℕ, 2 ≤ (2:ℕ)^k → (chamber true (2^k) 0 (2*2^k)).2 = ∅ := by
  let stopped (j:ℕ) := let h:ℕ:=2^j; let w:=h-2
    (2≤h → (chamber true h 0 (2*h)).2=∅) ∧
    (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (chamber true w c (2*w)).2=∅) ∧
    (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (chamber false h ((h:ℤ)+e) (2*h-4)).2=∅)
  let good (j : ℕ) := let h : ℕ := 2^j
    stopped j ∧ (2≤h → ∀ v : Bool, (room h v (2*h)).2=∅)
  have ordinary {k : ℕ} (old : ∀ j<k, good j) (j : ℕ) (smaller : j<k)
      (wide : 2≤(2:ℕ)^j) (o : Bool) :
      (chamber o (2^j) 0 (2*2^j)).2=∅ := by
    cases o with
    | false => simpa only [←chart] using (old j smaller).2 wide false
    | true => exact (old j smaller).1.1 wide
  have east {k : ℕ} (old : ∀ j<k, good j) (wide : 4≤(2:ℕ)^k) :=
    diamond k wide (by
      intro j smaller
      dsimp only
      refine ⟨fun large => ordinary old j smaller large false, ?_, (old j smaller).1.2.1⟩
      intro large
      exact (old j smaller).1.2.2 large 2 (by simp))
  have forward (k : ℕ) (old : ∀ j<k, good j) : good k := by
    constructor
    · apply cages k
      · intro j smaller
        dsimp only
        refine ⟨(old j smaller).1,fun wide=>ordinary old j smaller wide false,?_⟩
        intro l short size i bound z offset
        obtain ⟨a,b,belongs,moved⟩ := rear (2^j) (2^l) i bound z offset
        have link := (straight j).1 l short size a b belongs
        rw [chart] at link
        simpa only [←moved] using link
      · intro i le h four size c range p u lower side
        have wide : 4≤(2:ℕ)^i := by rcases size with eq | eq <;> omega
        exact (east (k:=i) (fun j lt => old j (lt_of_lt_of_le lt le)) wide).1 h four size c range p u lower side
    · intro wide v
      cases k with
      | zero => norm_num at wide
      | succ j =>
        have prev : ∀ i<j, good i := fun i hi => old i (by omega)
        have next : (2:ℕ)^(j+1)=2*2^j := pow_succ' ..
        have clock : 2*(2*2^j)=4*2^j := by omega
        rw [next,clock]
        apply (straight j).2 _ v
        intro big
        have rank : 2≤j := by
          by_contra! small
          interval_cases j <;> norm_num at big
        obtain ⟨face,west⟩ := shell j (ordinary prev)
        have rays := east prev (by omega : 4≤(2:ℕ)^j)
        refine ⟨?_,face,?_,rays.2.1,(old j (by omega)).2 (by omega) true⟩
        · intro p u hot low
          rw [chart] at hot
          obtain ⟨hp,hu⟩ := west rank p u hot low
          exact Prod.ext hp hu
        · intro p u hot
          rcases rays.2.2 p u hot with onFront | endpoints
          · exact Or.inl onFront
          · rcases abs_eq_abs.mp endpoints with first | second <;> omega
  intro k wide
  have all : good k := Nat.strong_induction_on k forward
  exact all.1.1 wide

def widerBoard (o : Bool) (h : Nat) (c : Int) (t : Nat) : Finset Edge × Finset Edge :=
  let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
  let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
  let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
  let roof := (Finset.range (2*h)).biUnion fun i =>
    let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
  let back := (Finset.range h).biUnion fun i =>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
    {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
  let jets (t:ℕ):Finset Edge :=
    if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
      let p:=lip (if o then t-1 else t-2)
      let q:=p+(if o then 1 else 0,if o then -1 else 1)
      {(p,q),(m p,m q)}
    else ∅
  Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
   let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
   let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
   let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
   let a := f.filter (clear f)
   let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
   (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  

theorem roomEmptyFromInputs : H1 → H2 → H3 → H4 →
    ∀ k : ℕ, 2 ≤ (2:ℕ)^k → (widerBoard true (2^k) 0 (2*2^k)).2 = ∅ := by
  intro joint diamond straight cages
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  let room (h:ℕ) (v:Bool) :=
    let m (p:Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
    let links n (f:ℕ→Point) := (Finset.range n).biUnion fun i=>pair (f i) (f (i+1))
    let roof (i:ℕ) : Point := (i+1,(i:ℤ)/2)
    let back (i:ℕ) : Point := if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
    run (links (if v then 2*h-1 else h) back ∪ links (2*h) roof) ∅ (fun t=>
      if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2); pair p (p+(0,1)) else ∅) (fun _=>true)
  let pulse (d:ℤ) := run (({-1,1}:Finset ℤ).biUnion fun i=>
    {mkEdge (-3,i) (-2,2*i),mkEdge (-3,i) (-2,0),mkEdge (-2,2*i) (-1,i)})
    {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
    (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
  
  let B (o:Bool) (h:ℕ) (c:ℤ) t :=
     let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
     let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
     let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
     let roof := (Finset.range (2*h)).biUnion fun i =>
       let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
     let back := (Finset.range h).biUnion fun i =>
       let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
       {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
     let jets (t:ℕ):Finset Edge :=
       if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
         let p:=lip (if o then t-1 else t-2)
         let q:=p+(if o then 1 else 0,if o then -1 else 1)
         {(p,q),(m p,m q)}
       else ∅
     Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
      let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  
  let E:=mkEdge
  let K(o:Bool)(h:ℕ)(P:Point→Bool)t:=
   let b:ℤ:=o.toNat
   let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
   let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
   let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
   let B:=(Finset.range h).biUnion fun i=>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
    {E p (p+(1,b-1)),E p (p+(1-b,1))}
   Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
    let j:=n+1
    let p:=lip (j+o.toNat-2)
    let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
    let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
    let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
    let f:=A.filter fun e=>e∉z.1∧ok z.1 e
    let a:=f.filter (ok f)
    let N:=neighbors a
    let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
    (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
  let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
  let S o h c:=K o h (fun p=>c=0 || cap c p)
  have coincide : S=B := by
    funext o h c t
    exact NativeChamberCoordinates.compactBoardAgreement o h c t
  have full (o : Bool) (h t : ℕ) : K o h (fun _=>true) t=B o h 0 t := by
    have mask : (fun p : Point=>((0:ℤ)=0 || cap 0 p))=fun _=>true := by
      funext p
      simp
    rw [←coincide]
    change K o h (fun _=>true) t=K o h (fun p=>((0:ℤ)=0 || cap 0 p)) t
    rw [mask]
  have converted := unpackFixedSnapshots S (cages joint.2)
  rw [coincide] at converted
  change ∀ k : ℕ, 2 ≤ (2:ℕ)^k → (B true (2^k) 0 (2*2^k)).2 = ∅
  apply exposeRoomEndpoints B room pulse _ _ _ diamond straight converted
  · exact NativeChamberCoordinates.straightAgreement
  · intro h d i bound z turn
    obtain ⟨a,b,mem,moved⟩ := lowerRearPreimage h d i bound z turn
    exact ⟨a,b,Finset.mem_union_left _ mem,moved⟩
  · dsimp only
    intro k early
    obtain ⟨shell,west⟩ := joint.1 k (by
      intro j small
      try dsimp only
      intro size o
      change (K o (2^j) (fun _=>true) (2*2^j)).2=∅
      rw [full]
      exact early j small size o)
    refine ⟨shell,?_⟩
    intro wide p u live low
    have obs := (congrArg (fun z : Finset Edge × Finset Edge => (p,u)∈z.2)
      (full false (2*2^k) (2*2^k+2))).mpr live
    have pair := west wide p u obs low
    exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩

#print axioms roomEmptyFromInputs

end OMA.R_oeis_a194433_R1_H1_R1
