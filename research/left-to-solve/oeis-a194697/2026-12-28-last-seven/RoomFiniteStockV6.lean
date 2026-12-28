import ActualAdapterV2

/- The concrete finite canonical-state model of the oblique repeat room, ported
   to the exact A194697 edge primitives; independent of its terminal result.
   The room recurrence was established in the upstream A194433 work. -/
namespace WiderRoomStock
open OMA.S_oeis_a194697
open NarrowRoomSimulation hiding P turn raw
set_option maxHeartbeats 1300000

def eRel (S : Finset Edge) (p q : Point) : Prop := mkEdge p q ∈ S
private abbrev vertices (S : Finset Edge) : Finset Point := S.biUnion fun e=>{e.1,e.2}
private theorem mk_swap (p q : Point) : mkEdge p q = mkEdge q p := DyadicTopTwo.edge_comm _ _
private theorem canon_mk (p q : Point) : mkEdge (mkEdge p q).1 (mkEdge p q).2=mkEdge p q := DyadicTopTwo.edge_norm _ _
def canon (S : Finset Edge) : Prop := ∀ e ∈ S, mkEdge e.1 e.2 = e

open NarrowRoomWall in
def walls (h : Nat) : Finset Edge :=
  ((Finset.range h).biUnion (fun i =>
     {mkEdge (rear h i) (rearRight h i),mkEdge (rear h i) (rearUp h i)})) ∪
  ((Finset.range (2*h)).biUnion (fun i =>
     {mkEdge (roof h i) (roof h (i+1)),mkEdge (swap (roof h i)) (swap (roof h (i+1)))}))

open NarrowRoomWall in
def jetDeck (h n : Nat) : Finset Edge :=
  if 3 ≤ n+1 ∧ n+1 ≤ 2*h ∧ (n+1)%2=1 then
    let p := roof h n
    let q := p+(1,-1)
    {(p,q),(swap p,swap q)}
  else ∅

def canonize (S : Finset Edge) : Finset Edge := S.image (fun e=>mkEdge e.1 e.2)
abbrev ready (S : Finset Edge) (e : Edge) : Prop := isDiag e=false ∨ oppDiag e∉S

def offers (L : Finset Edge) : Finset Edge :=
  L.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image (fun d=>mkEdge e.1 (e.1+d)))
def roomRaw (h n : Nat) (L : Finset Edge) : Finset Edge := offers L ∪ canonize (jetDeck h n)
def roomCandidates (h n : Nat) (S L : Finset Edge) : Finset Edge :=
  (roomRaw h n L).filter (fun e=>e∉S∧ready S e)
def roomAdded (h n : Nat) (S L : Finset Edge) : Finset Edge :=
  let F := roomCandidates h n S L
  F.filter (ready F)
def nextRoster (old new : Finset Edge) : Finset Edge :=
  let v := (vertices new \ vertices old).filter fun p=>(neighbors new p).card=1
  v.biUnion fun p=>(neighbors new p).image fun u=>(p,u)

def state (h : Nat) : Nat → Finset Edge × Finset Edge
  | 0 => (walls h,∅)
  | n+1 =>
    let (S,L) := state h n
    let a := roomAdded h n S L
    (S∪a,nextRoster S a)

abbrev hist (h : Nat) : History := fun n => eRel (state h n).1

private theorem edgeEnds {p q x y : Point} (e : mkEdge p q=mkEdge x y) :
    (p=x∧q=y) ∨ (p=y∧q=x) := (DyadicTopTwo.edge_eq _ _ _ _).mp e

private theorem neighbor_mk {S : Finset Edge} (C : canon S) (p q : Point) :
    q ∈ neighbors S p ↔ mkEdge p q∈S := by
  constructor
  · intro m
    rcases DyadicTopTwo.near_iff.mp m with a|a
    · rw [C (p,q) a]
      exact a
    · rw [mk_swap p q,C (q,p) a]
      exact a
  · exact DyadicTopTwo.edge_near

theorem canon_union {S T : Finset Edge} (a : canon S) (b : canon T) : canon (S∪T) := by
  intro e h
  rcases Finset.mem_union.mp h with h|h
  · exact a e h
  · exact b e h

theorem canonize_canon (S : Finset Edge) : canon (canonize S) := by
  intro e h
  obtain ⟨⟨p,q⟩,_,rfl⟩ := Finset.mem_image.mp h
  exact canon_mk p q

theorem walls_canon (h : Nat) : canon (walls h) := by
  intro e m
  simp only [walls,Finset.mem_union,Finset.mem_biUnion,Finset.mem_insert,
    Finset.mem_singleton] at m
  rcases m with ⟨_,_,rfl|rfl⟩|⟨_,_,rfl|rfl⟩
  all_goals exact canon_mk _ _

theorem offers_canon (L : Finset Edge) : canon (offers L) := by
  intro e m
  obtain ⟨_,_,d⟩ := Finset.mem_biUnion.mp m
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp d
  exact canon_mk _ _

theorem added_canon (h n : Nat) (S L : Finset Edge) : canon (roomAdded h n S L) := by
  intro e x
  apply canon_union (offers_canon L) (canonize_canon (jetDeck h n)) e
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp x).1).1

theorem state_canon (h n : Nat) : canon (state h n).1 := by
  induction n with
  | zero => exact walls_canon h
  | succ n ih => exact canon_union ih (added_canon h n (state h n).1 (state h n).2)

theorem mem_eRel_seed (h : Nat) {p q : Point} :
    hist h 0 p q ↔ NarrowRoomWall.fixed h p q := by
  change mkEdge p q∈walls h ↔ _
  simp only [walls,Finset.mem_union,Finset.mem_biUnion,Finset.mem_range,
    Finset.mem_insert,Finset.mem_singleton]
  unfold NarrowRoomWall.fixed NarrowRoomWall.fixedDirect
  constructor
  · rintro (⟨i,lt,a|a⟩|⟨i,lt,a|a⟩)
    · rcases edgeEnds a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl (.inr ⟨i,lt,rfl,.inl rfl⟩)
      · exact .inr (.inr ⟨i,lt,rfl,.inl rfl⟩)
    · rcases edgeEnds a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl (.inr ⟨i,lt,rfl,.inr rfl⟩)
      · exact .inr (.inr ⟨i,lt,rfl,.inr rfl⟩)
    · rcases edgeEnds a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl (.inl ⟨i,lt,.inl ⟨rfl,rfl⟩⟩)
      · exact .inr (.inl ⟨i,lt,.inl ⟨rfl,rfl⟩⟩)
    · rcases edgeEnds a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl (.inl ⟨i,lt,.inr ⟨rfl,rfl⟩⟩)
      · exact .inr (.inl ⟨i,lt,.inr ⟨rfl,rfl⟩⟩)
  · rintro ((⟨i,lt,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨i,lt,rfl,rfl|rfl⟩)|
      (⟨i,lt,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨i,lt,rfl,rfl|rfl⟩))
    · exact .inr ⟨i,lt,.inl rfl⟩
    · exact .inr ⟨i,lt,.inr rfl⟩
    · exact .inl ⟨i,lt,.inl rfl⟩
    · exact .inl ⟨i,lt,.inr rfl⟩
    · exact .inr ⟨i,lt,.inl (mk_swap _ _)⟩
    · exact .inr ⟨i,lt,.inr (mk_swap _ _)⟩
    · exact .inl ⟨i,lt,.inl (mk_swap _ _)⟩
    · exact .inl ⟨i,lt,.inr (mk_swap _ _)⟩

theorem directedJet (h n : Nat) {p q : Point} :
    (p,q)∈jetDeck h n ↔ NarrowRoomWall.jets h n p q := by
  unfold NarrowRoomWall.jets NarrowRoomWall.leftJet jetDeck
  by_cases T : 3 ≤ n+1 ∧ n+1 ≤ 2*h ∧ (n+1)%2=1
  · let m := n/2
    have eq : n=2*m := by omega
    have lo : 1 ≤ m := by omega
    have hi : m < h := by omega
    have w : NarrowRoomWall.roof h n=(2*(m:ℤ),(h:ℤ)+m) := by
      simp only [NarrowRoomWall.roof,Prod.mk.injEq]
      omega
    rw [if_pos T,w]
    have dest : ((2*(m:ℤ),(h:ℤ)+m):Point)+(1,-1)=(2*(m:ℤ)+1,(h:ℤ)+m-1) := by
      exact Prod.ext rfl (by change (h:ℤ)+m+(-1)=(h:ℤ)+m-1; omega)
    dsimp only
    rw [dest]
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,NarrowRoomWall.swap]
    constructor
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact .inl ⟨m,lo,hi,eq,a,b⟩
      · exact .inr ⟨m,lo,hi,eq,⟨congrArg Prod.snd a,congrArg Prod.fst a⟩,
          ⟨congrArg Prod.snd b,congrArg Prod.fst b⟩⟩
    · rintro (⟨i,l,u,H,a,b⟩|⟨i,l,u,H,a,b⟩)
      · have e : i=m := by omega
        subst i
        exact .inl ⟨a,b⟩
      · have e : i=m := by omega
        subst i
        exact .inr ⟨Prod.ext a.2 a.1,Prod.ext b.2 b.1⟩
  · rw [if_neg T]
    simp only [Finset.notMem_empty, false_iff]
    rintro (⟨i,l,u,H,_,_⟩|⟨i,l,u,H,_,_⟩) <;> omega

theorem vertices_eRel {S : Finset Edge} (C : canon S) (p : Point) :
    p∈vertices S ↔ ∃ u,eRel S p u := by
  simp only [vertices,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x,y⟩,E,rfl|rfl⟩
    · exact ⟨y,show mkEdge p y∈S from (C _ E).symm ▸ E⟩
    · refine ⟨x,?_⟩
      change mkEdge p x∈S
      rw [mk_swap p x,C (x,p) E]
      exact E
  · rintro ⟨u,h⟩
    exact ⟨mkEdge p u,h,by rcases DyadicTopTwo.edge_cases p u with a|a <;> simp [a]⟩

theorem roster_iff {S a : Finset Edge} (CS : canon S) (Ca : canon a) (p u : Point) :
    (p,u)∈nextRoster S a ↔ (¬∃v,eRel S p v) ∧ NarrowRoomSimulation.single (fun _=>eRel (S∪a)) 0 p u := by
  have L : (p,u)∈nextRoster S a ↔ p∈vertices a ∧ p∉vertices S ∧
      (neighbors a p).card=1 ∧ u∈neighbors a p := by
    unfold nextRoster
    constructor
    · intro m
      obtain ⟨x,good,mem⟩ := Finset.mem_biUnion.mp m
      obtain ⟨y,belongs,xyeq⟩ := Finset.mem_image.mp mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj xyeq
      obtain ⟨position,one⟩ := Finset.mem_filter.mp good
      obtain ⟨present,absent⟩ := Finset.mem_sdiff.mp position
      exact ⟨present,absent,one,belongs⟩
    · rintro ⟨present,absent,one,belongs⟩
      exact Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨present,absent⟩,one⟩,
        Finset.mem_image.mpr ⟨u,belongs,rfl⟩⟩
  rw [L,vertices_eRel Ca,vertices_eRel CS]
  constructor
  · rintro ⟨_,absence,one,uM⟩
    obtain ⟨v,V⟩ := Finset.card_eq_one.mp one
    have uE : u=v := by simpa [V] using uM
    subst v
    refine ⟨absence,fun w=>?_⟩
    have H := neighbor_mk Ca p w
    simp only [V,Finset.mem_singleton] at H
    change mkEdge p w∈S∪a ↔ w=u
    exact (Finset.mem_union.trans ⟨fun e=>e.elim (fun x=>False.elim (absence ⟨w,x⟩))
      (fun x=>H.mpr x),fun x=>.inr (H.mp x)⟩)
  · rintro ⟨absence,s⟩
    have W (v : Point) : v∈neighbors a p ↔ v=u := by
      rw [neighbor_mk Ca p v,←s v]
      change mkEdge p v∈a ↔ mkEdge p v∈S∪a
      exact ⟨fun x=>Finset.mem_union_right _ x,fun x=>(Finset.mem_union.mp x).resolve_left
        (fun old=>absence ⟨_,old⟩)⟩
    have eq : neighbors a p={u} := by ext v; exact (W v).trans Finset.mem_singleton.symm
    exact ⟨⟨u,(neighbor_mk Ca p u).mp ((W u).mpr rfl)⟩,absence,by simp [eq],(W u).mpr rfl⟩

theorem state_live {h n : Nat} {p u : Point} :
    (p,u)∈(state h n).2 ↔ freshHead everywhere (hist h) n p u := by
  cases n with
  | zero => simp [state,freshHead]
  | succ n =>
    have rr := roster_iff (state_canon h n)
      (added_canon h n (state h n).1 (state h n).2) p u
    simpa [state,freshHead,everywhere,meets,hist,NarrowRoomSimulation.single] using rr

theorem turn_iff {u p q : Point} :
    (q-p)∈branchDirs (p-u) ↔ NarrowRoomSimulation.turn u p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases u with ⟨x,y⟩
  by_cases X : a-x=0 <;> by_cases Y : b-y=0 <;>
    simp [branchDirs,NarrowRoomSimulation.turn,dxdy,Prod.sub_def,Prod.mk.injEq,X,Y] <;> omega

theorem raw_iff_directed (h n : Nat) (p q : Point) :
    mkEdge p q∈roomRaw h n (state h n).2 ↔
      NarrowRoomSimulation.raw everywhere (hist h) (NarrowRoomWall.jets h) n p q ∨
      NarrowRoomSimulation.raw everywhere (hist h) (NarrowRoomWall.jets h) n q p := by
  simp only [roomRaw,offers,canonize,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image,
    List.mem_toFinset]
  unfold NarrowRoomSimulation.raw
  constructor
  · rintro (⟨⟨x,u⟩,hd,d,e,edge⟩|⟨⟨x,y⟩,m,edge⟩)
    · rcases edgeEnds edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl (.inl ⟨u,state_live.mp hd,turn_iff.mp (by simpa using e)⟩)
      · exact .inr (.inl ⟨u,state_live.mp hd,turn_iff.mp (by simpa using e)⟩)
    · rcases edgeEnds edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl (.inr ((directedJet h n).mp m))
      · exact .inr (.inr ((directedJet h n).mp m))
  · rintro ((⟨u,hd,T⟩|j)|(⟨u,hd,T⟩|j))
    · exact .inl ⟨(p,u),state_live.mpr hd,q-p,turn_iff.mpr T,by simp⟩
    · exact .inr ⟨(p,q),(directedJet h n).mpr j,rfl⟩
    · exact .inl ⟨(q,u),state_live.mpr hd,p-q,turn_iff.mpr T,by simp [mk_swap]⟩
    · exact .inr ⟨(q,p),(directedJet h n).mpr j,mk_swap _ _⟩

theorem ready_iff (S : Finset Edge) (p q : Point) :
    ready S (mkEdge p q) ↔ ¬(diag p q ∧ mkEdge (crossA p q) (crossB p q)∈S) := by
  unfold ready
  rw [DyadicTopTwo.edge_cross,mk_swap (p.1,q.2) (q.1,p.2)]
  have d := DyadicTopTwo.edge_diag p q
  unfold diag crossA crossB
  cases h : isDiag (mkEdge p q) <;> simp [h] at d ⊢ <;> tauto

theorem candidates_iff_directed (h n : Nat) (p q : Point) :
    mkEdge p q∈roomCandidates h n (state h n).1 (state h n).2 ↔
      candidate everywhere (hist h) (NarrowRoomWall.jets h) n p q ∨
      candidate everywhere (hist h) (NarrowRoomWall.jets h) n q p := by
  rw [roomCandidates,Finset.mem_filter,raw_iff_directed,ready_iff]
  have crossEq : mkEdge (crossA q p) (crossB q p) = mkEdge (crossA p q) (crossB p q) :=
    mk_swap _ _
  have de : diag q p↔diag p q :=
    ⟨fun z=>⟨z.1.symm,z.2.symm⟩,fun z=>⟨z.1.symm,z.2.symm⟩⟩
  simp only [candidate,hist,eRel,crossEq,de,mk_swap q p]
  tauto

theorem added_iff_directed (h n : Nat) (p q : Point) :
    mkEdge p q∈roomAdded h n (state h n).1 (state h n).2 ↔
      modelAdded everywhere (hist h) (NarrowRoomWall.jets h) n p q ∨
      modelAdded everywhere (hist h) (NarrowRoomWall.jets h) n q p := by
  rw [roomAdded,Finset.mem_filter,ready_iff,candidates_iff_directed,candidates_iff_directed]
  have de : diag p q↔diag q p := by simp [diag,ne_comm]
  simp only [modelAdded,meetsCross,←de]
  unfold crossA crossB
  tauto

theorem has_shape (h : Nat) : NarrowRoomWall.Shape h (hist h) := by
  refine ⟨fun _ _=>mem_eRel_seed h,?_⟩
  intro n _ p q
  change mkEdge p q∈(state h n).1 ∪ roomAdded h n (state h n).1 (state h n).2 ↔ _
  rw [Finset.mem_union,added_iff_directed]
  rfl

#print axioms state_live
#print axioms has_shape
end WiderRoomStock
