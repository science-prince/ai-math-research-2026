import RegisteredLeavesV5

/- Local transport rehearsal for the exact published A194433 widerBoard formula.
   This literal recurrence is instantiated with A194697's edge primitives.
   It does NOT supply the legacy proof of termination or identify the
   primitives of an unavailable upstream statement. -/
namespace Wider70LegacyBridge
open OMA.S_oeis_a194697
open WiderRoomStock

private abbrev vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e=>{e.1,e.2}

def legacyBoard (o : Bool) (h : Nat) (c : Int) (t : Nat) : Finset Edge × Finset Edge :=
  let P (p:Point) := decide (c=0 ∨ p.1+p.2 < c)
  let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
  let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
  let roof := (Finset.range (2*h)).biUnion fun i =>
    let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
  let back := (Finset.range h).biUnion fun i =>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
    {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
  let jets (t:ℕ):Finset Edge :=
    if 3 ≤ t ∧ t ≤ 2*h ∧ t%2=(o.toNat) then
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
  


private theorem rearR (h i : Nat) :
    NarrowRoomWall.rear h i + (1,0)=NarrowRoomWall.rearRight h i :=
  Prod.ext rfl (by change (h:Int)-1-i+0=(h:Int)-1-i; omega)

private theorem rearU (h i : Nat) :
    NarrowRoomWall.rear h i + (0,1)=NarrowRoomWall.rearUp h i :=
  Prod.ext (by change (i:Int)+0=i; omega) (by change (h:Int)-1-i+1=(h:Int)-i; omega)

theorem legacy_endpoint_coordinates (h t : Nat) :
    legacyBoard true h 0 t=WiderRoomStock.state h t := by
  induction t with
  | zero =>
    change legacyBoard true h 0 0 = (walls h,∅)
    simp only [legacyBoard,walls,←rearR,←rearU,NarrowRoomWall.roof,
      NarrowRoomWall.rear,NarrowRoomWall.swap]
    rfl
  | succ t ih =>
    let z := legacyBoard true h 0 t
    have next : WiderRoomStock.state h (t+1) =
        (z.1∪roomAdded h t z.1 z.2,nextRoster z.1 (roomAdded h t z.1 z.2)) := by
      unfold z
      rw [WiderRoomStock.state,ih]
    rw [next]
    change (let raw := offers z.2∪
         canonize ((jetDeck h t).filter fun e=>decide ((0:Int)=0 ∨ e.1.1+e.1.2 < 0))
       let f := raw.filter fun e=>e∉z.1∧ready z.1 e
       let a := f.filter (ready f)
       let V := (vertices a \ vertices z.1).filter fun p=>
         decide ((0:Int)=0 ∨ p.1+p.2 < 0) ∧ (neighbors a p).card=1
       (z.1∪a,V.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) = _
    simp only [true_or, decide_true, eq_self, Finset.filter_true, true_and,
      roomAdded, roomCandidates, roomRaw, nextRoster]
    rfl

private theorem one_room_terminal {h n : Nat} (eh : h=1) (en : n=2) :
    (WiderRoomStock.state h n).2=∅ := by
  have W : NarrowRoomWall.Shape 1 (hist h) := by
    rw [←eh]
    exact has_shape h
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨p,u⟩ m
  have live := (state_live (h:=h) (n:=n) (p:=p) (u:=u)).mp m
  rw [en] at live
  exact NarrowLastSeven.room_width_one_quiet W p u live

theorem least_oblique_room_quiet : (WiderRoomStock.state 1 2).2=∅ :=
  one_room_terminal rfl rfl

theorem compact_quiet_from_legacy
    (legacyQuiet : ∀ k : Nat, 2 ≤ (2:Nat)^k → (legacyBoard true (2^k) 0 (2*2^k)).2=∅) :
    OMA.R_oeis_a194697_R1_H1_R1.H1 := by
  dsimp only [OMA.R_oeis_a194697_R1_H1_R1.H1]
  intro k
  have exactRec := congrArg Prod.snd (Wider70RegisteredLeaves.board_agreement (2^k) (2*2^k))
  refine exactRec.symm.trans ?_
  cases k with
  | zero => exact least_oblique_room_quiet
  | succ k =>
    rw [←legacy_endpoint_coordinates]
    apply legacyQuiet
    rw [Nat.pow_succ]
    have H : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    omega

#print axioms legacy_endpoint_coordinates
#print axioms least_oblique_room_quiet
#print axioms compact_quiet_from_legacy
end Wider70LegacyBridge
