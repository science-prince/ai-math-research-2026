import ActualSideV4
import RoomFiniteStockV6
import CompactMasterV5
import SplitLeavesV1

/- Exact adapters for the existing registered A194697 R1.H1 and the three
   conditional reduction statements in the separate official-size candidate. -/
namespace Wider70RegisteredLeaves
open OMA.S_oeis_a194697
open NarrowLastSeven
open Wider70Stock
open WiderRoomStock
open Wider70SideStock
set_option maxHeartbeats 1300000

private def compactBoard (h : Nat) : Nat → Finset Edge × Finset Edge :=
  let C (h:ℕ) :=
   let L(i:ℕ):Point := (i,(h:ℤ)+((i:ℤ)+1)/2)
   let pair(p q:Point):Finset Edge := {mkEdge p q,mkEdge p.swap q.swap}
   let roof := (Finset.range (2*h)).biUnion fun i=>pair (L i) (L (i+1))
   let back := (Finset.range h).biUnion fun i=>
    let p:Point := (i,(h:ℤ)-1-i)
    {mkEdge p (p+(1,0)),mkEdge p (p+(0,1))}
   let V(S:Finset Edge):=S.biUnion fun e=>{e.1,e.2}
   let ok(S:Finset Edge)e:=isDiag e=false ∨ oppDiag e∉S
   Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (back∪roof,∅) (fun n z=>
    let p:=L n
    let jets:=if 2 ≤ n∧n < 2*h∧n%2=0 then pair p (p+(1,-1)) else ∅
    let raw:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d))∪jets.image (fun e=>mkEdge e.1 e.2)
    let f:=raw.filter fun e=>e∉z.1∧ok z.1 e
    let s:=f.filter (ok f)
    let P:=(V s\V z.1).filter fun p=>(neighbors s p).card=1
    (z.1∪s,P.biUnion fun p=>(neighbors s p).image fun u=>(p,u)))
  C h

private theorem rearRights (h i : Nat) :
    NarrowRoomWall.rear h i+(1,0)=NarrowRoomWall.rearRight h i := by
  exact Prod.ext rfl (by change (h:Int)-1-i+0=(h:Int)-1-i; omega)

private theorem rearUps (h i : Nat) :
    NarrowRoomWall.rear h i+(0,1)=NarrowRoomWall.rearUp h i := by
  exact Prod.ext (by change (i:Int)+0=i; omega) (by change (h:Int)-1-i+1=(h:Int)-i; omega)

theorem board_agreement (h n : Nat) : WiderRoomStock.state h n = compactBoard h n := by
  have base : walls h = (compactBoard h 0).1 := by
    simp only [compactBoard,walls,NarrowRoomWall.rear,NarrowRoomWall.roof,NarrowRoomWall.swap,
      ←rearRights,←rearUps]
    rfl
  induction n with
  | zero =>
    exact Prod.ext base rfl
  | succ n ih =>
    let P := compactBoard h n
    have step : WiderRoomStock.state h (n+1)=
        (P.1∪roomAdded h n P.1 P.2,nextRoster P.1 (roomAdded h n P.1 P.2)) := by
      unfold P
      rw [WiderRoomStock.state,ih]
    rw [step]
    let x : Point := (↑n,(h:Int)+((n:Int)+1)/2)
    let y : Point := x+(1,-1)
    let d : Finset Edge :=
      if 2≤n ∧ n < 2*h ∧ n%2=0 then {mkEdge x y,mkEdge x.swap y.swap} else ∅
    have clocks : (3≤n+1 ∧ n+1≤2*h ∧ (n+1)%2=1) ↔ (2≤n ∧ n < 2*h ∧ n%2=0) := by omega
    have J : canonize (jetDeck h n)=canonize d := by
      by_cases openNow : 3≤n+1 ∧ n+1≤2*h ∧ (n+1)%2=1
      · have o := clocks.mp openNow
        simp only [canonize,jetDeck,d,x,y,if_pos openNow,if_pos o,Finset.image_insert,
          Finset.image_singleton,NarrowRoomWall.roof,NarrowRoomWall.swap,DyadicTopTwo.edge_norm]
        rfl
      · have o := mt clocks.mpr openNow
        simp only [canonize,jetDeck,d,if_neg openNow,if_neg o]
    change (P.1∪roomAdded h n P.1 P.2,nextRoster P.1 (roomAdded h n P.1 P.2)) =
      (let raw := offers P.2∪canonize d
       let f := raw.filter fun e=>e∉P.1 ∧ ready P.1 e
       let add := f.filter (ready f)
       (P.1∪add,nextRoster P.1 add))
    rw [←J]
    rfl

private def catalogAt (n : Nat) : Finset Edge := (step narrowActive)^[n-1] narrowSeed
private def legal (N : Finset Edge) (p q : Point) : Prop :=
  narrowActive p=true ∧ ∃u,neighbors N p={u} ∧
    (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧
    mkEdge p q∉N ∧ ¬(isDiag (mkEdge p q)=true ∧ oppDiag (mkEdge p q)∈N)

private theorem catalog_legal {n : Nat} (pos : 0 < n) (p q : Point) :
    legal (catalogAt n) p q ↔ ∃ u, free actual n u p q := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have A : catalogAt (t+1)=DyadicTopTwo.narrowGraph t := by simp [catalogAt,DyadicTopTwo.narrowGraph]
  rw [A]
  constructor
  · rintro ⟨e,u,a,b,c,d⟩
    exact ⟨u,(same_free t u p q).mpr ⟨e,a,b,c,d⟩⟩
  · rintro ⟨u,H⟩
    obtain ⟨e,a,b,c,d⟩ := (same_free t u p q).mp H
    exact ⟨e,u,a,b,c,d⟩

private theorem only_actual {h : Nat} (pos : 0 < h)
    (B : ∀ p q, legal (catalogAt (2*h)) p q → p=((h:Int),2*(h:Int)) ∨ p=(2*(h:Int),(h:Int))) :
    onlyExtreme actual h := by
  intro u p q f
  exact B p q ((catalog_legal (by omega) p q).mpr ⟨u,f⟩)

theorem registered_H2 : OMA.R_oeis_a194697_R1_H1_R1.H2 := by
  dsimp only [OMA.R_oeis_a194697_R1_H1_R1.H2]
  intro k prior p q f cap left right
  let h : Nat := 2^k
  have pos : 0 < h := Nat.pow_pos (by decide)
  have B := only_actual pos prior
  have pr : relativeRoom h p := ⟨cap,left,right⟩
  obtain ⟨u,g⟩ := (catalog_legal (show 0 < 4*h by omega) p q).mp f
  have m := terminal_inside_independent actual_phase actual_reflection k B
    (original_dyadic_rear actual_flow k) (original_dyadic_empty_cap_edges actual_flow k)
    (has_shape h) pr g
  have a := state_live.mpr m
  refine ⟨NarrowRoomConcrete.drop h u,?_⟩
  change (NarrowRoomConcrete.drop h p,NarrowRoomConcrete.drop h u)∈(compactBoard h (2*h)).2
  rw [←board_agreement]
  exact a

theorem registered_H3 : OMA.R_oeis_a194697_R1_H1_R1.H3 := by
  dsimp only [OMA.R_oeis_a194697_R1_H1_R1.H3]
  intro k prior p q f ex
  let h : Nat := 2^k
  have pos : 0 < h := Nat.pow_pos (by decide)
  have B := only_actual pos prior
  obtain ⟨u,g⟩ := (catalog_legal (show 0 < 4*h by omega) p q).mp f
  exact terminal_outside_independent actual_phase actual_reflection pos B
    (original_dyadic_rear actual_flow k) (stock_side_snapshot ⟨k,rfl⟩) g ex

/-- A single terminal-room oracle is now the only remaining exact mathematical
    input to the original A194697 narrow-tip theorem. -/
theorem finish_from_oblique_quiet
    (quiet : ∀ k : Nat, 1 ≤ k → (WiderRoomStock.state (2^k) (2*2^k)).2=∅) :
    OMA.R_oeis_a194697_R1.H1 := by
  have terminal : ∀ k : Nat, 1 ≤ k → ∀ p u,
      ¬NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere (hist (2^k)) (2*2^k) p u := by
    intro k pos p u Hd
    have entry := state_live.mpr Hd
    rw [quiet k pos] at entry
    exact Finset.notMem_empty _ entry
  have closed := final_dyadic_freezes_from_native_inputs actual_phase actual_reflection actual_seed
    (fun k=>stock_side_snapshot ⟨k,rfl⟩) (fun k=>hist (2^k)) (fun k=>has_shape (2^k)) terminal
  intro k
  dsimp only
  intro v u d ac single turn neR neL
  let h : Nat := 2^k
  let t : Nat := 2^(k+1)-1
  let q : Point := (v.1+d.1,v.2+d.2)
  have clock : t+1=2*h := by unfold t h; rw [Nat.pow_succ]; have p : 0 < (2:Nat)^k := Nat.pow_pos (by decide); omega
  have A : active v := by simpa only [active,narrowActive,decide_eq_true_eq] using ac
  have ns : NarrowLastSeven.single actual (2*h) v u := by
    rw [←clock]
    exact (same_single t v u).mpr single
  have dv : (q.1-v.1,q.2-v.2)=d := by rcases d with ⟨x,y⟩; simp [q]
  have T : NarrowLastSeven.turn u v q := (same_turn u v q).mpr (by rwa [DyadicTopTwo.Turn,dv])
  have wall := closed k u v q A ns T neL neR
  change isDiag (mkEdge v q)=true ∧ oppDiag (mkEdge v q)∈DyadicTopTwo.narrowGraph t
  refine ⟨(DyadicTopTwo.edge_diag v q).mpr ⟨wall.1,wall.2.1⟩,?_⟩
  rw [DyadicTopTwo.edge_cross]
  have reached := wall.2.2
  rw [←clock,actual_succ,mk_near] at reached
  exact reached

#print axioms board_agreement
#print axioms registered_H2
#print axioms registered_H3
#print axioms finish_from_oblique_quiet
end Wider70RegisteredLeaves
