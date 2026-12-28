import OMAReductions.R_oeis_a194697_R1_H1_R1
import RoomEndpointGenericV2
import Mathlib

namespace Wider70OfficialH1Direct
open OMA.S_oeis_a194697

private theorem edgeSame (p q : Point) : OMA.S_oeis_a194433.mkEdge p q=mkEdge p q := by
  unfold OMA.S_oeis_a194433.mkEdge mkEdge
  have ok : OMA.S_oeis_a194433.ptLe p q = true ↔ p.1<q.1 ∨ (p.1=q.1 ∧ p.2≤q.2) := by
    simp [OMA.S_oeis_a194433.ptLe]
  simp only [ok]

private theorem oppSame (e : Edge) : OMA.S_oeis_a194433.oppDiag e=oppDiag e := edgeSame _ _

private def roomBoard (h:ℕ) : ℕ → Finset Edge × Finset Edge :=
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
    let jets:=if 2≤n∧n<2*h∧n%2=0 then pair p (p+(1,-1)) else ∅
    let raw:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d))∪jets.image (fun e=>mkEdge e.1 e.2)
    let f:=raw.filter fun e=>e∉z.1∧ok z.1 e
    let s:=f.filter (ok f)
    let P:=(V s\V z.1).filter fun p=>(neighbors s p).card=1
    (z.1∪s,P.biUnion fun p=>(neighbors s p).image fun u=>(p,u)))

private theorem jetTime (n h : Nat) : (3≤n+1 ∧ n+1≤2*h ∧ (n+1)%2=1) ↔ (2≤n ∧ n<2*h ∧ n%2=0) := by omega


private def lip (h n : Nat) : Point := (n,(h:ℤ)+((n:ℤ)+1)/2)
private def canon (e : Edge) : Edge := mkEdge e.1 e.2
private def rawJet (h n : Nat) : Finset Edge :=
  if 2≤n∧n<2*h∧n%2=0 then
    let p:=lip h n; let q:=p+(1,-1); {(p,q),(p.swap,q.swap)}
  else ∅
private def oldJet (h t : Nat) : Finset Edge :=
  if 3≤t∧t≤2*h∧t%2=1 then
    let p:=lip h (t-1); let q:=p+(1,-1); {(p,q),(p.swap,q.swap)}
  else ∅
private def newJet (h n : Nat) : Finset Edge :=
  if 2≤n∧n<2*h∧n%2=0 then
    let p:=lip h n; let q:=p+(1,-1); {mkEdge p q,mkEdge p.swap q.swap}
  else ∅
private def mask (p : Point) : Bool := decide ((0:ℤ)=0 ∨ p.1+p.2<0)
private def run (h : Nat) (J : Nat → Finset Edge) (P : Point → Bool) : Nat → Finset Edge × Finset Edge :=
  let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge p.swap q.swap}
  let roof := (Finset.range (2*h)).biUnion fun i => pair (lip h i) (lip h (i+1))
  let back := (Finset.range h).biUnion fun i=>
    let p : Point := (i,(h:ℤ)-1-i)
    {mkEdge p (p+(1,0)),mkEdge p (p+(0,1))}
  let V (S : Finset Edge) := S.biUnion fun e=>{e.1,e.2}
  let ok (S : Finset Edge) e := isDiag e=false ∨ oppDiag e∉S
  Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (back∪roof,∅) (fun n z=>
    let raw:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d))∪J n
    let f:=raw.filter fun e=>e∉z.1∧ok z.1 e
    let s:=f.filter (ok f)
    let T:=(V s \ V z.1).filter fun p=>P p ∧ (neighbors s p).card=1
    (z.1∪s,T.biUnion fun p=>(neighbors s p).image fun u=>(p,u)))

private theorem canonId (p q : Point) : mkEdge (mkEdge p q).1 (mkEdge p q).2=mkEdge p q := by
  have h := OMA.R_oeis_a194433_R1.canon_mk p q
  change OMA.S_oeis_a194433.mkEdge (OMA.S_oeis_a194433.mkEdge p q).1 (OMA.S_oeis_a194433.mkEdge p q).2 = OMA.S_oeis_a194433.mkEdge p q at h
  simpa only [edgeSame] using h

private theorem oldRaw (h n : Nat) : oldJet h (n+1)=rawJet h n := by
  unfold oldJet rawJet
  simp only [jetTime,Nat.add_sub_cancel]

private theorem jetImage (h n : Nat) : (rawJet h n).image canon=(newJet h n).image canon := by
  unfold rawJet newJet
  split
  · simp only [Finset.image_insert,Finset.image_singleton]
    simp only [canon,canonId]
  · rfl

private theorem oldRun (h t : Nat) : OMA.R_oeis_a194433_R1_H1_R1.widerBoard true h 0 t =
    run h (fun n => ((oldJet h (n+1)).filter fun e=>mask e.1).image canon) mask t := by
  unfold OMA.R_oeis_a194433_R1_H1_R1.widerBoard run oldJet mask canon lip
  simp only [edgeSame,oppSame,OMA.S_oeis_a194433.vertices,
    show OMA.S_oeis_a194433.neighbors = neighbors from rfl,
    show OMA.S_oeis_a194433.branchDirs = branchDirs from rfl,
    show OMA.S_oeis_a194433.isDiag = isDiag from rfl]
  rfl

private theorem newRun (h t : Nat) : roomBoard h t =
    run h (fun n => (newJet h n).image canon) (fun _=>true) t := by
  unfold roomBoard run newJet lip canon
  congr 1
  funext n z
  dsimp only
  simp only [true_and]

private theorem boardEq (h t : Nat) : OMA.R_oeis_a194433_R1_H1_R1.widerBoard true h 0 t=roomBoard h t := by
  rw [oldRun,newRun]
  have hall : mask = (fun _ : Point=>true) := by funext p; simp [mask]
  rw [hall]
  have jet : (fun n => ((oldJet h (n+1)).filter fun _ : Edge => (true:Bool)).image canon) =
      (fun n => (newJet h n).image canon) := by
    funext n
    rw [oldRaw]
    have fin : ((rawJet h n).filter fun _ : Edge => (true:Bool)) = rawJet h n := by simp
    rw [fin,jetImage]
  rw [jet]

private theorem leastBoard : (roomBoard 1 2).2=∅ := by decide +kernel

theorem exact_quiet_from_accepted_room
    (P : ∀ k : Nat, 2≤(2:Nat)^k → (OMA.R_oeis_a194433_R1_H1_R1.widerBoard true (2^k) 0 (2*2^k)).2=∅) :
    OMA.R_oeis_a194697_R1_H1_R1.H1 := by
  intro k
  change (roomBoard (2^k) (2*2^k)).2=∅
  cases k with
  | zero => exact leastBoard
  | succ k =>
    rw [←boardEq]
    apply P
    rw [Nat.pow_succ]
    have pos : 0<(2:Nat)^k := Nat.pow_pos (by decide)
    omega

#print axioms exact_quiet_from_accepted_room
end Wider70OfficialH1Direct
