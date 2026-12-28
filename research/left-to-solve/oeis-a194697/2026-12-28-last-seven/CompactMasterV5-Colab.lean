import OMAReductions.R_oeis_a194697_R1
import Mathlib

/- Split the dyadic freeze into an independent finite-room recurrence,
   the transfer of the strict middle, and the two exterior side copies.
   The oblique room recurrence is credited to the A194433 authors.
   The exterior comparison is credited to the A194443 side proof.
-/

namespace OMA.R_oeis_a194697_R1_H1_R1
open OMA.S_oeis_a194697

private theorem twoSnapshot :
    step narrowActive narrowSeed =
      {mkEdge (0,0) (1,1),mkEdge (1,1) (2,1),mkEdge (1,1) (1,2)} := by decide

private theorem twoSingleton {p u : Point} (a : narrowActive p=true)
    (s : neighbors (step narrowActive narrowSeed) p={u}) :
    p=(1,2) ∨ p=(2,1) := by
  have N : u∈neighbors (step narrowActive narrowSeed) p := by rw [s]; simp
  have e := OMA.R_oeis_a194697_R1.incident _ _ _ |>.mp N
  have loc : p=(0,0) ∨ p=(1,1) ∨ p=(1,2) ∨ p=(2,1) := by
    rcases e with first|second
    · rw [twoSnapshot] at first
      simp [mkEdge] at first
      aesop
    · rw [twoSnapshot] at second
      simp [mkEdge] at second
      aesop
  rcases loc with rfl|rfl|rfl|rfl
  · have f : narrowActive (0,0)=false := by decide
    rw [f] at a
    contradiction
  · have card3 : (neighbors (step narrowActive narrowSeed) (1,1)).card=3 := by decide
    rw [s] at card3
    simp at card3
  · exact .inl rfl
  · exact .inr rfl

private theorem notBack (p u q : Point)
    (b : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) : q≠u := by
  rintro rfl
  unfold branchDirs at b
  split at b
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at b
    omega
  · split at b
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at b
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at b
      omega

def H1 : Prop :=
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
    let jets:=if 2≤n∧n<2*h∧n%2=0 then pair p (p+(1,-1)) else ∅
    let raw:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d))∪jets.image (fun e=>mkEdge e.1 e.2)
    let f:=raw.filter fun e=>e∉z.1∧ok z.1 e
    let s:=f.filter (ok f)
    let P:=(V s\V z.1).filter fun p=>(neighbors s p).card=1
    (z.1∪s,P.biUnion fun p=>(neighbors s p).image fun u=>(p,u)))
  ∀ k:ℕ,let h:ℕ:=2^k;(C h (2*h)).2=∅

def H2 : Prop :=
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
    let jets:=if 2≤n∧n<2*h∧n%2=0 then pair p (p+(1,-1)) else ∅
    let raw:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d))∪jets.image (fun e=>mkEdge e.1 e.2)
    let f:=raw.filter fun e=>e∉z.1∧ok z.1 e
    let s:=f.filter (ok f)
    let P:=(V s\V z.1).filter fun p=>(neighbors s p).card=1
    (z.1∪s,P.biUnion fun p=>(neighbors s p).image fun u=>(p,u)))
  let S(n:ℕ):Finset Edge:=(step narrowActive)^[n-1] narrowSeed
  let f(G:Finset Edge)(p q:Point):Prop:=
   narrowActive p=true ∧ ∃u,neighbors G p={u} ∧
    (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧
    mkEdge p q∉G ∧ ¬(isDiag (mkEdge p q)=true ∧ oppDiag (mkEdge p q)∈G)
  ∀ k:ℕ,let h:ℕ:=2^k;let b:ℤ:=h
   (∀ p q,f (S (2*h)) p q→p=(b,2*b)∨p=(2*b,b))→
   ∀ p q:Point, f (S (4*h)) p q→3*b<p.1+p.2→2*p.2-p.1<3*b→2*p.1-p.2<3*b→
   ∃ u:Point, ((p.1-b,p.2-b),u)∈(C h (2*h)).2

def H3 : Prop :=
  let S(n:ℕ):Finset Edge:=(step narrowActive)^[n-1] narrowSeed
  let f(G:Finset Edge)(p q:Point):Prop:=
   narrowActive p=true ∧ ∃u,neighbors G p={u} ∧
    (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧
    mkEdge p q∉G ∧ ¬(isDiag (mkEdge p q)=true ∧ oppDiag (mkEdge p q)∈G)
  ∀ k:ℕ,let h:ℕ:=2^k;let b:ℤ:=h
   (∀ p q,f (S (2*h)) p q→p=(b,2*b)∨p=(2*b,b))→
   ∀ p q,f (S (4*h)) p q→
   ¬(3*b<p.1+p.2∧2*p.2-p.1<3*b∧2*p.1-p.2<3*b)→
   p=(2*b,4*b)∨p=(4*b,2*b)

/-- All active compatible directions that are not the two extrema are
obstructed at each even dyadic stage. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a194697_R1.H1 := by
  intro room transfer side
  let S(n:ℕ):Finset Edge:=(step narrowActive)^[n-1] narrowSeed
  let f(G:Finset Edge)(p q:Point):Prop:=
    narrowActive p=true ∧ ∃u,neighbors G p={u} ∧
      (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧
      mkEdge p q∉G ∧ ¬(isDiag (mkEdge p q)=true ∧ oppDiag (mkEdge p q)∈G)
  have fronts (k : Nat) :
      let h:ℕ:=2^k; let b:ℤ:=h
      ∀ p q,f (S (2*h)) p q→p=(b,2*b)∨p=(2*b,b) := by
    induction k with
    | zero =>
      dsimp only
      intro p q g
      obtain ⟨a,u,e,_,_,_⟩ := g
      exact twoSingleton a e
    | succ k ih =>
      dsimp only at ih ⊢
      have positive : 0<(2:Nat)^k := Nat.pow_pos (by decide)
      let h:Nat:=2^k
      let b:Int:=h
      have pow : (2:Nat)^(k+1)=2*h := by rw [Nat.pow_succ]; omega
      rw [pow,show 2*(2*h)=4*h by omega]
      intro p q g
      have H1piece := room k
      have H2piece := transfer k ih p q g
      have H3piece := side k ih p q g
      by_cases inside : 3*b<p.1+p.2∧2*p.2-p.1<3*b∧2*p.1-p.2<3*b
      · obtain ⟨u,source⟩ := H2piece inside.1 inside.2.1 inside.2.2
        rw [H1piece] at source
        exact False.elim (Finset.notMem_empty _ source)
      · have extrema := H3piece inside
        rcases extrema with l|r
        · refine .inl (l.trans ?_)
          apply Prod.ext <;> simp only [Int.natCast_mul] <;> omega
        · refine .inr (r.trans ?_)
          apply Prod.ext <;> simp only [Int.natCast_mul] <;> omega
  intro k
  dsimp only
  intro v u d ac single turn neR neL
  let h:Nat := 2^k
  let b:Int := h
  let G := (step narrowActive)^[2^(k+1)-1] narrowSeed
  let q:Point := (v.1+d.1,v.2+d.2)
  have clock : S (2*h)=G := by
    unfold S G
    rw [Nat.pow_succ]
    congr 1
    omega
  have turn' : (q.1-v.1,q.2-v.2)=d := by rcases d with ⟨x,y⟩; simp [q]
  by_cases cross : isDiag (mkEdge v q)=true ∧ oppDiag (mkEdge v q)∈G
  · exact cross
  · have differs : q≠u := notBack v u q (by rwa [turn'])
    have old : mkEdge v q∉G := by
      intro E
      have w := OMA.R_oeis_a194697_R1.along E
      rw [single,Finset.mem_singleton] at w
      exact differs w
    have free : f G v q := ⟨ac,u,single,by rwa [turn'],old,cross⟩
    have fg : f (S (2 * 2 ^ k)) v q := by
      change f (S (2*h)) v q
      rw [clock]
      exact free
    have x := fronts k v q fg
    exact False.elim (x.elim neL neR)
end OMA.R_oeis_a194697_R1_H1_R1
