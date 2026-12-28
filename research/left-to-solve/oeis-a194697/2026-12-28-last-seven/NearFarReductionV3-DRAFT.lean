import OMAReductions.R_oeis_a194697_R1_H1_R1
import Mathlib

/- Split the early oblique-room roster into a near-front strip and the
   far region, then transfer the empty directed roster by the exact final
   seven clocks. The chamber recipe is credited to the A194433 authors;
   the canonical edge helper arrangement is based on @yxchen-leo; the
   near/far threshold, final-nozzle trap and composition are new here.
-/
namespace OMA.R_oeis_a194697_R1_H1_R1_H1_R1
open OMA.S_oeis_a194697 Finset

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
  ∀ k : ℕ, 2≤k → let h : ℕ:=2^k; ∀ p u : Point, p.1<p.2 → p.1≤2*(h:ℤ)-32 →
    (p,u)∉(C h (2*h-7)).2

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
  ∀ k : ℕ, 2≤k → let h : ℕ:=2^k; ∀ p u : Point, p.1<p.2 → 2*(h:ℤ)-32<p.1 →
    (p,u)∉(C h (2*h-7)).2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_oeis_a194697_R1_H1_R1.H1 := by
  let P := Int × Int
  let History := Nat → P → P → Prop
  let Jets := Nat → P → P → Prop

  let meets (G : History) (n : Nat) (p : P) : Prop := ∃ u, G n p u
  let single (G : History) (n : Nat) (p u : P) : Prop := ∀ v, G n p v ↔ v=u
  let freshHead (I : P→Prop) (G : History) (n : Nat) (p u : P) : Prop :=
    I p ∧ 0<n ∧ ¬meets G (n-1) p ∧ single G n p u

  let dxdy (p q : P) : P := (q.1-p.1,q.2-p.2)
  let turn (u p q : P) : Prop :=
    let d := dxdy u p
    let e := dxdy p q
    if d.1=0 then e.2=d.2 ∧ (e.1=1 ∨ e.1=(-1))
    else if d.2=0 then e.1=d.1 ∧ (e.2=1 ∨ e.2=(-1))
    else (e.1=d.1 ∧ e.2=0) ∨ (e.1=0 ∧ e.2=d.2)

  let diag (p q : P) : Prop := p.1≠q.1 ∧ p.2≠q.2
  let crossA (p q : P) : P := (q.1,p.2)
  let crossB (p q : P) : P := (p.1,q.2)

  let raw (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
    (∃ u, freshHead I G n p u ∧ turn u p q) ∨ J n p q

  let candidate (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
    raw I G J n p q ∧ ¬G n p q ∧ ¬(diag p q ∧ G n (crossA p q) (crossB p q))

  let meetsCross (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
    diag p q ∧ (candidate I G J n (crossA p q) (crossB p q) ∨
      candidate I G J n (crossB p q) (crossA p q))

  let modelAdded (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
    candidate I G J n p q ∧ ¬ meetsCross I G J n p q

  let everywhere (_ : P) : Prop := True

  let roof (h i : Nat) : P := ((i:Int),(h:Int)+((i:Int)+1)/2)
  let swap (p : P) : P := (p.2,p.1)
  let rear (h i : Nat) : P := (i,(h:Int)-1-i)
  let rearRight (h i : Nat) : P := (↑i+1,(h:Int)-1-i)
  let rearUp (h i : Nat) : P := (i,(h:Int)-i)
  let fixedDirect (h : Nat) (p q : P) : Prop :=
    (∃ i : Nat, i<2*h ∧
      ((p=roof h i ∧ q=roof h (i+1)) ∨ (p=swap (roof h i) ∧ q=swap (roof h (i+1))))) ∨
    (∃ i : Nat, i<h ∧ p=rear h i ∧ (q=rearRight h i ∨ q=rearUp h i))
  let fixed (h : Nat) (p q : P) : Prop := fixedDirect h p q ∨ fixedDirect h q p
  let leftJet (h n : Nat) (p q : P) : Prop :=
    ∃ m : Nat, 1≤m ∧ m<h ∧ n=2*m ∧ p=(2*(m:Int),(h:Int)+m) ∧ q=(2*(m:Int)+1,(h:Int)+m-1)
  let jets (h : Nat) : Jets := fun n p q =>
    leftJet h n p q ∨ leftJet h n (swap p) (swap q)

  let ht (p : P) : Int := p.1+p.2
  let Shape (h : Nat) (C : History) : Prop :=
    (∀ p q, C 0 p q ↔ fixed h p q) ∧
    (∀ n, n<2*h → ∀ p q, C (n+1) p q ↔ C n p q ∨
      (modelAdded everywhere C (jets h) n p q ∨ modelAdded everywhere C (jets h) n q p))
  have fixed_direct_height {h : Nat} {p q : P} (e : fixedDirect h p q) :
      ht p<ht q := by
    rcases e with ⟨i,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨i,_,rfl,rfl|rfl⟩
    all_goals simp only [ht,roof,swap,rear,rearRight,rearUp,Int.natCast_add,
      Int.natCast_one]; omega

  have fixed_height_change {h : Nat} {p q : P} (e : fixed h p q) :
      ht p≠ht q := by
    rcases e with d|d
    · exact Int.ne_of_lt (fixed_direct_height d)
    · exact (Int.ne_of_lt (fixed_direct_height d)).symm

  have keep_test_edge {h n : Nat} {C : History} (W : Shape h C) (T : n≤2*h)
      {p q : P} (base : fixed h p q) : C n p q := by
    induction n with
    | zero => exact (W.1 _ _).mpr base
    | succ n ih => exact (W.2 n (by omega) _ _).mpr (.inl (ih (by omega)))


  let SymAt (C : History) (n : Nat) :=
    ∀ p q, C n p q → C n (swap p) (swap q)

  let empty (C : History) (n : Nat) :=
    ∀ p u, ¬freshHead everywhere C n p u

  have source_old {C : History} {n : Nat} {p q : P}
      (a : freshHead everywhere C n p q) : meets C n p :=
    ⟨q,(a.2.2.2 _).mpr rfl⟩

  have blocked_by_symmetric_pair {C : History} {n : Nat} {p u : P}
      (S : SymAt C n) (axis : swap p=p) (off : swap u≠u) (e : C n p u) :
      ¬single C n p u := by
    intro single
    have other := S p u e
    rw [axis] at other
    exact off ((single _).mp other)

  have no_fresh_of_raw_traps {h n : Nat} {C : History}
      (W : Shape h C) (T : n<2*h) (S : SymAt C (n+1))
      (trap : ∀ p q, raw everywhere C (jets h) n p q →
        meets C n p ∧ (meets C n q ∨ (swap q=q ∧ swap p≠p))) :
      empty C (n+1) := by
    intro p u fresh
    have notOld : ¬meets C n p := by simpa only [Nat.add_sub_cancel] using fresh.2.2.1
    have edge := (fresh.2.2.2 u).mpr rfl
    rcases (W.2 n T p u).mp edge with old|(added|added)
    · exact notOld ⟨u,old⟩
    · exact notOld (trap p u added.1.1).1
    · rcases (trap u p added.1.1).2 with old|⟨axis,off⟩
      · exact notOld old
      · exact blocked_by_symmetric_pair S axis off edge fresh.2.2.2

  have left_jet_source_old {h n : Nat} {C : History} (W : Shape h C)
      (T : n<2*h) {p q : P} (J : leftJet h n p q) : meets C n p := by
    obtain ⟨m,_,hm,_,rfl,_⟩ := J
    have pEq : (2*(m:Int),(h:Int)+m) = roof h (2*m) := by
      simp only [roof,Int.natCast_mul,Prod.mk.injEq]
      omega
    exact ⟨roof h (2*m+1),keep_test_edge W (Nat.le_of_lt T)
      (.inl (.inl ⟨2*m,by omega,.inl ⟨pEq,rfl⟩⟩))⟩

  have jet_source_old {h n : Nat} {C : History} (W : Shape h C) (T : n<2*h)
      {p q : P} (J : jets h n p q) : meets C n p := by
    rcases J with L|R
    · exact left_jet_source_old W T L
    · obtain ⟨m,_,hm,_,P,_⟩ := R
      have pEq : p=swap (roof h (2*m)) := by
        rcases p with ⟨x,y⟩
        have px := congrArg Prod.snd P
        have py := congrArg Prod.fst P
        apply Prod.ext
        · change x = (h:Int)+(((2*m:Nat):Int)+1)/2
          change x = (h:Int)+m at px
          omega
        · change y = ((2*m:Nat):Int)
          change y = 2*(m:Int) at py
          omega
      exact ⟨swap (roof h (2*m+1)),keep_test_edge W (by omega)
        (.inl (.inl ⟨2*m,by omega,.inr ⟨pEq,rfl⟩⟩))⟩

  have final_jet_target_trapped {h n : Nat} {C : History} (W : Shape h C)
      (H : 2≤h) (T : n<2*h) (late : 2*h-4≤n)
      {p q : P} (J : jets h n p q) :
      meets C n q ∨ (swap q=q ∧ swap p≠p) := by
    have left (a b : P) (L : leftJet h n a b) :
        (b=roof h (2*h-2) ∨ b=swap (roof h (2*h-2))) ∨
        (swap b=b ∧ swap a≠a) := by
      obtain ⟨m,_,mh,eq,rfl,rfl⟩ := L
      have M : m=h-1 ∨ m=h-2 := by omega
      rcases M with M|M
      · left
        right
        apply Prod.ext <;> dsimp [swap,roof] <;> omega
      · right
        constructor
        · apply Prod.ext <;> simp only [swap] <;> omega
        · intro e
          have z := congrArg Prod.fst e
          simp only [swap] at z
          omega
    have sw (a : P) : swap (swap a)=a := rfl
    have oldLeft : meets C n (roof h (2*h-2)) :=
      ⟨roof h (2*h-2+1),keep_test_edge W (by omega)
        (.inl (.inl ⟨2*h-2,by omega,.inl ⟨rfl,rfl⟩⟩))⟩
    have oldRight : meets C n (swap (roof h (2*h-2))) :=
      ⟨swap (roof h (2*h-2+1)),keep_test_edge W (by omega)
        (.inl (.inl ⟨2*h-2,by omega,.inr ⟨rfl,rfl⟩⟩))⟩
    rcases J with L|R
    · rcases left p q L with (rfl|rfl)|axis
      · exact .inl oldLeft
      · exact .inl oldRight
      · exact .inr axis
    · rcases left (swap p) (swap q) R with (eq|eq)|⟨axis,off⟩
      · exact .inl (by simpa only [←eq,sw] using oldRight)
      · have e := congrArg swap eq
        rw [sw,sw] at e
        exact .inl (e ▸ oldLeft)
      · exact .inr ⟨axis.symm.trans (sw q),fun eq=>off ((sw p).trans eq.symm)⟩

  have quiet_from_last_four {h : Nat} {C : History} (W : Shape h C)
      (H : 2≤h) (S : ∀ n, n≤2*h → SymAt C n) :
      empty C (2*h-4) → empty C (2*h) := by
    intro initial
    have advance (n : Nat) (lower : 2*h-4≤n) (upper : n<2*h)
        (base : empty C n) : empty C (n+1) := by
      apply no_fresh_of_raw_traps W upper (S _ (by omega))
      intro p q move
      rcases move with ⟨u,fresh,_⟩|jet
      · exact (base _ _ fresh).elim
      · exact ⟨jet_source_old W upper jet,final_jet_target_trapped W H upper lower jet⟩
    have p1 := advance (2*h-4) (by omega) (by omega) initial
    have p2 := advance (2*h-3) (by omega) (by omega) (by simpa only [show 2*h-4+1=2*h-3 by omega] using p1)
    have p3 := advance (2*h-2) (by omega) (by omega) (by simpa only [show 2*h-3+1=2*h-2 by omega] using p2)
    have p4 := advance (2*h-1) (by omega) (by omega) (by simpa only [show 2*h-2+1=2*h-1 by omega] using p3)
    simpa only [show 2*h-1+1=2*h by omega] using p4

  have nominal_corner_traps (b : Int) {p u q : P}
      (H : (p=(b-5,b-4) ∧ u=(b-6,b-3)) ∨ (p=(b-4,b-5) ∧ u=(b-3,b-6)))
      (move : turn u p q) : swap q=q ∧ swap p≠p := by
    rcases q with ⟨x,y⟩
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      have A : b-5-(b-6)=1 := by omega
      have B : b-4-(b-3)=(-1) := by omega
      simp [turn,dxdy,A,B] at move
      constructor
      · apply Prod.ext <;> simp only [swap] <;> omega
      · intro e
        have f := congrArg Prod.fst e
        simp only [swap] at f
        omega

  have nominal_last_five {h : Nat} {C : History} (W : Shape h C) (H : 3≤h)
      (S : ∀ n, n≤2*h → SymAt C n)
      (cut : ∀ p u, freshHead everywhere C (2*h-5) p u →
        let b : Int := 2*h
        (p=(b-5,b-4) ∧ u=(b-6,b-3)) ∨ (p=(b-4,b-5) ∧ u=(b-3,b-6))) :
      empty C (2*h) := by
    apply quiet_from_last_four W (by omega) S
    have nEq : 2*h-5+1=2*h-4 := by omega
    rw [←nEq]
    apply no_fresh_of_raw_traps W (by omega) (S _ (by omega))
    intro p q move
    rcases move with ⟨u,fresh,e⟩|jet
    · exact ⟨source_old fresh,.inr (nominal_corner_traps _ (cut p u fresh) e)⟩
    · rcases jet with ⟨m,_,_,time,_,_⟩|⟨m,_,_,time,_,_⟩ <;> omega

  have swap_swap (p : P) : swap (swap p)=p := rfl

  have turn_no_loop (u p : P) : ¬turn u p p := by
    rcases u with ⟨a,b⟩
    rcases p with ⟨x,y⟩
    unfold turn dxdy
    dsimp only
    by_cases E : x-a=0 <;> by_cases F : y-b=0 <;> simp [E,F] <;> omega

  have turn_swap {u p q : P} (up : u≠p) (move : turn u p q) :
      turn (swap u) (swap p) (swap q) := by
    rcases u with ⟨a,b⟩
    rcases p with ⟨x,y⟩
    rcases q with ⟨j,k⟩
    have H : ¬(x-a=0 ∧ y-b=0) := by
      rintro ⟨E,F⟩
      exact up (Prod.ext (by omega) (by omega))
    simp only [turn,dxdy,swap] at move ⊢
    by_cases E : x-a=0 <;> by_cases F : y-b=0 <;> simp [E,F] at move ⊢
    all_goals first | exact (H ⟨E,F⟩).elim | omega

  have jet_no_loop (h n : Nat) (p : P) : ¬jets h n p p := by
    intro t
    rcases t with ⟨m,_,_,_,a,b⟩|⟨m,_,_,_,a,b⟩
    all_goals
      have x := congrArg Prod.fst (a.symm.trans b)
      simp only at x
      omega

  have shape_no_loop {h : Nat} {C : History} (W : Shape h C) (n : Nat)
      (N : n≤2*h) (p : P) : ¬C n p p := by
    induction n with
    | zero =>
      intro e
      have different := fixed_height_change ((W.1 _ _).mp e)
      exact different rfl
    | succ n ih =>
      intro e
      rcases (W.2 n (by omega) p p).mp e with old|(fresh|fresh)
      · exact ih (by omega) old
      · rcases fresh.1.1 with ⟨u,_,turn⟩|jet
        · exact turn_no_loop u p turn
        · exact jet_no_loop h n p jet
      · rcases fresh.1.1 with ⟨u,_,turn⟩|jet
        · exact turn_no_loop u p turn
        · exact jet_no_loop h n p jet

  have shape_undirected {h : Nat} {C : History} (W : Shape h C) (n : Nat)
      (N : n≤2*h) (p q : P) (e : C n p q) : C n q p := by
    induction n with
    | zero =>
      have initial := (W.1 _ _).mp e
      exact (W.1 _ _).mpr (initial.elim Or.inr Or.inl)
    | succ n ih =>
      have up : n<2*h := by omega
      apply (W.2 n up q p).mpr
      rcases (W.2 n up p q).mp e with old|(pq|qp)
      · exact .inl (ih (by omega) old)
      · exact .inr (.inr pq)
      · exact .inr (.inl qp)

  have fixed_direct_swap {h : Nat} {p q : P} (f : fixedDirect h p q) :
      fixedDirect h (swap p) (swap q) := by
    rcases f with ⟨i,hi,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩|⟨i,hi,rfl,edge⟩
    · exact .inl ⟨i,hi,.inr ⟨rfl,rfl⟩⟩
    · exact .inl ⟨i,hi,.inl ⟨swap_swap _,swap_swap _⟩⟩
    · let j := h-1-i
      have jl : j<h := by unfold j; omega
      have jCast : (j:Int)=(h:Int)-1-i := by unfold j; omega
      have mirror2 : (i:Int)=(h:Int)-1-(j:Int) := by rw [jCast]; omega
      have pEq : swap (rear h i)=rear h j := Prod.ext jCast.symm mirror2
      refine .inr ⟨j,jl,pEq,?_⟩
      rcases edge with rfl|rfl
      · right
        apply Prod.ext
        · exact jCast.symm
        · change (i:Int)+1=(h:Int)-(j:Int)
          rw [jCast]
          omega
      · left
        apply Prod.ext
        · change (h:Int)-(i:Int)=(j:Int)+1
          rw [jCast]
          omega
        · exact mirror2

  have jet_swap {h n : Nat} {p q : P} (f : jets h n p q) :
      jets h n (swap p) (swap q) := by
    rcases f with L|R
    · right
      simpa only [swap_swap] using L
    · exact .inl R

  have swap_fresh {C : History} {n : Nat} {p u : P}
      (S : SymAt C n) (P : SymAt C (n-1)) (f : freshHead everywhere C n p u) :
      freshHead everywhere C n (swap p) (swap u) := by
    obtain ⟨tr,pos,notOld,sing⟩ := f
    refine ⟨tr,pos,?_,?_⟩
    · rintro ⟨v,e⟩
      have z := P _ _ e
      rw [swap_swap] at z
      exact notOld ⟨_,z⟩
    · intro v
      constructor
      · intro e
        have z := S _ _ e
        rw [swap_swap] at z
        have eq := congrArg swap ((sing _).mp z)
        simpa only [swap_swap] using eq
      · rintro rfl
        exact S _ _ ((sing _).mpr rfl)

  have swap_candidate {C : History} {h n : Nat} {p q : P}
      (S : SymAt C n) (P : SymAt C (n-1)) (loop : ∀ p, ¬C n p p)
      (U : ∀ a b,C n a b→C n b a)
      (a : candidate everywhere C (jets h) n p q) :
      candidate everywhere C (jets h) n (swap p) (swap q) := by
    obtain ⟨offer,old,cross⟩ := a
    refine ⟨?_,?_,?_⟩
    · rcases offer with ⟨u,head,move⟩|jet
      · have different : u≠p := by
          rintro rfl
          exact loop _ ((head.2.2.2 _).mpr rfl)
        exact .inl ⟨swap u,swap_fresh S P head,turn_swap different move⟩
      · exact .inr (jet_swap jet)
    · intro e
      have z := S _ _ e
      simpa only [swap_swap] using old (by simpa only [swap_swap] using z)
    · rintro ⟨diag,edge⟩
      change C n (swap (crossB p q)) (swap (crossA p q)) at edge
      have flip := S _ _ edge
      rw [swap_swap,swap_swap] at flip
      exact cross ⟨⟨diag.2,diag.1⟩,U _ _ flip⟩

  have swap_added {C : History} {h n : Nat} {p q : P}
      (S : SymAt C n) (P : SymAt C (n-1)) (loop : ∀ p, ¬C n p p)
      (U : ∀ a b,C n a b→C n b a)
      (a : modelAdded everywhere C (jets h) n p q) :
      modelAdded everywhere C (jets h) n (swap p) (swap q) := by
    refine ⟨swap_candidate S P loop U a.1,?_⟩
    intro collision
    refine a.2 ⟨⟨collision.1.2,collision.1.1⟩,?_⟩
    rcases collision.2 with left|right
    · right
      change candidate everywhere C (jets h) n (swap (crossB p q)) (swap (crossA p q)) at left
      simpa only [swap_swap] using swap_candidate S P loop U left
    · left
      change candidate everywhere C (jets h) n (swap (crossA p q)) (swap (crossB p q)) at right
      simpa only [swap_swap] using swap_candidate S P loop U right

  have shape_mirror {h : Nat} {C : History} (W : Shape h C) (n : Nat)
      (N : n≤2*h) : SymAt C n := by
    induction n using Nat.strongRecOn with
    | ind n IH =>
      cases n with
      | zero =>
        intro p q e
        have initial := (W.1 _ _).mp e
        apply (W.1 _ _).mpr
        exact initial.elim (fun a=>.inl (fixed_direct_swap a)) (fun a=>.inr (fixed_direct_swap a))
      | succ n =>
        intro p q e
        have kt : n<2*h := by omega
        have one : SymAt C n := IH n (by omega) (by omega)
        have two : SymAt C (n-1) := IH (n-1) (by omega) (by omega)
        have noLoop := shape_no_loop W n (Nat.le_of_lt kt)
        have und := shape_undirected W n (Nat.le_of_lt kt)
        apply (W.2 n kt _ _).mpr
        rcases (W.2 n kt p q).mp e with old|(pq|qp)
        · exact .inl (one _ _ old)
        · exact .inr (.inl (swap_added one two noLoop und pq))
        · exact .inr (.inr (swap_added one two noLoop und qp))


  let onAxis (p : P) : Prop := p.1=p.2

  have axis_iff_swap (p : P) : onAxis p ↔ swap p=p := by
    constructor
    · intro h
      exact Prod.ext h.symm h
    · intro h
      exact (congrArg Prod.fst h).symm

  have seed_no_axis_pair {h : Nat} {p q : P}
      (f : fixed h p q) (a : onAxis p) (b : onAxis q) : False := by
    have D {p q : P} (f : fixedDirect h p q) (a : onAxis p) (b : onAxis q) : False := by
      rcases f with ⟨i,hi,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩|⟨i,hi,rfl,rfl|rfl⟩
      all_goals
        simp only [onAxis,swap,roof,rear,rearRight,rearUp,Int.natCast_add,
          Int.natCast_one] at a b
        omega
    exact f.elim (fun d=>D d a b) (fun d=>D d b a)

  have jet_no_axis_pair {h n : Nat} {p q : P}
      (f : jets h n p q) (a : onAxis p) (b : onAxis q) : False := by
    have D {p q : P} (f : leftJet h n p q) (a : onAxis p) (b : onAxis q) : False := by
      rcases f with ⟨m,_,_,_,rfl,rfl⟩
      simp only [onAxis] at a b
      omega
    exact f.elim (fun d=>D d a b) (fun d=>D d a.symm b.symm)

  let axisFree (C : History) (n : Nat) : Prop :=
    ∀ p q : P, onAxis p → onAxis q → ¬C n p q

  have no_axis_fresh_of_axisFree {C : History} {n : Nat} (B : axisFree C n)
      (S : SymAt C n) {p u : P} (A : onAxis p) :
      ¬freshHead everywhere C n p u := by
    intro f
    have e := (f.2.2.2 u).mpr rfl
    have mirror := S p u e
    rw [(axis_iff_swap p).mp A] at mirror
    have axisU := (axis_iff_swap u).mpr ((f.2.2.2 (swap u)).mp mirror)
    exact B p u A axisU e

  have no_diagonal_line_growth {h n : Nat} {C : History} (W : Shape h C)
      (N : n≤2*h) : axisFree C n := by
    induction n with
    | zero =>
      intro p q a b e
      exact seed_no_axis_pair ((W.1 p q).mp e) a b
    | succ n ih =>
      have t : n<2*h := by omega
      have old := ih (Nat.le_of_lt t)
      have S := shape_mirror W n (Nat.le_of_lt t)
      have impossible {p q : P} (a : onAxis p) (b : onAxis q)
          (r : raw everywhere C (jets h) n p q) : False := by
        rcases r with ⟨u,head,_⟩|jet
        · exact no_axis_fresh_of_axisFree old S a head
        · exact jet_no_axis_pair jet a b
      intro p q a b e
      rcases (W.2 n t p q).mp e with o|(pq|qp)
      · exact old p q a b o
      · exact impossible a b pq.1.1
      · exact impossible b a qp.1.1

  have no_diagonal_fresh_head {h n : Nat} {C : History} (W : Shape h C)
      (N : n≤2*h) {p u : P} (f : freshHead everywhere C n p u) :
      p.1≠p.2 :=
    fun a=> no_axis_fresh_of_axisFree (no_diagonal_line_growth W N) (shape_mirror W n N) a f

  have fresh_has_distinct_mirror {h n : Nat} {C : History} (W : Shape h C)
      (N : n≤2*h) {p u : P} (f : freshHead everywhere C n p u) :
      swap p≠p ∧ freshHead everywhere C n (swap p) (swap u) := by
    refine ⟨fun eq=>no_diagonal_fresh_head W N f ((axis_iff_swap p).mpr eq),?_⟩
    exact swap_fresh (shape_mirror W n N) (shape_mirror W (n-1) (by omega)) f


  have new_head_after_empty_requires_nozzle {h n : Nat} {C : History} (W : Shape h C)
      (T : n<2*h) (quiet : empty C n) {p u : P}
      (F : freshHead everywhere C (n+1) p u) : jets h n u p := by
    have notOld : ¬meets C n p := by simpa only [Nat.add_sub_cancel] using F.2.2.1
    have e := (F.2.2.2 u).mpr rfl
    rcases (W.2 n T p u).mp e with old|(forward|backward)
    · exact (notOld ⟨u,old⟩).elim
    · rcases forward.1.1 with ⟨v,live,_⟩|nozzle
      · exact (quiet p v live).elim
      · exact (notOld (jet_source_old W T nozzle)).elim
    · rcases backward.1.1 with ⟨v,live,_⟩|nozzle
      · exact (quiet u v live).elim
      · exact nozzle

  have quiet_odd_step {h n : Nat} {C : History} (W : Shape h C)
      (T : n<2*h) (odd : n%2=1) (quiet : empty C n) : empty C (n+1) := by
    intro p u F
    rcases new_head_after_empty_requires_nozzle W T quiet F with
      ⟨m,_,_,eq,_,_⟩|⟨m,_,_,eq,_,_⟩ <;> omega

  have pre_final_nozzle_packet {h : Nat} {C : History} (W : Shape h C)
      (H : 4≤h) (quiet : empty C (2*h-6)) {p u : P}
      (F : freshHead everywhere C (2*h-5) p u) :
        let b : Int := 2*h
        (p=(b-5,b-4) ∧ u=(b-6,b-3)) ∨ (p=(b-4,b-5) ∧ u=(b-3,b-6)) := by
    have t : 2*h-6+1=2*h-5 := by omega
    rw [←t] at F
    rcases new_head_after_empty_requires_nozzle W (by omega) quiet F with
      ⟨m,_,_,eq,U,P⟩|⟨m,_,_,eq,U,P⟩
    · rw [U,P]
      left
      refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩ <;> dsimp only <;> omega
    · have px := congrArg Prod.snd P
      have py := congrArg Prod.fst P
      have ux := congrArg Prod.snd U
      have uy := congrArg Prod.fst U
      simp only [swap] at px py ux uy
      right
      refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩ <;> dsimp only <;> omega

  have quiet_from_last_six {h : Nat} {C : History} (W : Shape h C) (H : 4≤h) :
      empty C (2*h-6) → empty C (2*h) := by
    intro quiet
    apply nominal_last_five W (by omega) (shape_mirror W)
    exact fun _ _ F => pre_final_nozzle_packet W H quiet F

  have quiet_from_last_seven {h : Nat} {C : History} (W : Shape h C) (H : 4≤h) :
      empty C (2*h-7) → empty C (2*h) := by
    intro quiet
    apply quiet_from_last_six W H
    have t : 2*h-7+1=2*h-6 := by omega
    rw [←t]
    exact quiet_odd_step W (by omega) (by omega) quiet


  have exact_upper_near_far_partition {h : Nat} {C : History}
      (W : Shape h C) (H : 4≤h)
      (far : ∀ p u, p.1<p.2 → p.1≤2*(h:Int)-32 →
        ¬freshHead everywhere C (2*h-7) p u)
      (near : ∀ p u, p.1<p.2 → 2*(h:Int)-32<p.1 →
        ¬freshHead everywhere C (2*h-7) p u) :
      empty C (2*h) := by
    apply quiet_from_last_seven W H
    have upper (p u : P) (a : p.1<p.2) :
        ¬freshHead everywhere C (2*h-7) p u := by
      by_cases f : p.1≤2*(h:Int)-32
      · exact far p u a f
      · exact near p u a (by omega)
    intro p u F
    by_cases a : p.1<p.2
    · exact upper p u a F
    · have d := no_diagonal_fresh_head W (by omega) F
      have mir := (fresh_has_distinct_mirror W (by omega) F).2
      have fp : (swap p).1<(swap p).2 := by
        simp only [swap]
        omega
      exact upper (swap p) (swap u) fp mir

  let Net := Finset Edge
  let Near (E : Net) (p u : Point) : Prop := u∈neighbors E p
  have edge_cases (p q : Point) :
      mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
    unfold mkEdge
    split <;> simp

  have edge_comm (p q : Point) : mkEdge p q = mkEdge q p := by
    unfold mkEdge
    split <;> split <;> simp only [Prod.ext_iff] <;> omega

  have edge_eq (p q r s : Point) :
      mkEdge p q = mkEdge r s ↔ (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
    constructor
    · intro h
      rcases edge_cases p q with a|a <;> rcases edge_cases r s with b|b <;>
        rw [a,b] at h <;> simp only [Prod.mk.injEq] at h <;> tauto
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · exact edge_comm _ _

  have edge_norm (p q : Point) :
      mkEdge (mkEdge p q).1 (mkEdge p q).2 = mkEdge p q := by
    rcases edge_cases p q with h|h <;> rw [h] <;> dsimp
    · exact h
    · exact (edge_comm _ _).trans h

  have edge_diag (p q : Point) :
      isDiag (mkEdge p q) = true ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
    rcases edge_cases p q with h|h <;> rw [h] <;> simp [isDiag, ne_comm]

  have edge_cross (p q : Point) :
      oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
    rcases edge_cases p q with h|h <;> rw [h]
    · rfl
    · exact edge_comm _ _

  have near_iff {S : Net} {p u : Point} :
      Near S p u ↔ (p,u) ∈ S ∨ (u,p) ∈ S := by
    constructor
    · intro h
      obtain ⟨⟨r,s⟩,he,eq⟩ := mem_image.mp (show u ∈ neighbors S p from h)
      simp only [mem_filter] at he
      rcases he with ⟨mem,rfl|rfl⟩
      · simp at eq
        subst u
        exact .inl mem
      · split at eq
        · dsimp at *
          subst_vars
          exact .inr mem
        · dsimp at eq
          subst u
          exact .inr mem
    · rintro (h|h)
      · exact mem_image.mpr ⟨(p,u), mem_filter.mpr ⟨h,.inl rfl⟩, by simp⟩
      · refine mem_image.mpr ⟨(u,p), mem_filter.mpr ⟨h,.inr rfl⟩, ?_⟩
        by_cases a : u = p <;> simp [a]

  have edge_near {S : Net} {p u : Point} (h : mkEdge p u ∈ S) : Near S p u := by
    apply near_iff.mpr
    rcases edge_cases p u with a|a <;> rw [a] at h <;> tauto


  let eRel (S : Finset Edge) (p q : Point) : Prop := mkEdge p q ∈ S
  let vertices (S : Finset Edge) : Finset Point := S.biUnion fun e=>{e.1,e.2}
  have mk_swap (p q : Point) : mkEdge p q = mkEdge q p := edge_comm _ _
  have canon_mk (p q : Point) : mkEdge (mkEdge p q).1 (mkEdge p q).2=mkEdge p q := edge_norm _ _
  let canon (S : Finset Edge) : Prop := ∀ e ∈ S, mkEdge e.1 e.2 = e

  let walls (h : Nat) : Finset Edge :=
    ((Finset.range h).biUnion (fun i =>
       {mkEdge (rear h i) (rearRight h i),mkEdge (rear h i) (rearUp h i)})) ∪
    ((Finset.range (2*h)).biUnion (fun i =>
       {mkEdge (roof h i) (roof h (i+1)),mkEdge (swap (roof h i)) (swap (roof h (i+1)))}))

  let jetDeck (h n : Nat) : Finset Edge :=
    if 3 ≤ n+1 ∧ n+1 ≤ 2*h ∧ (n+1)%2=1 then
      let p := roof h n
      let q := p+(1,-1)
      {(p,q),(swap p,swap q)}
    else ∅

  let canonize (S : Finset Edge) : Finset Edge := S.image (fun e=>mkEdge e.1 e.2)
  let ready (S : Finset Edge) (e : Edge) : Prop := isDiag e=false ∨ oppDiag e∉S

  let offers (L : Finset Edge) : Finset Edge :=
    L.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image (fun d=>mkEdge e.1 (e.1+d)))
  let roomRaw (h n : Nat) (L : Finset Edge) : Finset Edge := offers L ∪ canonize (jetDeck h n)
  let roomCandidates (h n : Nat) (S L : Finset Edge) : Finset Edge :=
    (roomRaw h n L).filter (fun e=>e∉S∧ready S e)
  let roomAdded (h n : Nat) (S L : Finset Edge) : Finset Edge :=
    let F := roomCandidates h n S L
    F.filter (ready F)
  let nextRoster (old new : Finset Edge) : Finset Edge :=
    let v := (vertices new \ vertices old).filter fun p=>(neighbors new p).card=1
    v.biUnion fun p=>(neighbors new p).image fun u=>(p,u)

  let state (h : Nat) : Nat → Finset Edge × Finset Edge :=
    Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (walls h,∅) (fun n z =>
      let a := roomAdded h n z.1 z.2
      (z.1∪a,nextRoster z.1 a))

  let hist (h : Nat) : History := fun n => eRel (state h n).1

  have edgeEnds {p q x y : Point} (e : mkEdge p q=mkEdge x y) :
      (p=x∧q=y) ∨ (p=y∧q=x) := (edge_eq _ _ _ _).mp e

  have neighbor_mk {S : Finset Edge} (C : canon S) (p q : Point) :
      q ∈ neighbors S p ↔ mkEdge p q∈S := by
    constructor
    · intro m
      rcases near_iff.mp m with a|a
      · rw [C (p,q) a]
        exact a
      · rw [mk_swap p q,C (q,p) a]
        exact a
    · exact edge_near

  have canon_union {S T : Finset Edge} (a : canon S) (b : canon T) : canon (S∪T) := by
    intro e h
    rcases Finset.mem_union.mp h with h|h
    · exact a e h
    · exact b e h

  have canonize_canon (S : Finset Edge) : canon (canonize S) := by
    intro e h
    obtain ⟨⟨p,q⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact canon_mk p q

  have walls_canon (h : Nat) : canon (walls h) := by
    intro e m
    simp only [walls,Finset.mem_union,Finset.mem_biUnion,Finset.mem_insert,
      Finset.mem_singleton] at m
    rcases m with ⟨_,_,rfl|rfl⟩|⟨_,_,rfl|rfl⟩
    all_goals exact canon_mk _ _

  have offers_canon (L : Finset Edge) : canon (offers L) := by
    intro e m
    obtain ⟨_,_,d⟩ := Finset.mem_biUnion.mp m
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp d
    exact canon_mk _ _

  have added_canon (h n : Nat) (S L : Finset Edge) : canon (roomAdded h n S L) := by
    intro e x
    apply canon_union (offers_canon L) (canonize_canon (jetDeck h n)) e
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp x).1).1

  have state_canon (h n : Nat) : canon (state h n).1 := by
    induction n with
    | zero => exact walls_canon h
    | succ n ih => exact canon_union ih (added_canon h n (state h n).1 (state h n).2)

  have mem_eRel_seed (h : Nat) {p q : Point} :
      hist h 0 p q ↔ fixed h p q := by
    change mkEdge p q∈walls h ↔ _
    simp only [walls,Finset.mem_union,Finset.mem_biUnion,Finset.mem_range,
      Finset.mem_insert,Finset.mem_singleton]
    unfold fixed fixedDirect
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

  have directedJet (h n : Nat) {p q : Point} :
      (p,q)∈jetDeck h n ↔ jets h n p q := by
    unfold jets leftJet jetDeck
    by_cases T : 3 ≤ n+1 ∧ n+1 ≤ 2*h ∧ (n+1)%2=1
    · let m := n/2
      have eq : n=2*m := by omega
      have lo : 1 ≤ m := by omega
      have hi : m < h := by omega
      have w : roof h n=(2*(m:ℤ),(h:ℤ)+m) := by
        apply Prod.ext <;> dsimp [roof] <;> omega
      rw [if_pos T,w]
      have dest : ((2*(m:ℤ),(h:ℤ)+m):Point)+(1,-1)=(2*(m:ℤ)+1,(h:ℤ)+m-1) := by
        exact Prod.ext rfl (by change (h:ℤ)+m+(-1)=(h:ℤ)+m-1; omega)
      dsimp only
      rw [dest]
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,swap]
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

  have vertices_eRel {S : Finset Edge} (C : canon S) (p : Point) :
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
      exact ⟨mkEdge p u,h,by rcases edge_cases p u with a|a <;> simp [a]⟩

  have roster_iff {S a : Finset Edge} (CS : canon S) (Ca : canon a) (p u : Point) :
      (p,u)∈nextRoster S a ↔ (¬∃v,eRel S p v) ∧ single (fun _=>eRel (S∪a)) 0 p u := by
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

  have state_live {h n : Nat} {p u : Point} :
      (p,u)∈(state h n).2 ↔ freshHead everywhere (hist h) n p u := by
    cases n with
    | zero => simp [state,freshHead]
    | succ n =>
      have rr := roster_iff (state_canon h n)
        (added_canon h n (state h n).1 (state h n).2) p u
      simpa [state,freshHead,everywhere,meets,hist,single] using rr

  have turn_iff {u p q : Point} :
      (q-p)∈branchDirs (p-u) ↔ turn u p q := by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    rcases u with ⟨x,y⟩
    by_cases X : a-x=0 <;> by_cases Y : b-y=0 <;>
      simp [branchDirs,turn,dxdy,Prod.sub_def,Prod.mk.injEq,X,Y] <;> omega

  have raw_iff_directed (h n : Nat) (p q : Point) :
      mkEdge p q∈roomRaw h n (state h n).2 ↔
        raw everywhere (hist h) (jets h) n p q ∨
        raw everywhere (hist h) (jets h) n q p := by
    simp only [roomRaw,offers,canonize,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image,
      List.mem_toFinset]
    unfold raw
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

  have ready_iff (S : Finset Edge) (p q : Point) :
      ready S (mkEdge p q) ↔ ¬(diag p q ∧ mkEdge (crossA p q) (crossB p q)∈S) := by
    unfold ready
    rw [edge_cross,mk_swap (p.1,q.2) (q.1,p.2)]
    have d := edge_diag p q
    unfold diag crossA crossB
    cases h : isDiag (mkEdge p q) <;> simp [h] at d ⊢ <;> tauto

  have candidates_iff_directed (h n : Nat) (p q : Point) :
      mkEdge p q∈roomCandidates h n (state h n).1 (state h n).2 ↔
        candidate everywhere (hist h) (jets h) n p q ∨
        candidate everywhere (hist h) (jets h) n q p := by
    rw [roomCandidates,Finset.mem_filter,raw_iff_directed,ready_iff]
    have crossEq : mkEdge (crossA q p) (crossB q p) = mkEdge (crossA p q) (crossB p q) :=
      mk_swap _ _
    have de : diag q p↔diag p q :=
      ⟨fun z=>⟨z.1.symm,z.2.symm⟩,fun z=>⟨z.1.symm,z.2.symm⟩⟩
    simp only [candidate,hist,eRel,crossEq,de,mk_swap q p]
    tauto

  have added_iff_directed (h n : Nat) (p q : Point) :
      mkEdge p q∈roomAdded h n (state h n).1 (state h n).2 ↔
        modelAdded everywhere (hist h) (jets h) n p q ∨
        modelAdded everywhere (hist h) (jets h) n q p := by
    rw [roomAdded,Finset.mem_filter,ready_iff,candidates_iff_directed,candidates_iff_directed]
    have de : diag p q↔diag q p := by simp [diag,ne_comm]
    simp only [modelAdded,meetsCross,←de]
    unfold crossA crossB
    tauto

  have has_shape (h : Nat) : Shape h (hist h) := by
    refine ⟨fun _ _=>mem_eRel_seed h,?_⟩
    intro n _ p q
    change mkEdge p q∈(state h n).1 ∪ roomAdded h n (state h n).1 (state h n).2 ↔ _
    rw [Finset.mem_union,added_iff_directed]
    rfl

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
  have jet_time (h n : ℕ) :
      (3≤n+1 ∧ n+1≤2*h ∧ (n+1)%2=1) ↔ (2≤n ∧ n<2*h ∧ n%2=0) := by omega
  have jet_exact (h n : ℕ) :
      canonize (jetDeck h n) =
        ((if 2≤n ∧ n<2*h ∧ n%2=0 then
            let p:=roof h n; let q:=p+(1,-1)
            ({mkEdge p q,mkEdge (swap p) (swap q)} : Finset Edge)
          else ∅).image (fun e=>mkEdge e.1 e.2)) := by
    unfold canonize jetDeck
    rw [jet_time]
    split
    · simp only [Finset.image_insert,Finset.image_singleton,canon_mk]
    · simp only [Finset.image_empty]
  have rear_right_literal (h i : ℕ) : rear h i+(1,0)=rearRight h i := by
    apply Prod.ext
    · rfl
    · change (h:ℤ)-1-(i:ℤ)+0=(h:ℤ)-1-i
      omega
  have rear_up_literal (h i : ℕ) : rear h i+(0,1)=rearUp h i := by
    apply Prod.ext
    · change (i:ℤ)+0=(i:ℤ)
      omega
    · change (h:ℤ)-1-(i:ℤ)+1=(h:ℤ)-i
      omega
  have wall_exact (h : ℕ) :
      walls h =
        ((Finset.range h).biUnion (fun i =>
          let p : Point := (i,(h:ℤ)-1-i)
          {mkEdge p (p+(1,0)),mkEdge p (p+(0,1))})) ∪
        ((Finset.range (2*h)).biUnion (fun i =>
          {mkEdge (roof h i) (roof h (i+1)),mkEdge (swap (roof h i)) (swap (roof h (i+1)))})) := by
    change walls h =
      ((Finset.range h).biUnion (fun i =>
        {mkEdge (rear h i) (rear h i+(1,0)),mkEdge (rear h i) (rear h i+(0,1))})) ∪ _
    simp only [walls,rear_right_literal,rear_up_literal]
  have board_exact (h t : ℕ) : C h t = state h t := by
    induction t with
    | zero =>
      exact congrArg (fun e : Finset Edge => (e,(∅ : Finset Edge))) (wall_exact h).symm
    | succ t ih =>
      have unfoldC : C h (t+1) =
          (let z := C h t
           let p := roof h t
           let jets := if 2≤t ∧ t<2*h ∧ t%2=0
             then ({mkEdge p (p+(1,-1)),mkEdge (swap p) (swap (p+(1,-1)))} : Finset Edge)
             else ∅
           let raw := offers z.2 ∪ jets.image (fun e=>mkEdge e.1 e.2)
           let f := raw.filter (fun e=>e∉z.1 ∧ ready z.1 e)
           let s := f.filter (ready f)
           (z.1∪s,nextRoster z.1 s)) := by rfl
      rw [unfoldC,ih]
      have unfoldS : state h (t+1) =
          (let z := state h t
           let s := roomAdded h t z.1 z.2
           (z.1∪s,nextRoster z.1 s)) := by rfl
      rw [unfoldS]
      simp only [roomAdded,roomCandidates,roomRaw,jet_exact]
  intro far near k
  change (C (2^k) (2*2^k)).2=∅
  by_cases small : k<2
  · interval_cases k <;> decide +kernel
  have hbig : 4≤(2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤k)
  let h : ℕ := 2^k
  change (C h (2*h)).2=∅
  change ∀ k : ℕ, 2≤k → let h : ℕ:=2^k; ∀ p u : Point, p.1<p.2 →
    p.1≤2*(h:ℤ)-32 → (p,u)∉(C h (2*h-7)).2 at far
  change ∀ k : ℕ, 2≤k → let h : ℕ:=2^k; ∀ p u : Point, p.1<p.2 →
    2*(h:ℤ)-32<p.1 → (p,u)∉(C h (2*h-7)).2 at near
  have far0 (p u : Point) (high : p.1<p.2) (bound : p.1≤2*(h:ℤ)-32) :
      ¬freshHead everywhere (hist h) (2*h-7) p u := by
    intro hot
    have occurs := state_live.mpr hot
    rw [←board_exact h (2*h-7)] at occurs
    exact far k (by omega) p u high bound occurs
  have near0 (p u : Point) (high : p.1<p.2) (bound : 2*(h:ℤ)-32<p.1) :
      ¬freshHead everywhere (hist h) (2*h-7) p u := by
    intro hot
    have occurs := state_live.mpr hot
    rw [←board_exact h (2*h-7)] at occurs
    exact near k (by omega) p u high bound occurs
  rw [board_exact h (2*h)]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ hot
  exact exact_upper_near_far_partition (has_shape h) hbig far0 near0 p u (state_live.mp hot)

end OMA.R_oeis_a194697_R1_H1_R1_H1_R1
