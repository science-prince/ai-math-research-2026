
namespace Wider70CappedRail
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier Wider70HalfRoom Wider70FoldedExact

def up (h : Nat) (p : P) : P := (p.1,p.2+h)
def down (h : Nat) (p : P) : P := (p.1,p.2-h)
def cap (h : Nat) (p : P) : Prop := p.1≤p.2+h
def rim (h : Nat) (p : P) : Prop := p.1=p.2+h
def core (h : Nat) (p : P) : Prop := p.1<p.2+h

def flatRoof (i : Nat) : P := (i,((i:Int)+1)/2)
def flatRear (i : Nat) : P := (i,-1-(i:Int))
def flatRight (i : Nat) : P := ((i:Int)+1,-1-(i:Int))
def flatUp (i : Nat) : P := (i,-(i:Int))

def flatDirect (p q : P) : Prop :=
  (∃ i:Nat,p=flatRoof i ∧ q=flatRoof (i+1)) ∨
  (∃ i:Nat,p=flatRear i ∧ (q=flatRight i ∨ q=flatUp i))

def flatWalls (p q : P) : Prop := flatDirect p q ∨ flatDirect q p

def flatJets (n : Nat) (p q : P) : Prop :=
  ∃ m:Nat, 1≤m ∧ n=2*m ∧ p=(2*(m:Int),(m:Int)) ∧ q=(2*(m:Int)+1,(m:Int)-1)

theorem up_down (h : Nat) (p : P) : up h (down h p)=p := by
  exact Prod.ext rfl (by change p.2-(h:Int)+h=p.2; omega)

theorem down_up (h : Nat) (p : P) : down h (up h p)=p := by
  exact Prod.ext rfl (by change p.2+(h:Int)-h=p.2; omega)

theorem up_injective (h : Nat) {p q : P} (eq : up h p=up h q) : p=q := by
  have D := congrArg (down h) eq
  simpa only [down_up] using D

theorem up_roof (h i : Nat) : up h (flatRoof i)=roof h i := by
  exact Prod.ext rfl (by change ((i:Int)+1)/2+(h:Int)=h+((i:Int)+1)/2; omega)

theorem up_rear (h i : Nat) : up h (flatRear i)=rear h i := by
  exact Prod.ext rfl (by change -1-(i:Int)+(h:Int)=h-1-i; omega)

theorem up_right (h i : Nat) : up h (flatRight i)=rearRight h i := by
  exact Prod.ext rfl (by change -1-(i:Int)+(h:Int)=h-1-i; omega)

theorem up_vert (h i : Nat) : up h (flatUp i)=rearUp h i := by
  exact Prod.ext rfl (by change -(i:Int)+(h:Int)=h-i; omega)

theorem clipped_direct_seed_iff (h : Nat) (p q : P)
    (a : cap h p) (b : cap h q) (notBoth : ¬(rim h p ∧ rim h q)) :
    fixedDirect h (up h p) (up h q) ↔ flatDirect p q := by
  constructor
  · rintro (⟨i,hi,((⟨e,f⟩)|(⟨e,_⟩))⟩|⟨i,_,e,f|f⟩)
    · exact .inl ⟨i,up_injective h (e.trans (up_roof h i).symm),
        up_injective h (f.trans (up_roof h (i+1)).symm)⟩
    · have g : (up h p).1≤(up h p).2 := a
      rw [e] at g
      simp only [NarrowRoomWall.swap,roof] at g
      omega
    · exact .inr ⟨i,up_injective h (e.trans (up_rear h i).symm),
        .inl (up_injective h (f.trans (up_right h i).symm))⟩
    · exact .inr ⟨i,up_injective h (e.trans (up_rear h i).symm),
        .inr (up_injective h (f.trans (up_vert h i).symm))⟩
  · rintro (⟨i,rfl,rfl⟩|⟨i,rfl,rfl|rfl⟩)
    · have t : i<2*h := by
        simp only [cap,flatRoof,Int.natCast_add,Int.natCast_one] at a b
        simp only [rim,flatRoof,Int.natCast_add,Int.natCast_one] at notBoth
        omega
      exact .inl ⟨i,t,.inl ⟨up_roof h i,up_roof h (i+1)⟩⟩
    · have t : i<h := by simp only [cap,flatRear] at a; omega
      exact .inr ⟨i,t,up_rear h i,.inl (up_right h i)⟩
    · have t : i<h := by simp only [cap,flatRear] at a; omega
      exact .inr ⟨i,t,up_rear h i,.inr (up_vert h i)⟩

theorem normalized_walls_exact {h : Nat} {C : History} (W : Shape h C) (p q : P) :
    projected C 0 (up h p) (up h q) ↔
      cap h p ∧ cap h q ∧ ¬(rim h p ∧ rim h q) ∧ flatWalls p q := by
  constructor
  · rintro ⟨e,a,b⟩
    have fixed := (W.seed _ _).mp e
    have noRim : ¬(rim h p ∧ rim h q) := fun z=>seed_no_axis_pair fixed z.1 z.2
    refine ⟨a,b,noRim,?_⟩
    rcases fixed with f|f
    · exact .inl ((clipped_direct_seed_iff h p q a b noRim).mp f)
    · exact .inr ((clipped_direct_seed_iff h q p b a (fun z=>noRim ⟨z.2,z.1⟩)).mp f)
  · rintro ⟨a,b,notBoth,j⟩
    refine ⟨(W.seed _ _).mpr ?_,a,b⟩
    rcases j with F|F
    · exact .inl ((clipped_direct_seed_iff h p q a b notBoth).mpr F)
    · exact .inr ((clipped_direct_seed_iff h q p b a (fun z=>notBoth ⟨z.2,z.1⟩)).mpr F)

theorem normalized_offers_exact (h n : Nat) (p q : P)
    (a : cap h p) (b : cap h q) :
    jets h n (up h p) (up h q) ↔ flatJets n p q := by
  constructor
  · rintro (⟨m,lo,_,time,e,f⟩|⟨m,_,hi,_,e,_⟩)
    · refine ⟨m,lo,time,up_injective h ?_,up_injective h ?_⟩
      · refine e.trans ?_
        exact Prod.ext rfl (by simp only [up]; omega)
      · refine f.trans ?_
        exact Prod.ext rfl (by simp only [up]; omega)
    · have E : (up h p).1≤(up h p).2 := a
      have z := congrArg swap e
      rw [swap_swap] at z
      rw [z] at E
      simp only [NarrowRoomWall.swap] at E
      omega
  · rintro ⟨m,lo,time,rfl,rfl⟩
    have hi : m<h := by simp only [cap] at b; omega
    refine .inl ⟨m,lo,hi,time,Prod.ext rfl ?_,Prod.ext rfl ?_⟩
    · simp only [up]; omega
    · simp only [up]; omega

#print axioms Wider70CappedRail.normalized_walls_exact
#print axioms Wider70CappedRail.normalized_offers_exact
end Wider70CappedRail

namespace Wider70CappedRail
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier Wider70HalfRoom Wider70FoldedExact

def translate (h : Nat) (G : History) : History :=
  fun n p q=>G n (up h p) (up h q)

def normalRoom (h : Nat) (C : History) : History :=
  translate h (projected C)

theorem meets_translate (h : Nat) (G : History) (n : Nat) (p : P) :
    meets (translate h G) n p ↔ meets G n (up h p) := by
  constructor
  · rintro ⟨q,e⟩
    exact ⟨up h q,e⟩
  · rintro ⟨q,e⟩
    refine ⟨down h q,?_⟩
    simpa only [translate,up_down] using e

theorem single_translate (h : Nat) (G : History) (n : Nat) (p q : P) :
    single (translate h G) n p q ↔ single G n (up h p) (up h q) := by
  constructor
  · intro A v
    constructor
    · intro e
      have B : translate h G n p (down h v) := by
        simpa only [translate,up_down] using e
      have r := congrArg (up h) ((A _).mp B)
      simpa only [up_down] using r
    · intro e
      have b := congrArg (down h) e
      rw [down_up] at b
      have R := (A _).mpr b
      simpa only [translate,up_down] using R
  · intro A v
    constructor
    · intro e
      exact up_injective h ((A (up h v)).mp e)
    · intro e
      exact (A (up h v)).mpr (congrArg (up h) e)

theorem fresh_translate (h : Nat) (G : History) (n : Nat) (p q : P) :
    freshHead (core h) (translate h G) n p q ↔
      freshHead lower G n (up h p) (up h q) := by
  simp only [freshHead,meets_translate,single_translate]
  rfl

theorem dxdy_up (h : Nat) (p q : P) : dxdy (up h p) (up h q)=dxdy p q := by
  exact Prod.ext rfl (by change q.2+(h:Int)-(p.2+h)=q.2-p.2; omega)

theorem turn_up (h : Nat) (u p q : P) : turn (up h u) (up h p) (up h q) ↔ turn u p q := by
  simp only [turn,dxdy_up]

theorem diag_up (h : Nat) (p q : P) : diag (up h p) (up h q) ↔ diag p q := by
  simp only [diag,up]
  omega

theorem crossA_up (h : Nat) (p q : P) : crossA (up h p) (up h q)=up h (crossA p q) := rfl
theorem crossB_up (h : Nat) (p q : P) : crossB (up h p) (up h q)=up h (crossB p q) := rfl

theorem normal_raw_iff (h n : Nat) (G : History) (p q : P) (a : cap h p) (b : cap h q) :
    raw (core h) (translate h G) flatJets n p q ↔
    raw lower G (jets h) n (up h p) (up h q) := by
  constructor
  · rintro (⟨u,f,T⟩|J)
    · exact .inl ⟨up h u,(fresh_translate h G n p u).mp f,(turn_up h u p q).mpr T⟩
    · exact .inr ((normalized_offers_exact h n p q a b).mpr J)
  · rintro (⟨u,f,T⟩|J)
    · have F := (fresh_translate h G n p (down h u)).mpr (by simpa only [up_down] using f)
      have U := (turn_up h (down h u) p q).mp (by simpa only [up_down] using T)
      exact .inl ⟨down h u,F,U⟩
    · exact .inr ((normalized_offers_exact h n p q a b).mp J)

theorem normal_candidate_iff (h n : Nat) (G : History) (p q : P) (a : cap h p) (b : cap h q) :
    candidate (core h) (translate h G) flatJets n p q ↔
    candidate lower G (jets h) n (up h p) (up h q) := by
  simp only [candidate,normal_raw_iff h n G p q a b,diag_up,crossA_up,crossB_up,translate]

theorem normal_added_iff {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    (p q : P) (a : cap h p) (b : cap h q) :
    modelAdded (core h) (normalRoom h C) flatJets n p q ↔
    modelAdded lower (projected C) (jets h) n (up h p) (up h q) := by
  have cand := normal_candidate_iff h n (projected C) p q a b
  have cEq (R : raw lower (projected C) (jets h) n (up h p) (up h q)) :
      meetsCross (core h) (normalRoom h C) flatJets n p q ↔
      meetsCross lower (projected C) (jets h) n (up h p) (up h q) := by
    have actual := (raw_projected_exact W N (up h p) (up h q) a).mpr R
    obtain ⟨L,R⟩ := raw_opposite_remains_closed W N (p:=up h p) (q:=up h q) a b actual
    rw [crossA_up] at L
    rw [crossB_up] at R
    have l : cap h (crossA p q) := L
    have r : cap h (crossB p q) := R
    simp only [meetsCross,normalRoom,diag_up,crossA_up,crossB_up,
      normal_candidate_iff h n (projected C) _ _ l r,
      normal_candidate_iff h n (projected C) _ _ r l]
  constructor
  · rintro ⟨M,E⟩
    have O := cand.mp M
    exact ⟨O,fun a=>E ((cEq O.1).mpr a)⟩
  · rintro ⟨M,E⟩
    exact ⟨cand.mpr M,fun a=>E ((cEq M.1).mp a)⟩

structure CappedShape (h : Nat) (F : History) : Prop where
  seed : ∀ p q, F 0 p q ↔ cap h p ∧ cap h q ∧ ¬(rim h p ∧ rim h q) ∧ flatWalls p q
  step : ∀ n, n<2*h → ∀ p q, F (n+1) p q ↔
    cap h p ∧ cap h q ∧ (F n p q ∨
      modelAdded (core h) F flatJets n p q ∨ modelAdded (core h) F flatJets n q p)

theorem normalized_autonomous_room {h : Nat} {C : History} (W : Shape h C) :
    CappedShape h (normalRoom h C) := by
  constructor
  · exact normalized_walls_exact W
  · intro n N p q
    have H := (exact_half_room_recurrence W).step n N (up h p) (up h q)
    constructor
    · intro E
      rcases H.mp E with ⟨a,b,old|pq|qp⟩
      · exact ⟨a,b,.inl old⟩
      · exact ⟨a,b,.inr (.inl ((normal_added_iff W (Nat.le_of_lt N) p q a b).mpr pq))⟩
      · exact ⟨a,b,.inr (.inr ((normal_added_iff W (Nat.le_of_lt N) q p b a).mpr qp))⟩
    · rintro ⟨a,b,old|pq|qp⟩
      · exact H.mpr ⟨a,b,.inl old⟩
      · exact H.mpr ⟨a,b,.inr (.inl ((normal_added_iff W (Nat.le_of_lt N) p q a b).mp pq))⟩
      · exact H.mpr ⟨a,b,.inr (.inr ((normal_added_iff W (Nat.le_of_lt N) q p b a).mp qp))⟩

theorem normal_exhaustion_exact {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h) :
    (∀ p q, ¬freshHead (core h) (normalRoom h C) n p q) ↔ empty C n := by
  rw [←exact_half_exhaustion_iff W N]
  constructor
  · intro H p q F
    have f := (fresh_translate h (projected C) n (down h p) (down h q)).mpr (by
      simpa only [up_down] using F)
    exact H _ _ f
  · intro H p q F
    exact H _ _ ((fresh_translate h (projected C) n p q).mp F)

#print axioms Wider70CappedRail.normal_added_iff
#print axioms Wider70CappedRail.normalized_autonomous_room
#print axioms Wider70CappedRail.normal_exhaustion_exact
end Wider70CappedRail
