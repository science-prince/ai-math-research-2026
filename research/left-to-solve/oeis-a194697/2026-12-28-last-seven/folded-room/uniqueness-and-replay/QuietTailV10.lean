import ConcreteRoomV1

namespace Wider70QuietTail
open NarrowRoomSimulation NarrowRoomWall

abbrev SymAt (C : History) (n : Nat) :=
  ∀ p q, C n p q → C n (swap p) (swap q)

abbrev empty (C : History) (n : Nat) :=
  ∀ p u, ¬freshHead everywhere C n p u

theorem source_old {C : History} {n : Nat} {p q : P}
    (a : freshHead everywhere C n p q) : meets C n p :=
  ⟨q,(a.2.2.2 _).mpr rfl⟩

theorem blocked_by_symmetric_pair {C : History} {n : Nat} {p u : P}
    (S : SymAt C n) (axis : swap p=p) (off : swap u≠u) (e : C n p u) :
    ¬single C n p u := by
  intro single
  have other := S p u e
  rw [axis] at other
  exact off ((single _).mp other)

theorem no_fresh_of_raw_traps {h n : Nat} {C : History}
    (W : Shape h C) (T : n<2*h) (S : SymAt C (n+1))
    (trap : ∀ p q, raw everywhere C (jets h) n p q →
      meets C n p ∧ (meets C n q ∨ (swap q=q ∧ swap p≠p))) :
    empty C (n+1) := by
  intro p u fresh
  have notOld : ¬meets C n p := by simpa only [Nat.add_sub_cancel] using fresh.2.2.1
  have edge := (fresh.2.2.2 u).mpr rfl
  rcases (W.step n T p u).mp edge with old|(added|added)
  · exact notOld ⟨u,old⟩
  · exact notOld (trap p u added.1.1).1
  · rcases (trap u p added.1.1).2 with old|⟨axis,off⟩
    · exact notOld old
    · exact blocked_by_symmetric_pair S axis off edge fresh.2.2.2

theorem left_jet_source_old {h n : Nat} {C : History} (W : Shape h C)
    (T : n<2*h) {p q : P} (J : leftJet h n p q) : meets C n p := by
  obtain ⟨m,_,hm,_,rfl,_⟩ := J
  have pEq : (2*(m:Int),(h:Int)+m) = roof h (2*m) := by
    simp only [roof,Int.natCast_mul,Prod.mk.injEq]
    omega
  exact ⟨roof h (2*m+1),keep_test_edge W (Nat.le_of_lt T)
    (.inl (.inl ⟨2*m,by omega,.inl ⟨pEq,rfl⟩⟩))⟩

theorem jet_source_old {h n : Nat} {C : History} (W : Shape h C) (T : n<2*h)
    {p q : P} (J : jets h n p q) : meets C n p := by
  rcases J with L|R
  · exact left_jet_source_old W T L
  · obtain ⟨m,_,hm,_,P,_⟩ := R
    have pEq : p=swap (roof h (2*m)) := by
      rcases p with ⟨x,y⟩
      simp only [NarrowRoomWall.swap,Prod.mk.injEq] at P
      simp only [NarrowRoomWall.swap,roof,Prod.mk.injEq,Int.natCast_mul]
      omega
    exact ⟨swap (roof h (2*m+1)),keep_test_edge W (by omega)
      (.inl (.inl ⟨2*m,by omega,.inr ⟨pEq,rfl⟩⟩))⟩

theorem final_jet_target_trapped {h n : Nat} {C : History} (W : Shape h C)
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
      simp only [NarrowRoomWall.swap,roof,Prod.mk.injEq]
      omega
    · right
      constructor
      · apply Prod.ext <;> simp only [NarrowRoomWall.swap] <;> omega
      · intro e
        have z := congrArg Prod.fst e
        simp only [NarrowRoomWall.swap] at z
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

theorem quiet_from_last_four {h : Nat} {C : History} (W : Shape h C)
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

theorem nominal_corner_traps (b : Int) {p u q : P}
    (H : (p=(b-5,b-4) ∧ u=(b-6,b-3)) ∨ (p=(b-4,b-5) ∧ u=(b-3,b-6)))
    (move : turn u p q) : swap q=q ∧ swap p≠p := by
  rcases q with ⟨x,y⟩
  rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    have A : b-5-(b-6)=1 := by omega
    have B : b-4-(b-3)=(-1) := by omega
    simp [turn,dxdy,A,B] at move
    constructor
    · apply Prod.ext <;> simp only [NarrowRoomWall.swap] <;> omega
    · intro e
      have f := congrArg Prod.fst e
      simp only [NarrowRoomWall.swap] at f
      omega

theorem nominal_last_five {h : Nat} {C : History} (W : Shape h C) (H : 3≤h)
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

theorem swap_swap (p : P) : swap (swap p)=p := rfl

theorem turn_no_loop (u p : P) : ¬turn u p p := by
  rcases u with ⟨a,b⟩
  rcases p with ⟨x,y⟩
  unfold turn dxdy
  dsimp only
  by_cases E : x-a=0 <;> by_cases F : y-b=0 <;> simp [E,F] <;> omega

theorem turn_swap {u p q : P} (up : u≠p) (move : turn u p q) :
    turn (swap u) (swap p) (swap q) := by
  rcases u with ⟨a,b⟩
  rcases p with ⟨x,y⟩
  rcases q with ⟨j,k⟩
  have H : ¬(x-a=0 ∧ y-b=0) := by
    rintro ⟨E,F⟩
    exact up (Prod.ext (by omega) (by omega))
  simp only [turn,dxdy,NarrowRoomWall.swap] at move ⊢
  by_cases E : x-a=0 <;> by_cases F : y-b=0 <;> simp [E,F] at move ⊢
  all_goals first | exact (H ⟨E,F⟩).elim | omega

theorem jet_no_loop (h n : Nat) (p : P) : ¬jets h n p p := by
  intro t
  rcases t with ⟨m,_,_,_,a,b⟩|⟨m,_,_,_,a,b⟩
  all_goals
    have x := congrArg Prod.fst (a.symm.trans b)
    simp only at x
    omega

theorem shape_no_loop {h : Nat} {C : History} (W : Shape h C) (n : Nat)
    (N : n≤2*h) (p : P) : ¬C n p p := by
  induction n with
  | zero =>
    intro e
    have different := fixed_height_change ((W.seed _ _).mp e)
    exact different rfl
  | succ n ih =>
    intro e
    rcases (W.step n (by omega) p p).mp e with old|(fresh|fresh)
    · exact ih (by omega) old
    · rcases fresh.1.1 with ⟨u,_,turn⟩|jet
      · exact turn_no_loop u p turn
      · exact jet_no_loop h n p jet
    · rcases fresh.1.1 with ⟨u,_,turn⟩|jet
      · exact turn_no_loop u p turn
      · exact jet_no_loop h n p jet

theorem shape_undirected {h : Nat} {C : History} (W : Shape h C) (n : Nat)
    (N : n≤2*h) (p q : P) (e : C n p q) : C n q p := by
  induction n with
  | zero =>
    have initial := (W.seed _ _).mp e
    exact (W.seed _ _).mpr (initial.elim Or.inr Or.inl)
  | succ n ih =>
    have up : n<2*h := by omega
    apply (W.step n up q p).mpr
    rcases (W.step n up p q).mp e with old|(pq|qp)
    · exact .inl (ih (by omega) old)
    · exact .inr (.inr pq)
    · exact .inr (.inl qp)

theorem fixed_direct_swap {h : Nat} {p q : P} (f : fixedDirect h p q) :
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

theorem jet_swap {h n : Nat} {p q : P} (f : jets h n p q) :
    jets h n (swap p) (swap q) := by
  rcases f with L|R
  · right
    simpa only [swap_swap] using L
  · exact .inl R

theorem swap_fresh {C : History} {n : Nat} {p u : P}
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

theorem swap_candidate {C : History} {h n : Nat} {p q : P}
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

theorem swap_added {C : History} {h n : Nat} {p q : P}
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

theorem shape_mirror {h : Nat} {C : History} (W : Shape h C) (n : Nat)
    (N : n≤2*h) : SymAt C n := by
  induction n using Nat.strongRecOn with
  | ind n IH =>
    cases n with
    | zero =>
      intro p q e
      have initial := (W.seed _ _).mp e
      apply (W.seed _ _).mpr
      exact initial.elim (fun a=>.inl (fixed_direct_swap a)) (fun a=>.inr (fixed_direct_swap a))
    | succ n =>
      intro p q e
      have kt : n<2*h := by omega
      have one : SymAt C n := IH n (by omega) (by omega)
      have two : SymAt C (n-1) := IH (n-1) (by omega) (by omega)
      have noLoop := shape_no_loop W n (Nat.le_of_lt kt)
      have und := shape_undirected W n (Nat.le_of_lt kt)
      apply (W.step n kt _ _).mpr
      rcases (W.step n kt p q).mp e with old|(pq|qp)
      · exact .inl (one _ _ old)
      · exact .inr (.inl (swap_added one two noLoop und pq))
      · exact .inr (.inr (swap_added one two noLoop und qp))

theorem actual_nominal_last_five {h : Nat} {C : History} (W : Shape h C)
    (H : 3≤h)
    (cut : ∀ p u, freshHead everywhere C (2*h-5) p u →
      let b : Int := 2*h
      (p=(b-5,b-4) ∧ u=(b-6,b-3)) ∨ (p=(b-4,b-5) ∧ u=(b-3,b-6))) :
    empty C (2*h) :=
  nominal_last_five W H (shape_mirror W) cut

#print axioms Wider70QuietTail.shape_mirror
#print axioms Wider70QuietTail.actual_nominal_last_five

#print axioms Wider70QuietTail.no_fresh_of_raw_traps
#print axioms Wider70QuietTail.quiet_from_last_four
#print axioms Wider70QuietTail.nominal_last_five
end Wider70QuietTail

namespace Wider70MirrorBarrier
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail

def onAxis (p : P) : Prop := p.1=p.2

theorem axis_iff_swap (p : P) : onAxis p ↔ swap p=p := by
  constructor
  · intro h
    exact Prod.ext h.symm h
  · intro h
    exact (congrArg Prod.fst h).symm

theorem seed_no_axis_pair {h : Nat} {p q : P}
    (f : fixed h p q) (a : onAxis p) (b : onAxis q) : False := by
  have D {p q : P} (f : fixedDirect h p q) (a : onAxis p) (b : onAxis q) : False := by
    rcases f with ⟨i,hi,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩|⟨i,hi,rfl,rfl|rfl⟩
    all_goals
      simp only [onAxis,NarrowRoomWall.swap,roof,rear,rearRight,rearUp,Int.natCast_add,
        Int.natCast_one] at a b
      omega
  exact f.elim (fun d=>D d a b) (fun d=>D d b a)

theorem jet_no_axis_pair {h n : Nat} {p q : P}
    (f : jets h n p q) (a : onAxis p) (b : onAxis q) : False := by
  have D {p q : P} (f : leftJet h n p q) (a : onAxis p) (b : onAxis q) : False := by
    rcases f with ⟨m,_,_,_,rfl,rfl⟩
    simp only [onAxis] at a b
    omega
  exact f.elim (fun d=>D d a b) (fun d=>D d a.symm b.symm)

def axisFree (C : History) (n : Nat) : Prop :=
  ∀ p q : P, onAxis p → onAxis q → ¬C n p q

theorem no_axis_fresh_of_axisFree {C : History} {n : Nat} (B : axisFree C n)
    (S : SymAt C n) {p u : P} (A : onAxis p) :
    ¬freshHead everywhere C n p u := by
  intro f
  have e := (f.2.2.2 u).mpr rfl
  have mirror := S p u e
  rw [(axis_iff_swap p).mp A] at mirror
  have axisU := (axis_iff_swap u).mpr ((f.2.2.2 (swap u)).mp mirror)
  exact B p u A axisU e

theorem no_diagonal_line_growth {h n : Nat} {C : History} (W : Shape h C)
    (N : n≤2*h) : axisFree C n := by
  induction n with
  | zero =>
    intro p q a b e
    exact seed_no_axis_pair ((W.seed p q).mp e) a b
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
    rcases (W.step n t p q).mp e with o|(pq|qp)
    · exact old p q a b o
    · exact impossible a b pq.1.1
    · exact impossible b a qp.1.1

theorem no_diagonal_fresh_head {h n : Nat} {C : History} (W : Shape h C)
    (N : n≤2*h) {p u : P} (f : freshHead everywhere C n p u) :
    p.1≠p.2 :=
  fun a=> no_axis_fresh_of_axisFree (no_diagonal_line_growth W N) (shape_mirror W n N) a f

theorem fresh_has_distinct_mirror {h n : Nat} {C : History} (W : Shape h C)
    (N : n≤2*h) {p u : P} (f : freshHead everywhere C n p u) :
    swap p≠p ∧ freshHead everywhere C n (swap p) (swap u) := by
  refine ⟨fun eq=>no_diagonal_fresh_head W N f ((axis_iff_swap p).mpr eq),?_⟩
  exact swap_fresh (shape_mirror W n N) (shape_mirror W (n-1) (by omega)) f

#print axioms Wider70MirrorBarrier.no_diagonal_line_growth
#print axioms Wider70MirrorBarrier.no_diagonal_fresh_head
#print axioms Wider70MirrorBarrier.fresh_has_distinct_mirror
end Wider70MirrorBarrier

namespace Wider70EvenRosters
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier

theorem even_pair_listing {α : Type} [BEq α] [LawfulBEq α]
    (flip : α → α) (inv : ∀ x, flip (flip x)=x) (L : List α) (N : L.Nodup)
    (closed : ∀ x∈L, flip x∈L) (free : ∀ x∈L, flip x≠x) :
    ∃ k : Nat, L.length=2*k := by
  have general (n : Nat) : ∀ L : List α, L.length=n → L.Nodup →
      (∀ x∈L, flip x∈L) → (∀ x∈L, flip x≠x) → ∃ k:Nat,n=2*k := by
    induction n using Nat.strongRecOn with
    | ind n IH =>
      intro L size nd cl nf
      cases L with
      | nil => exact ⟨0,size.symm⟩
      | cons x L =>
        have xmem : x ∈ x::L := by simp
        have xp : flip x∈L := (List.mem_cons.mp (cl x xmem)).resolve_left (nf x xmem)
        obtain ⟨out,uniq⟩ := List.nodup_cons.mp nd
        let rest := L.erase (flip x)
        have rlen : rest.length=L.length-1 := List.length_erase_of_mem xp
        have short : rest.length<n := by simp only [List.length_cons] at size; omega
        have clrest (z : α) (m : z∈rest) : flip z∈rest := by
          have old := (List.Nodup.mem_erase_iff uniq).mp m
          have fz := cl z (List.mem_cons_of_mem _ old.2)
          have neq : flip z≠x := by
            intro e
            have r := congrArg flip e
            rw [inv] at r
            exact old.1 r
          have neq₂ : flip z≠flip x := by
            intro e
            have r := congrArg flip e
            rw [inv,inv] at r
            exact out (r ▸ old.2)
          exact (List.Nodup.mem_erase_iff uniq).mpr
            ⟨neq₂,(List.mem_cons.mp fz).resolve_left neq⟩
        obtain ⟨j,even⟩ := IH rest.length short rest rfl (List.Nodup.erase _ uniq)
          clrest (fun z m=>nf z (List.mem_cons_of_mem _ (List.mem_of_mem_erase m)))
        have pos := List.length_pos_of_mem xp
        exact ⟨j+1,by simp only [List.length_cons] at size; omega⟩
  exact general L.length L rfl N closed free

theorem all_width_fresh_rosters_have_even_cardinality {h n : Nat}
    {C : History} (W : Shape h C) (limit : n≤2*h)
    (L : List (P×P)) (N : L.Nodup)
    (exactRoster : ∀ z : P×P, z∈L ↔ freshHead everywhere C n z.1 z.2) :
    ∃ k : Nat, L.length=2*k := by
  apply even_pair_listing (fun z : P×P => (swap z.1,swap z.2)) (fun _=>rfl) L N
  · rintro ⟨p,u⟩ m
    exact (exactRoster _).mpr (fresh_has_distinct_mirror W limit ((exactRoster _).mp m)).2
  · rintro ⟨p,u⟩ m e
    exact (fresh_has_distinct_mirror W limit ((exactRoster _).mp m)).1 (congrArg Prod.fst e)

#print axioms Wider70EvenRosters.even_pair_listing
#print axioms Wider70EvenRosters.all_width_fresh_rosters_have_even_cardinality
end Wider70EvenRosters

namespace Wider70HalfRoom
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier

def UnitMove (p q : P) : Prop :=
  -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1 ∧ -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1

theorem unit_flip {p q : P} (u : UnitMove p q) : UnitMove q p := by
  unfold UnitMove at *
  omega

theorem fixed_unit {h : Nat} {p q : P} (f : fixed h p q) : UnitMove p q := by
  have D {p q : P} (e : fixedDirect h p q) : UnitMove p q := by
    rcases e with ⟨i,_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩|⟨i,_,rfl,(rfl|rfl)⟩
    all_goals
      simp only [UnitMove,NarrowRoomWall.swap,roof,rear,rearRight,rearUp,Int.natCast_add,Int.natCast_one]
      omega
  exact f.elim (fun e=>D e) (fun e=>unit_flip (D e))

theorem jets_unit {h n : Nat} {p q : P} (f : jets h n p q) : UnitMove p q := by
  have D {p q : P} (e : leftJet h n p q) : UnitMove p q := by
    rcases e with ⟨m,_,_,_,rfl,rfl⟩
    unfold UnitMove
    omega
  rcases f with L|R
  · exact D L
  · have m := D R
    simp only [UnitMove,NarrowRoomWall.swap] at m ⊢
    omega

theorem turn_unit {u p q : P} (U : UnitMove u p) (e : turn u p q) : UnitMove p q := by
  simp only [turn,dxdy] at e
  unfold UnitMove at *
  by_cases A : p.1-u.1=0 <;> by_cases B : p.2-u.2=0 <;> simp [A,B] at e <;> omega

theorem shape_unit {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h) :
    ∀ p q, C n p q → UnitMove p q := by
  induction n with
  | zero => exact fun p q e => fixed_unit ((W.seed p q).mp e)
  | succ n ih =>
    have lim : n<2*h := by omega
    have old := ih (Nat.le_of_lt lim)
    have rawUnit {p q : P} (move : raw everywhere C (jets h) n p q) : UnitMove p q := by
      rcases move with ⟨u,head,turn⟩|jet
      · exact turn_unit (unit_flip (old _ _ ((head.2.2.2 _).mpr rfl))) turn
      · exact jets_unit jet
    intro p q e
    rcases (W.step n lim p q).mp e with a|(a|a)
    · exact old _ _ a
    · exact rawUnit a.1.1
    · exact unit_flip (rawUnit a.1.1)

theorem crossing_neighbor_is_mirror {p q : P} (U : UnitMove p q)
    (a : p.1<p.2) (b : q.2<q.1) : p.2=p.1+1 ∧ q=swap p := by
  unfold UnitMove at U
  refine ⟨by omega,Prod.ext ?_ ?_⟩
  · change q.1=p.2; omega
  · change q.2=p.1; omega

theorem lower_neighbors_exact_domain {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) {p q : P} (E : C n p q) (a : p.1<p.2) :
    q.1≤q.2 ∨ (p.2=p.1+1 ∧ q=swap p) := by
  by_cases b : q.1≤q.2
  · exact .inl b
  · exact .inr (crossing_neighbor_is_mirror (shape_unit W N _ _ E) a (by omega))

theorem raw_no_axis_pair {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) {p q : P}
    (E : raw everywhere C (jets h) n p q) (a : onAxis p) (b : onAxis q) : False := by
  rcases E with ⟨u,head,_⟩|jet
  · exact no_diagonal_fresh_head W N head a
  · exact jet_no_axis_pair jet a b

theorem raw_mirror {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) {p q : P}
    (E : raw everywhere C (jets h) n p q) :
    raw everywhere C (jets h) n (swap p) (swap q) := by
  rcases E with ⟨u,head,turn⟩|jet
  · have D : u≠p := by
      rintro rfl
      exact shape_no_loop W n N _ ((head.2.2.2 _).mpr rfl)
    exact .inl ⟨swap u,swap_fresh (shape_mirror W n N)
      (shape_mirror W (n-1) (by omega)) head,turn_swap D turn⟩
  · exact .inr (jet_swap jet)

theorem mirrored_bridge_not_blocked {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p : P) :
    modelAdded everywhere C (jets h) n p (swap p) ↔
      raw everywhere C (jets h) n p (swap p) ∧ ¬C n p (swap p) := by
  have left : onAxis (crossA p (swap p)) := rfl
  have right : onAxis (crossB p (swap p)) := rfl
  refine ⟨fun o=>⟨o.1.1,o.1.2.1⟩,?_⟩
  rintro ⟨R,F⟩
  refine ⟨⟨R,F,fun e=>no_diagonal_line_growth W N _ _ left right e.2⟩,?_⟩
  rintro ⟨_,D|D⟩
  · exact raw_no_axis_pair W N D.1 left right
  · exact raw_no_axis_pair W N D.1 right left

theorem bridge_crossing_update {h n : Nat} {C : History}
    (W : Shape h C) (N : n<2*h) (p : P) :
    C (n+1) p (swap p) ↔ C n p (swap p) ∨ raw everywhere C (jets h) n p (swap p) := by
  have nvalid := Nat.le_of_lt N
  constructor
  · intro E
    rcases (W.step n N p (swap p)).mp E with old|(a|a)
    · exact .inl old
    · exact .inr ((mirrored_bridge_not_blocked W nvalid p).mp a).1
    · have A := raw_mirror W nvalid a.1.1
      exact .inr (by simpa only [swap_swap] using A)
  · rintro (old|R)
    · exact (W.step n N p (swap p)).mpr (.inl old)
    · by_cases old : C n p (swap p)
      · exact (W.step n N p (swap p)).mpr (.inl old)
      · exact (W.step n N p (swap p)).mpr
          (.inr (.inl ((mirrored_bridge_not_blocked W nvalid p).mpr ⟨R,old⟩)))

#print axioms Wider70HalfRoom.shape_unit
#print axioms Wider70HalfRoom.lower_neighbors_exact_domain
#print axioms Wider70HalfRoom.mirrored_bridge_not_blocked
#print axioms Wider70HalfRoom.bridge_crossing_update
end Wider70HalfRoom

namespace Wider70FoldedExact
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier Wider70HalfRoom

def lower (p : P) : Prop := p.1<p.2
def closedHalf (p : P) : Prop := p.1≤p.2

def projected (C : History) : History :=
  fun n p q=>C n p q ∧ closedHalf p ∧ closedHalf q

theorem lower_closed {p : P} (l : lower p) : closedHalf p :=
  Int.le_of_lt l

theorem old_projected_monotone {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p : P} (F : meets (projected C) n p) : meets (projected C) (n+1) p := by
  rcases F with ⟨q,e,l,r⟩
  exact ⟨q,(W.step n N p q).mpr (.inl e),l,r⟩

theorem lower_jet_source_touched {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p q : P} (P : lower p) (J : jets h n p q) : meets (projected C) n p := by
  rcases J with L|R
  · obtain ⟨m,_,mh,_,rfl,_⟩ := L
    have pEq : (2*(m:Int),(h:Int)+m) = roof h (2*m) := by
      simp only [roof,Int.natCast_mul,Prod.mk.injEq]
      omega
    refine ⟨roof h (2*m+1), keep_test_edge W (Nat.le_of_lt N)
      (.inl (.inl ⟨2*m,by omega,.inl ⟨pEq,rfl⟩⟩)),lower_closed P,?_⟩
    simp only [closedHalf,roof,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    omega
  · obtain ⟨m,_,mh,_,e,_⟩ := R
    obtain ⟨a,b⟩ := p
    simp only [NarrowRoomWall.swap,Prod.mk.injEq] at e
    unfold lower at P
    omega

theorem new_bridge_already_touched {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p : P} (P : lower p) (old : ¬C n p (swap p))
    (R : raw everywhere C (jets h) n p (swap p)) : meets (projected C) n p := by
  rcases R with ⟨u,f,_⟩|J
  · have e := (f.2.2.2 _).mpr rfl
    rcases lower_neighbors_exact_domain W (Nat.le_of_lt N) e P with c|⟨_,eq⟩
    · exact ⟨u,e,lower_closed P,c⟩
    · rw [eq] at e
      exact (old e).elim
  · exact lower_jet_source_touched W N P J

theorem lower_bridge_old {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p : P} (P : lower p) (E : C n p (swap p)) : meets (projected C) n p := by
  induction n with
  | zero =>
    have F := (W.seed _ _).mp E
    rcases F with D|D
    all_goals
      rcases D with ⟨i,hi,(⟨a,b⟩|⟨a,b⟩)⟩|⟨i,hi,a,b|b⟩
      all_goals
        rcases p with ⟨x,y⟩
        simp only [lower,NarrowRoomWall.swap,Prod.mk.injEq,roof,rear,rearRight,rearUp,
          Int.natCast_add,Int.natCast_one] at P a b
        omega
  | succ n ih =>
    have T : n<2*h := by omega
    have M : meets (projected C) n p := by
      by_cases b : C n p (swap p)
      · exact ih (Nat.le_of_lt T) b
      · rcases (bridge_crossing_update W T p).mp E with d|r
        · exact (b d).elim
        · exact new_bridge_already_touched W T P b r
    exact old_projected_monotone W T M

theorem lower_bridge_old_prev {h n : Nat} {C : History} (W : Shape h C) (N : n<2*h)
    {p : P} (P : lower p) (E : C (n+1) p (swap p)) : meets (projected C) n p := by
  by_cases b : C n p (swap p)
  · exact lower_bridge_old W (Nat.le_of_lt N) P b
  · rcases (bridge_crossing_update W N p).mp E with old|R
    · exact (b old).elim
    · exact new_bridge_already_touched W N P b R

theorem no_project_old_implies_no_old {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p : P} (P : lower p) (H : ¬meets (projected C) n p) : ¬meets C n p := by
  rintro ⟨q,E⟩
  rcases lower_neighbors_exact_domain W N E P with L|⟨_,rfl⟩
  · exact H ⟨q,E,lower_closed P,L⟩
  · exact H (lower_bridge_old W N P E)

theorem exact_fresh_projected {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p u : P) (Lp : lower p) :
    freshHead everywhere C n p u ↔ freshHead lower (projected C) n p u := by
  have complete (p : P) (P : lower p) (pos : 0<n)
      (H : ¬meets (projected C) (n-1) p) :
      ∀ q, C n p q → closedHalf q := by
    intro q E
    rcases lower_neighbors_exact_domain W N E P with L|⟨_,rfl⟩
    · exact L
    · have T : n-1<2*h := by omega
      have F : C ((n-1)+1) p (swap p) := by simpa only [show (n-1)+1=n by omega] using E
      exact (H (lower_bridge_old_prev W T P F)).elim
  constructor
  · intro E
    have noProject : ¬meets (projected C) (n-1) p := fun ⟨_,u,_,_⟩=>E.2.2.1 ⟨_,u⟩
    refine ⟨Lp,E.2.1,noProject,?_⟩
    intro q
    constructor
    · exact fun D=>(E.2.2.2 q).mp D.1
    · intro eq
      subst q
      have D := (E.2.2.2 u).mpr rfl
      exact ⟨D,lower_closed Lp,complete p Lp E.2.1 noProject u D⟩
  · intro E
    have N0 : n-1≤2*h := by omega
    refine ⟨True.intro,E.2.1,no_project_old_implies_no_old W N0 Lp E.2.2.1,?_⟩
    intro q
    constructor
    · intro D
      exact (E.2.2.2 q).mp ⟨D,lower_closed Lp,complete p Lp E.2.1 E.2.2.1 q D⟩
    · intro eq
      subst q
      exact ((E.2.2.2 u).mpr rfl).1

end Wider70FoldedExact

#print axioms Wider70FoldedExact.lower_bridge_old_prev
#print axioms Wider70FoldedExact.exact_fresh_projected

namespace Wider70FoldedExact
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70MirrorBarrier Wider70HalfRoom

theorem raw_projected_exact {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p q : P) (c : closedHalf p) :
    raw everywhere C (jets h) n p q ↔ raw lower (projected C) (jets h) n p q := by
  constructor
  · rintro (⟨u,f,T⟩|J)
    · have l : lower p := by
        have diff := no_diagonal_fresh_head W N f
        unfold closedHalf at c
        unfold lower
        omega
      exact .inl ⟨u,(exact_fresh_projected W N p u l).mp f,T⟩
    · exact .inr J
  · rintro (⟨u,f,T⟩|J)
    · exact .inl ⟨u,(exact_fresh_projected W N p u f.1).mpr f,T⟩
    · exact .inr J

theorem raw_unit {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (R : raw everywhere C (jets h) n p q) : UnitMove p q := by
  rcases R with ⟨u,f,t⟩|J
  · exact turn_unit (unit_flip (shape_unit W N p u ((f.2.2.2 _).mpr rfl))) t
  · exact jets_unit J

theorem raw_opposite_remains_closed {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) {p q : P}
    (a : closedHalf p) (b : closedHalf q) (R : raw everywhere C (jets h) n p q) :
    closedHalf (crossA p q) ∧ closedHalf (crossB p q) := by
  have unit := raw_unit W N R
  have noAxis : ¬(onAxis p ∧ onAxis q) := fun e=>raw_no_axis_pair W N R e.1 e.2
  simp only [closedHalf,crossA,crossB] at a b ⊢
  unfold UnitMove at unit
  unfold onAxis at noAxis
  omega

theorem candidate_projected_exact {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p q : P)
    (a : closedHalf p) (b : closedHalf q) :
    candidate everywhere C (jets h) n p q ↔ candidate lower (projected C) (jets h) n p q := by
  constructor
  · rintro ⟨offer,old,cross⟩
    exact ⟨(raw_projected_exact W N p q a).mp offer,fun e=>old e.1,fun ⟨d,e⟩=>cross ⟨d,e.1⟩⟩
  · rintro ⟨fo,old,cross⟩
    have Ro := (raw_projected_exact W N p q a).mpr fo
    obtain ⟨f,g⟩ := raw_opposite_remains_closed W N a b Ro
    exact ⟨Ro,fun e=>old ⟨e,a,b⟩,fun ⟨d,e⟩=>cross ⟨d,e,f,g⟩⟩

theorem added_projected_exact {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) (p q : P)
    (a : closedHalf p) (b : closedHalf q) :
    modelAdded everywhere C (jets h) n p q ↔ modelAdded lower (projected C) (jets h) n p q := by
  have clash (R : raw everywhere C (jets h) n p q) :
      meetsCross everywhere C (jets h) n p q ↔ meetsCross lower (projected C) (jets h) n p q := by
    obtain ⟨f,g⟩ := raw_opposite_remains_closed W N a b R
    simp only [meetsCross,candidate_projected_exact W N _ _ f g,
      candidate_projected_exact W N _ _ g f]
  constructor
  · rintro ⟨o,no⟩
    exact ⟨(candidate_projected_exact W N p q a b).mp o,fun c=>no ((clash o.1).mpr c)⟩
  · rintro ⟨o,no⟩
    have M := (candidate_projected_exact W N p q a b).mpr o
    exact ⟨M,fun c=>no ((clash M.1).mp c)⟩

structure FoldedShape (h : Nat) (F : History) : Prop where
  seed : ∀ p q, F 0 p q ↔ fixed h p q ∧ closedHalf p ∧ closedHalf q
  step : ∀ n, n<2*h → ∀ p q, F (n+1) p q ↔
    closedHalf p ∧ closedHalf q ∧ (F n p q ∨
      modelAdded lower F (jets h) n p q ∨ modelAdded lower F (jets h) n q p)

theorem exact_half_room_recurrence {h : Nat} {C : History} (W : Shape h C) :
    FoldedShape h (projected C) := by
  constructor
  · intro p q
    simp only [projected,W.seed]
  · intro n N p q
    constructor
    · rintro ⟨E,a,b⟩
      refine ⟨a,b,?_⟩
      rcases (W.step n N p q).mp E with old|(pq|qp)
      · exact .inl ⟨old,a,b⟩
      · exact .inr (.inl ((added_projected_exact W (Nat.le_of_lt N) p q a b).mp pq))
      · exact .inr (.inr ((added_projected_exact W (Nat.le_of_lt N) q p b a).mp qp))
    · rintro ⟨a,b,(old|pq|qp)⟩
      all_goals refine ⟨(W.step n N p q).mpr ?_,a,b⟩
      · exact .inl old.1
      · exact .inr (.inl ((added_projected_exact W (Nat.le_of_lt N) p q a b).mpr pq))
      · exact .inr (.inr ((added_projected_exact W (Nat.le_of_lt N) q p b a).mpr qp))

theorem exact_half_exhaustion_iff {h n : Nat} {C : History}
    (W : Shape h C) (N : n≤2*h) :
    (∀ p u, ¬freshHead lower (projected C) n p u) ↔ empty C n := by
  constructor
  · intro half p u f
    by_cases l : lower p
    · exact half p u ((exact_fresh_projected W N p u l).mp f)
    · have neq := no_diagonal_fresh_head W N f
      have mirror := (fresh_has_distinct_mirror W N f).2
      have fromLeft : lower (swap p) := by
        unfold lower at l
        simp only [lower,NarrowRoomWall.swap]
        omega
      exact half _ _ ((exact_fresh_projected W N _ _ fromLeft).mp mirror)
  · intro full p u f
    exact full p u ((exact_fresh_projected W N p u f.1).mpr f)

#print axioms Wider70FoldedExact.raw_opposite_remains_closed
#print axioms Wider70FoldedExact.candidate_projected_exact
#print axioms Wider70FoldedExact.exact_half_room_recurrence
#print axioms Wider70FoldedExact.exact_half_exhaustion_iff
end Wider70FoldedExact

namespace Wider70FoldedExact
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail

def SameAt (A B : History) (n : Nat) : Prop := ∀ p q, A n p q ↔ B n p q

theorem half_added_congr {A B : History} {J : Jets} {n : Nat}
    (now : SameAt A B n) (prev : SameAt A B (n-1)) (p q : P) :
    modelAdded lower A J n p q ↔ modelAdded lower B J n p q := by
  have head (p u : P) : freshHead lower A n p u ↔ freshHead lower B n p u :=
    heads_match_at (I:=lower) (fun p q _=>now p q) (fun _ p q _=>prev p q) p u
  have rawEq (p q : P) : raw lower A J n p q ↔ raw lower B J n p q := by
    simp only [raw,head]
  have cand (p q : P) : candidate lower A J n p q ↔ candidate lower B J n p q := by
    simp only [candidate,rawEq,now p q,now (crossA p q) (crossB p q)]
  simp only [modelAdded,meetsCross,cand]

theorem exact_folded_uniqueness {h : Nat} {A B : History}
    (X : FoldedShape h A) (Y : FoldedShape h B) (n : Nat)
    (N : n≤2*h) : SameAt A B n := by
  induction n using Nat.strongRecOn with
  | ind n IH =>
    cases n with
    | zero => intro p q; exact (X.seed p q).trans (Y.seed p q).symm
    | succ n =>
      have lim : n<2*h := by omega
      have curr := IH n (by omega) (by omega)
      have prev := IH (n-1) (by omega) (by omega)
      intro p q
      rw [X.step n lim p q,Y.step n lim p q,curr p q,
        half_added_congr curr prev p q,half_added_congr curr prev q p]

theorem autonomous_half_quiet_iff_actual {h n : Nat} {C F : History}
    (W : Shape h C) (V : FoldedShape h F) (N : n≤2*h) :
    (∀ p u, ¬freshHead lower F n p u) ↔ empty C n := by
  have eqNow := exact_folded_uniqueness V (exact_half_room_recurrence W) n N
  have eqPrev := exact_folded_uniqueness V (exact_half_room_recurrence W) (n-1) (by omega)
  have head (p u : P) : freshHead lower F n p u ↔ freshHead lower (projected C) n p u :=
    heads_match_at (I:=lower) (fun p q _=>eqNow p q) (fun _ p q _=>eqPrev p q) p u
  simpa only [←head] using exact_half_exhaustion_iff W N

#print axioms Wider70FoldedExact.half_added_congr
#print axioms Wider70FoldedExact.exact_folded_uniqueness
#print axioms Wider70FoldedExact.autonomous_half_quiet_iff_actual
end Wider70FoldedExact
