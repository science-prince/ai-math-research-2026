        (.inr (.inl ⟨i-1,by omega,.inl ⟨rfl,pEq.trans (congrArg (roof h) z.symm)⟩⟩))⟩
  · let i := p.2.toNat
    have eq : (i:Int)=p.2 := Int.toNat_of_nonneg a
    have pEq : p=swap (roof h i) := by
      apply Prod.ext
      · simpa only [swap,roof,eq,NarrowObliqueGuard.right] using r
      · exact eq.symm
    by_cases E : i<2*h
    · exact ⟨swap (roof h (i+1)),keep_test_edge W T (.inl (.inl ⟨i,E,.inr ⟨pEq,rfl⟩⟩))⟩
    · have z : i-1+1=i := by omega
      exact ⟨swap (roof h (i-1)),keep_test_edge W T
        (.inr (.inl ⟨i-1,by omega,.inr ⟨rfl,pEq.trans (congrArg (fun u=>swap (roof h u)) z.symm)⟩⟩))⟩

theorem room_left_roof_edges {h n : Nat} {C : History} (W : Shape h C) (T : n≤2*h)
    {p q : P} (P : NarrowObliqueGuard.left h p) (Q : NarrowObliqueGuard.left h q)
    (step : p.1=q.1+1 ∨ p.1=q.1-1) (x : 0≤p.1) (u : 0≤q.1)
    (boundsP : p.1≤2*(h:Int)) (boundsQ : q.1≤2*(h:Int)) : C n p q := by
  let i := p.1.toNat
  let j := q.1.toNat
  have pi : (i:Int)=p.1 := Int.toNat_of_nonneg x
  have qj : (j:Int)=q.1 := Int.toNat_of_nonneg u
  have pp : p=roof h i := Prod.ext pi.symm (by simpa only [roof,pi,NarrowObliqueGuard.left] using P)
  have qq : q=roof h j := Prod.ext qj.symm (by simpa only [roof,qj,NarrowObliqueGuard.left] using Q)
  rcases show i=j+1 ∨ j=i+1 by omega with e|e
  · exact keep_test_edge W T (.inr (.inl ⟨j,by omega,.inl ⟨qq,pp.trans (congrArg (roof h) e)⟩⟩))
  · exact keep_test_edge W T (.inl (.inl ⟨i,by omega,.inl ⟨pp,qq.trans (congrArg (roof h) e)⟩⟩))

theorem room_right_roof_edges {h n : Nat} {C : History} (W : Shape h C) (T : n≤2*h)
    {p q : P} (P : NarrowObliqueGuard.right h p) (Q : NarrowObliqueGuard.right h q)
    (step : p.2=q.2+1 ∨ p.2=q.2-1) (x : 0≤p.2) (u : 0≤q.2)
    (boundsP : p.2≤2*(h:Int)) (boundsQ : q.2≤2*(h:Int)) : C n p q := by
  let i := p.2.toNat
  let j := q.2.toNat
  have pi : (i:Int)=p.2 := Int.toNat_of_nonneg x
  have qj : (j:Int)=q.2 := Int.toNat_of_nonneg u
  have pp : p=swap (roof h i) := Prod.ext (by simpa only [swap,roof,pi,NarrowObliqueGuard.right] using P) pi.symm
  have qq : q=swap (roof h j) := Prod.ext (by simpa only [swap,roof,qj,NarrowObliqueGuard.right] using Q) qj.symm
  rcases show i=j+1 ∨ j=i+1 by omega with e|e
  · exact keep_test_edge W T (.inr (.inl ⟨j,by omega,.inr
      ⟨qq,pp.trans (congrArg (fun u=>swap (roof h u)) e)⟩⟩))
  · exact keep_test_edge W T (.inl (.inl ⟨i,by omega,.inr
      ⟨pp,qq.trans (congrArg (fun u=>swap (roof h u)) e)⟩⟩))

theorem jet_height_pair {h n : Nat} {p q : P} (J : jets h n p q) :
    ∃ m : Nat, 1≤m ∧ n=2*m ∧ NarrowObliqueGuard.ht p=(h:Int)+3*(m:Int) ∧
      NarrowObliqueGuard.ht q=(h:Int)+3*(m:Int) := by
  unfold jets leftJet at J
  rcases J with ⟨m,x,_,rfl,rfl,rfl⟩|⟨m,x,_,rfl,a,b⟩
  · exact ⟨m,x,rfl,by unfold NarrowObliqueGuard.ht; omega,by unfold NarrowObliqueGuard.ht; omega⟩
  · have m1 := congrArg Prod.fst a
    have m2 := congrArg Prod.snd a
    have m3 := congrArg Prod.fst b
    have m4 := congrArg Prod.snd b
    simp only [swap] at m1 m2 m3 m4
    exact ⟨m,x,rfl,by unfold NarrowObliqueGuard.ht; omega,by unfold NarrowObliqueGuard.ht; omega⟩

theorem jets_have_inside_cross_corners {h n : Nat} {p q : P} (J : jets h n p q) :
    NarrowRoomLocal.I h (crossA p q) ∧ NarrowRoomLocal.I h (crossB p q) := by
  rcases J with ⟨m,x,y,_,rfl,rfl⟩|⟨m,x,y,_,a,b⟩
  · have g := NarrowObliqueGuard.jet_guard (by omega : 1≤(m:Int)) (by omega : (m:Int)<h)
    exact ⟨g.1,g.2.1⟩
  · have u : p=((h:Int)+m,2*(m:Int)) := by
      exact Prod.ext (congrArg Prod.snd a) (congrArg Prod.fst a)
    have v : q=((h:Int)+m-1,2*(m:Int)+1) := by
      exact Prod.ext (congrArg Prod.snd b) (congrArg Prod.fst b)
    subst p q
    have g := NarrowObliqueGuard.jet_guard_swap (by omega : 1≤(m:Int)) (by omega : (m:Int)<h)
    exact ⟨g.1,g.2.1⟩

theorem outside_jets_land_on_roof {h n : Nat} {p q : P} (J : jets h n p q) :
    NarrowRoomLocal.onRoof h (2*h) p ∧
      (NarrowRoomLocal.I h q ∨ NarrowRoomLocal.onRoof h (2*h) q) := by
  rcases J with ⟨m,x,y,_,rfl,rfl⟩|⟨m,x,y,_,a,b⟩
  · constructor
    · left
      simp only [NarrowObliqueGuard.left,Int.natCast_mul]
      omega
    · have B := (NarrowObliqueGuard.jet_guard (by omega : 1≤(m:Int)) (by omega : (m:Int)<h)).2.2
      rcases B with b|b
      · exact .inl b
      · refine .inr (.inr ⟨b,?_,?_⟩) <;> omega
  · have u : p=((h:Int)+m,2*(m:Int)) :=
      Prod.ext (congrArg Prod.snd a) (congrArg Prod.fst a)
    have v : q=((h:Int)+m-1,2*(m:Int)+1) :=
      Prod.ext (congrArg Prod.snd b) (congrArg Prod.fst b)
    subst p q
    constructor
    · right
      simp only [NarrowObliqueGuard.right,Int.natCast_mul]
      omega
    · have B := (NarrowObliqueGuard.jet_guard_swap (by omega : 1≤(m:Int)) (by omega : (m:Int)<h)).2.2
      rcases B with b|b
      · exact .inl b
      · refine .inr (.inl ⟨b,?_,?_⟩) <;> omega

theorem already_live_no_second_jet {h n m : Nat} {p q : P}
    (N : n<m) (J : jets h m p q) : ¬(jets h n p q ∨ jets h n q p) := by
  obtain ⟨x,_,a,b,c⟩ := jet_height_pair J
  intro j
  rcases j with j|j
  · obtain ⟨y,_,d,e,_⟩ := jet_height_pair j
    omega
  · obtain ⟨y,_,d,_,e⟩ := jet_height_pair j
    omega

theorem no_old_exterior_jet {h m : Nat} {p q : P} {C : History}
    (W : Shape h C) (H : 1≤h) (T : m<2*h) (J : jets h m p q)
    (notQ : ¬NarrowRoomLocal.I h q) : ¬C m p q := by
  have roofs := outside_jets_land_on_roof J
  have rq := roofs.2.resolve_left notQ
  have U : ∀ n, n≤m → ¬C n p q := by
    intro n
    induction n with
    | zero =>
      intro _ e
      obtain ⟨_,_,_,a,b⟩ := jet_height_pair J
      exact fixed_height_change ((W.seed _ _).mp e) (a.trans b.symm)
    | succ n ih =>
      intro L e
      have F (a b : P) (roof : NarrowRoomLocal.onRoof h (2*h) a)
          (r : raw everywhere C (jets h) n a b) : jets h n a b := by
        rcases r with ⟨_,hd,_⟩|j
        · exact False.elim (hd.2.2.1 (all_roof_touched W H (by omega) roof))
        · exact j
      rcases (W.step n (by omega) _ _).mp e with old|a|a
      · exact ih (by omega) old
      · exact already_live_no_second_jet (by omega) J (.inl (F _ _ roofs.1 a.1.1))
      · exact already_live_no_second_jet (by omega) J (.inr (F _ _ rq a.1.1))
  exact U m (by omega)

#print axioms model_without_cap_init
#print axioms room_except_walls
#print axioms keep_test_edge
#print axioms all_rear_touched
#print axioms all_roof_touched
#print axioms room_left_roof_edges
#print axioms room_right_roof_edges
#print axioms jet_height_pair
#print axioms jets_have_inside_cross_corners
#print axioms outside_jets_land_on_roof
#print axioms no_old_exterior_jet

end NarrowRoomWall


namespace NarrowRoomConcrete

open NarrowRoomSimulation
open NarrowLastSeven hiding P single turn
abbrev K (h : Nat) := NarrowRoomLocal.I h
abbrev A (N : G) (h : Nat) : History := shiftHistory N h
abbrev J (h : Nat) := NarrowRoomWall.jets h

def drop (h : Nat) (p : P) : P := (p.1-h,p.2-h)

theorem shift_drop (h : Nat) (p : P) : shiftPoint h (drop h p)=p := by
  rcases p with ⟨x,y⟩
  simp only [shiftPoint,drop,Prod.mk.injEq]
  omega

theorem drop_shift (h : Nat) (p : P) : drop h (shiftPoint h p)=p := by
  rcases p with ⟨x,y⟩
  simp only [shiftPoint,drop,Prod.mk.injEq]
  omega

theorem shift_eq (h : Nat) {p q : P} : shiftPoint h p=shiftPoint h q ↔ p=q :=
  ⟨fun e=>by simpa only [drop_shift] using congrArg (drop h) e,congrArg _⟩

theorem shifted_single {N : G} {h n : Nat} {p u : P} :
    NarrowRoomSimulation.single (A N h) n p u ↔
      NarrowLastSeven.single N (2*h+n) (shiftPoint h p) (shiftPoint h u) := by
  constructor
  · intro e v
    have S := e (drop h v)
    change N (2*h+n) (shiftPoint h p) (shiftPoint h (drop h v)) ↔ drop h v=u at S
    rw [shift_drop] at S
    refine S.trans ⟨fun k=>?_,fun k=>?_⟩
    · exact (shift_drop h v).symm.trans (congrArg (shiftPoint h) k)
    · exact (shift_eq h).mp ((shift_drop h v).trans k)
  · intro e v
    exact (e (shiftPoint h v)).trans (shift_eq h)

theorem shifted_touched {N : G} {h n : Nat} {p : P} :
    meets (A N h) n p ↔ touched N (2*h+n) (shiftPoint h p) := by
  constructor
  · rintro ⟨u,e⟩
    exact ⟨shiftPoint h u,e⟩
  · rintro ⟨u,e⟩
    exact ⟨drop h u,by simpa only [A,shiftHistory,shift_drop] using e⟩

theorem shifted_turn (h : Nat) {p q u : P} :
    NarrowRoomSimulation.turn u p q ↔
      NarrowLastSeven.turn (shiftPoint h u) (shiftPoint h p) (shiftPoint h q) := by
  simp only [NarrowRoomSimulation.turn,dxdy,NarrowLastSeven.turn,shiftPoint,
    Int.add_sub_add_right]
  rfl

theorem rooms_agree (h : Nat) (p : P) : K h p ↔ insideRoom h p := Iff.rfl

theorem relative_active {h : Nat} {p : P} (P : K h p) : active (shiftPoint h p) := by
  have x : relativeRoom h (shiftPoint h p) := by
    have r := (rooms_agree h p).mp P
    simp only [relativeRoom,insideRoom,height,shiftPoint] at r ⊢
    omega
  exact relativeRoom_active x

theorem shifted_allowed {N : G} (F : Flow N) {h n : Nat} {p q : P} :
    (¬A N h n p q ∧ ¬(diag p q ∧ A N h n (crossA p q) (crossB p q))) ↔
      allowed N (2*h+n) (shiftPoint h p) (shiftPoint h q) := by
  have e : A N h n (crossA p q) (crossB p q) ↔ A N h n (crossB p q) (crossA p q) :=
    ⟨fun b=>F.edgeSym _ _ _ b,fun b=>F.edgeSym _ _ _ b⟩
  rw [e]
  have ex : p.1≠q.1 ↔ (shiftPoint h p).1≠(shiftPoint h q).1 := by unfold shiftPoint; omega
  have ey : p.2≠q.2 ↔ (shiftPoint h p).2≠(shiftPoint h q).2 := by unfold shiftPoint; omega
  exact and_congr Iff.rfl (not_congr
    (show (diag p q ∧ A N h n (crossB p q) (crossA p q)) ↔ _ from
     ⟨fun ⟨d,b⟩ => ⟨ex.mp d.1,ey.mp d.2,b⟩,fun ⟨x,y,b⟩=>⟨⟨ex.mpr x,ey.mpr y⟩,b⟩⟩))

def realOffer (N : G) (h n : Nat) (p q : P) : Prop :=
  ∃ u, free N (2*h+n) u (shiftPoint h p) (shiftPoint h q)

theorem candidate_real_offer {N : G} (F : Flow N) (S : reflectInvariant N)
    (k n : Nat) {p q : P} (c : candidate (K (2^k)) (A N (2^k)) (J (2^k)) n p q) :
    realOffer N (2^k) n p q := by
  rcases c.1 with ⟨u,hd,T⟩|jet
  · exact ⟨shiftPoint (2^k) u,relative_active hd.1,(shifted_single.mp hd.2.2.2),
      (shifted_turn _).mp T,(shifted_allowed F).mp c.2⟩
  · exact jet_has_actual_free F S k n jet

theorem scope_opened_fresh {N : G} (F : Flow N) (h n : Nat) (H : 1≤h) {p q u : P}
    (P : K h p) (f : free N (2*h+n) u (shiftPoint h p) (shiftPoint h q)) :
    freshHead (K h) (A N h) n p (drop h u) := by
  have np : 0<n := by
    by_cases A : n=0
    · subst n
      have r := (rooms_agree h p).mp P
      have X : relativeRoom h (shiftPoint h p) := by
        simp only [relativeRoom,insideRoom,height,shiftPoint] at r ⊢
        omega
      exact False.elim (relativeRoom_empty_base F X ⟨u,touches f⟩)
    · omega
  have f' : free N (2*h+(n-1)+1) u (shiftPoint h p) (shiftPoint h q) := by
    rwa [show 2*h+(n-1)+1=2*h+n by omega]
  refine ⟨P,np,fun e=>F.newborn _ _ _ _ (by omega) f' (shifted_touched.mp e),?_⟩
  apply shifted_single.mpr
  rw [shift_drop]
  exact f.2.1

theorem real_offer_to_candidate {N : G} (F : PhaseRows N) (S : reflectInvariant N)
    (k n : Nat) (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k))
    (T : n<2*2^k) {p q : P} (P : incidentTo (K (2^k)) p q)
    (O : realOffer N (2^k) n p q) : candidate (K (2^k)) (A N (2^k)) (J (2^k)) n p q := by
  obtain ⟨u,f⟩ := O
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  refine ⟨?_,(shifted_allowed F.flow).mpr f.2.2.2⟩
  by_cases inside : K (2^k) p
  · have hd := scope_opened_fresh F.flow (2^k) n (by omega) inside f
    left
    refine ⟨drop (2^k) u,hd,(shifted_turn (2^k)).mpr ?_⟩
    rw [shift_drop]
    exact f.2.2.1
  · right
    exact outside_offer_is_jet F S k n B R T
      (fun a=>inside ((rooms_agree _ _).mpr a))
      ((rooms_agree _ _).mp (P.resolve_left inside)) f

theorem actual_local_step {N : G} (F : PhaseRows N) (S : reflectInvariant N)
    (k n : Nat) (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k))
    (T : n<2*2^k) {p q : P} (P : incidentTo (K (2^k)) p q) :
    A N (2^k) (n+1) p q ↔ A N (2^k) n p q ∨ (candidate (K (2^k)) (A N (2^k)) (J (2^k)) n p q ∨
      candidate (K (2^k)) (A N (2^k)) (J (2^k)) n q p) := by
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have w := F.flow.nextNear (2*2^k+n) (shiftPoint (2^k) p) (shiftPoint (2^k) q) (by omega)
  exact w.trans (or_congr Iff.rfl (or_congr
    ⟨real_offer_to_candidate F S k n B R T P,candidate_real_offer F.flow S k n⟩
    ⟨real_offer_to_candidate F S k n B R T (P.elim .inr .inl),candidate_real_offer F.flow S k n⟩))

theorem actual_local_no_cross {N : G} (F : PhaseRows N) (S : reflectInvariant N)
    (k n : Nat) {p q : P} (c : candidate (K (2^k)) (A N (2^k)) (J (2^k)) n p q) :
    ¬meetsCross (K (2^k)) (A N (2^k)) (J (2^k)) n p q := by
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  rintro ⟨D,cross⟩
  obtain ⟨u,f⟩ := candidate_real_offer F.flow S k n c
  have neq : (shiftPoint (2^k) p).1≠(shiftPoint (2^k) q).1 ∧
    (shiftPoint (2^k) p).2≠(shiftPoint (2^k) q).2 := by
    unfold diag at D
    unfold shiftPoint
    omega
  rcases cross with left|right
  · obtain ⟨v,g⟩ := candidate_real_offer F.flow S k n left
    exact candidates_never_cross F (u:=u) (v:=v) (by omega) f neq (.inr g)
  · obtain ⟨v,g⟩ := candidate_real_offer F.flow S k n right
    exact candidates_never_cross F (u:=u) (v:=v) (by omega) f neq (.inl g)

theorem actual_head_guards {N : G} (F : PhaseRows N) (S : reflectInvariant N)
    (k n : Nat) (B : onlyExtreme N (2^k)) {p q u : P}
    (hd : freshHead (K (2^k)) (A N (2^k)) n p u) (T : NarrowRoomSimulation.turn u p q) :
    (NarrowObliqueGuard.diagMove p q ∨ NarrowObliqueGuard.axisMove p q) ∧
      (p.1≤(n:Int) ∨ p.2≤(n:Int)) ∧ (diag p q → p.1≠p.2) := by
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have nS : n-1+1=n := by have t := hd.2.1; omega
  have sn := shifted_single.mp hd.2.2.2
  rw [←nS] at sn
  have check := fresh_head_offer_guards F (by omega : 1≤(2:Nat)^k)
    (extremal_base_of_only B) S sn
    (fun b=>hd.2.2.1 (shifted_touched.mpr b)) ((shifted_turn (2^k)).mp T)
  rcases check with ⟨reach,M,off⟩
  have dd : p.1 ≤ (n:Int) ∨ p.2 ≤ (n:Int) := by simp only [shiftPoint] at reach; omega
  have moves : NarrowObliqueGuard.diagMove p q ∨ NarrowObliqueGuard.axisMove p q := by
    unfold NarrowLastSeven.axisMove NarrowLastSeven.diagMove shiftPoint at M
    unfold NarrowObliqueGuard.diagMove NarrowObliqueGuard.axisMove
    omega
  have ax : diag p q → p.1≠p.2 := by
    intro D eq
    have di : NarrowLastSeven.diagMove (shiftPoint (2^k) p) (shiftPoint (2^k) q) := by
      rcases moves with M0|M0
      · unfold NarrowObliqueGuard.diagMove at M0
        unfold NarrowLastSeven.diagMove shiftPoint
        omega
      · unfold NarrowObliqueGuard.axisMove at M0
        unfold diag at D
        omega
    exact (off di) (by unfold shiftPoint; omega)
  exact ⟨moves,dd,ax⟩

#print axioms shift_drop
#print axioms shifted_single
#print axioms shifted_touched
#print axioms shifted_turn
#print axioms relative_active
#print axioms shifted_allowed
#print axioms candidate_real_offer
#print axioms scope_opened_fresh
#print axioms real_offer_to_candidate
#print axioms actual_local_step
#print axioms actual_local_no_cross
#print axioms actual_head_guards
end NarrowRoomConcrete


namespace NarrowRoomConcrete
open NarrowRoomSimulation
open NarrowLastSeven hiding P single turn

theorem left_cross_old {N : G} {C : History} (F : Flow N)
    (k n : Nat) (W : NarrowRoomWall.Shape (2^k) C) (T : n<2*2^k)
    {p q : P} (P : K (2^k) p) (D : NarrowObliqueGuard.diagMove p q)
    (reach : p.1≤(n:Int) ∨ p.2≤(n:Int))
    (a : NarrowObliqueGuard.left (↑((2:Nat)^k):Int) (crossA p q))
    (b : NarrowObliqueGuard.left (↑((2:Nat)^k):Int) (crossB p q)) :
    A N (2^k) n (crossA p q) (crossB p q) ∧ C n (crossA p q) (crossB p q) := by
  have t : (n:Int)<2*(↑((2:Nat)^k):Int) := by omega
  obtain ⟨x0,x1,y0,y1⟩ := NarrowObliqueGuard.old_left_cross_age P D t reach a b
  have adj : (crossA p q).1=(crossB p q).1+1 ∨ (crossA p q).1=(crossB p q).1-1 := D.1
  exact ⟨actual_left_roof_edges F k n a b adj x0 y0 x1 y1 (Nat.le_of_lt T),
    NarrowRoomWall.room_left_roof_edges W (Nat.le_of_lt T) a b adj x0 y0
      (Int.le_trans x1 (Int.le_of_lt t)) (Int.le_trans y1 (Int.le_of_lt t))⟩

theorem right_cross_old {N : G} {C : History} (F : Flow N) (S : reflectInvariant N)
    (k n : Nat) (W : NarrowRoomWall.Shape (2^k) C) (T : n<2*2^k)
    {p q : P} (P : K (2^k) p) (D : NarrowObliqueGuard.diagMove p q)
    (reach : p.1≤(n:Int) ∨ p.2≤(n:Int))
    (a : NarrowObliqueGuard.right (↑((2:Nat)^k):Int) (crossA p q))
    (b : NarrowObliqueGuard.right (↑((2:Nat)^k):Int) (crossB p q)) :
    A N (2^k) n (crossA p q) (crossB p q) ∧ C n (crossA p q) (crossB p q) := by
  have t : (n:Int)<2*(↑((2:Nat)^k):Int) := by omega
  obtain ⟨x0,x1,y0,y1⟩ := NarrowObliqueGuard.old_right_cross_age P D t reach a b
  have adj : (crossA p q).2=(crossB p q).2+1 ∨ (crossA p q).2=(crossB p q).2-1 := by
    have d := D.2
    simp only [crossA,crossB]
    omega
  exact ⟨actual_right_roof_edges F S k n a b adj x0 y0 x1 y1 (Nat.le_of_lt T),
    NarrowRoomWall.room_right_roof_edges W (Nat.le_of_lt T) a b adj x0 y0
      (Int.le_trans x1 (Int.le_of_lt t)) (Int.le_trans y1 (Int.le_of_lt t))⟩

theorem actual_room_cross_agreement {N : G} {C : History} (F : PhaseRows N)
    (S : reflectInvariant N) (k n : Nat) (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k))
    (E : emptyCapEdges N (2^k)) (W : NarrowRoomWall.Shape (2^k) C) (T : n<2*2^k)
    (Q : noCapEdges (↑((2:Nat)^k):Int) C n) {p q : P} (D : diag p q)
    (O : ¬incidentTo (K (2^k)) (crossA p q) (crossB p q))
    (H : ∃ u, freshHead (K (2^k)) (A N (2^k)) n p u ∧ NarrowRoomSimulation.turn u p q) :
    A N (2^k) n (crossA p q) (crossB p q) ↔ C n (crossA p q) (crossB p q) := by
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  obtain ⟨u,head,tr⟩ := H
  obtain ⟨motion,reach,ax⟩ := actual_head_guards F S k n B head tr
  have d : NarrowObliqueGuard.diagMove p q := by
    rcases motion with M|M
    · exact M
    · unfold NarrowObliqueGuard.axisMove at M
      unfold diag at D
      omega
  have a : ¬NarrowObliqueGuard.room (↑((2:Nat)^k):Int)
      (NarrowObliqueGuard.crossA p q) := fun x=>O (.inl x)
  have b : ¬NarrowObliqueGuard.room (↑((2:Nat)^k):Int)
      (NarrowObliqueGuard.crossB p q) := fun x=>O (.inr x)
  rcases NarrowObliqueGuard.crossed_outside (↑((2:Nat)^k):Int) head.1 d a b (ax D)
    with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · have pos := NarrowObliqueGuard.room_pos _ head.1
    have qpos : 0≤q.1 ∧ 0≤q.2 := by unfold NarrowObliqueGuard.diagMove at d; omega
    have A0 : ¬A N (2^k) n (crossA p q) (crossB p q) :=
      actual_shifted_no_capped_edge F _ _ (by omega) B R E x y qpos.1
        (Int.le_of_lt pos.2) (Int.le_of_lt pos.1) qpos.2
    exact ⟨fun e=>False.elim (A0 e),fun e=>False.elim (Q _ _ x y e)⟩
  · have g := left_cross_old F.flow k n W T head.1 d reach x y
    exact ⟨fun _=>g.2,fun _=>g.1⟩
  · have g := right_cross_old F.flow S k n W T head.1 d reach x y
    exact ⟨fun _=>g.2,fun _=>g.1⟩

theorem real_room_target_guard {N : G} {C : History} (F : PhaseRows N) (S : reflectInvariant N)
    (k n : Nat) (B : onlyExtreme N (2^k)) (W : NarrowRoomWall.Shape (2^k) C) (T : n<2*2^k)
    {p q : P}
    (H : ∃ u, freshHead (K (2^k)) (A N (2^k)) n p u ∧ NarrowRoomSimulation.turn u p q)
    (E : ¬(diag p q ∧ C n (crossA p q) (crossB p q))) (O : ¬K (2^k) q) : meets C n q := by
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  obtain ⟨u,head,tr⟩ := H
  obtain ⟨motion,reach,_⟩ := actual_head_guards F S k n B head tr
  have box := NarrowObliqueGuard.room_pos _ head.1
  have qpos : 0≤q.1 ∧ 0≤q.2 := by
    unfold NarrowObliqueGuard.diagMove NarrowObliqueGuard.axisMove at motion
    omega
  have qreach : q.1≤2*(↑((2:Nat)^k):Int) ∨ q.2≤2*(↑((2:Nat)^k):Int) := by
    unfold NarrowObliqueGuard.diagMove NarrowObliqueGuard.axisMove at motion
    omega
  rcases NarrowObliqueGuard.room_exit_roof (↑((2:Nat)^k):Int) head.1 motion O
    with ⟨x,y,z⟩|a|b|⟨D,⟨x,y⟩|⟨x,y⟩⟩
  · exact NarrowRoomWall.all_rear_touched W (by omega) (Nat.le_of_lt T) x y z
  · exact NarrowRoomWall.all_roof_touched W (by omega) (Nat.le_of_lt T) (.inl
      ⟨a,qpos.1,NarrowObliqueGuard.reached_left_roof_age a (Int.le_refl _) qreach⟩)
  · exact NarrowRoomWall.all_roof_touched W (by omega) (Nat.le_of_lt T) (.inr
      ⟨b,qpos.2,NarrowObliqueGuard.reached_right_roof_age b (Int.le_refl _) qreach⟩)
  · have old := left_cross_old F.flow k n W T head.1 D reach x y
    have B : diag p q := by unfold diag NarrowObliqueGuard.diagMove at *; omega
    exact False.elim (E ⟨B,old.2⟩)
  · have old := right_cross_old F.flow S k n W T head.1 D reach x y
    have B : diag p q := by unfold diag NarrowObliqueGuard.diagMove at *; omega
    exact False.elim (E ⟨B,old.2⟩)

theorem actual_clip_start {N : G} {C : History} (F : Flow N) (k : Nat)
    (W : NarrowRoomWall.Shape (2^k) C) : matchesAt (K (2^k)) (A N (2^k)) C 0 := by
  intro p q I
  have b : ¬C 0 p q := fun g=>NarrowRoomWall.room_except_walls ((W.seed _ _).mp g) I
  have no (s t : P) (P : K (2^k) s) : ¬A N (2^k) 0 s t := by
    have P0 := (rooms_agree _ _).mp P
    have x : relativeRoom (2^k) (shiftPoint (2^k) s) := by
      simp only [relativeRoom,insideRoom,height,shiftPoint] at P0 ⊢
      omega
    intro e
    exact relativeRoom_empty_base F x ⟨_,e⟩
  have a : ¬A N (2^k) 0 p q := by
    rcases I with l|r
    · exact no _ _ l
    · exact fun e=>no _ _ r (F.edgeSym _ _ _ e)
  exact ⟨fun e=>False.elim (a e),fun e=>False.elim (b e)⟩

theorem real_room_instance {N : G} {C : History} (F : PhaseRows N) (S : reflectInvariant N)
    (k : Nat) (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k)) (E : emptyCapEdges N (2^k))
    (W : NarrowRoomWall.Shape (2^k) C) : DrivenRoom (2^k) (A N (2^k)) C (J (2^k)) := by
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  refine ⟨actual_clip_start F.flow k W,NarrowRoomWall.model_without_cap_init W,
    ?_,?_,?_,?_,?_,W.step,?_,?_,?_⟩
  · intro n T now p q J
    by_cases qI : K (2^k) q
    · exact now _ _ (.inr qI)
    · obtain ⟨_,f⟩ := jet_has_actual_free F.flow S k n J
      have old := NarrowRoomWall.no_old_exterior_jet W (by omega) T J qI
      exact ⟨fun e=>False.elim (f.2.2.2.1 e),fun e=>False.elim (old e)⟩
  · intro n _ p q J
    exact .inl (NarrowRoomWall.jets_have_inside_cross_corners J).1
  · intro n T q p f d side c
    exact actual_room_cross_agreement F S k n B R E W T q d side c
  · intro n _ p q c
    exact actual_local_no_cross F S k n c
  · intro n T p q I
    exact actual_local_step F S k n B R T I
  · intro n T _ p q H E O
    exact real_room_target_guard F S k n B W T H E O
  · intro n T p q j
    have roofs := NarrowRoomWall.outside_jets_land_on_roof j
    exact ⟨fun _=>NarrowRoomWall.all_roof_touched W (by omega) (Nat.le_of_lt T) roofs.1,
      fun q=>NarrowRoomWall.all_roof_touched W (by omega) (Nat.le_of_lt T) (roofs.2.resolve_left q)⟩
  · intro n _ p q j
    obtain ⟨m,pos,_,H,_⟩ := NarrowRoomWall.jet_height_pair j
    omega

theorem real_room_on_contact {N : G} {C : History} (F : PhaseRows N) (S : reflectInvariant N)
    (k : Nat) (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k)) (E : emptyCapEdges N (2^k))
    (W : NarrowRoomWall.Shape (2^k) C) (n : Nat) (T : n≤2*2^k) :
    matchesAt (K (2^k)) (A N (2^k)) C n :=
  (room_induction (real_room_instance F S k B R E W) n T).1

theorem empty_oblique_room_excludes_all_middle_sources {N : G} {C : History}
    (F : PhaseRows N) (S : reflectInvariant N) (k : Nat)
    (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k)) (E : emptyCapEdges N (2^k))
    (W : NarrowRoomWall.Shape (2^k) C) (endEmpty : ∀ p u, ¬freshHead everywhere C (2*2^k) p u)
    {p u q : P} (f : free N (4*2^k) u (shiftPoint (2^k) p) (shiftPoint (2^k) q)) :
    ¬K (2^k) p := by
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have f' : free N (2*2^k+2*2^k) u (shiftPoint (2^k) p) (shiftPoint (2^k) q) := by
    rwa [show 2*2^k+2*2^k=4*2^k by omega]
  intro P
  exact driven_room_endpoint (real_room_instance F S k B R E W) endEmpty p _
    (scope_opened_fresh F.flow _ _ (by omega) P f')

#print axioms left_cross_old
#print axioms right_cross_old
#print axioms actual_room_cross_agreement
#print axioms real_room_target_guard
#print axioms actual_clip_start
#print axioms real_room_instance
#print axioms real_room_on_contact
#print axioms empty_oblique_room_excludes_all_middle_sources
end NarrowRoomConcrete
