
namespace NarrowRoomWall

open NarrowRoomSimulation

def roof (h i : Nat) : P := ((i:Int),(h:Int)+((i:Int)+1)/2)
def swap (p : P) : P := (p.2,p.1)
def rear (h i : Nat) : P := (i,(h:Int)-1-i)
def rearRight (h i : Nat) : P := (↑i+1,(h:Int)-1-i)
def rearUp (h i : Nat) : P := (i,(h:Int)-i)
def fixedDirect (h : Nat) (p q : P) : Prop :=
  (∃ i : Nat, i<2*h ∧
    ((p=roof h i ∧ q=roof h (i+1)) ∨ (p=swap (roof h i) ∧ q=swap (roof h (i+1))))) ∨
  (∃ i : Nat, i<h ∧ p=rear h i ∧ (q=rearRight h i ∨ q=rearUp h i))
def fixed (h : Nat) (p q : P) : Prop := fixedDirect h p q ∨ fixedDirect h q p
def leftJet (h n : Nat) (p q : P) : Prop :=
  ∃ m : Nat, 1≤m ∧ m<h ∧ n=2*m ∧ p=(2*(m:Int),(h:Int)+m) ∧ q=(2*(m:Int)+1,(h:Int)+m-1)
def jets (h : Nat) : Jets := fun n p q =>
  leftJet h n p q ∨ leftJet h n (swap p) (swap q)

structure Shape (h : Nat) (C : History) : Prop where
  seed : ∀ p q, C 0 p q ↔ fixed h p q
  step : ∀ n, n<2*h → ∀ p q, C (n+1) p q ↔ C n p q ∨
    (modelAdded everywhere C (jets h) n p q ∨ modelAdded everywhere C (jets h) n q p)

theorem fixed_direct_height {h : Nat} {p q : P} (e : fixedDirect h p q) :
    NarrowObliqueGuard.ht p<NarrowObliqueGuard.ht q := by
  rcases e with ⟨i,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨i,_,rfl,rfl|rfl⟩
  all_goals simp only [NarrowObliqueGuard.ht,roof,swap,rear,rearRight,rearUp,Int.natCast_add,
    Int.natCast_one]; omega

theorem fixed_height_change {h : Nat} {p q : P} (e : fixed h p q) :
    NarrowObliqueGuard.ht p≠NarrowObliqueGuard.ht q := by
  rcases e with d|d
  · exact Int.ne_of_lt (fixed_direct_height d)
  · exact (Int.ne_of_lt (fixed_direct_height d)).symm

theorem model_without_cap_init {h : Nat} {C : History} (W : Shape h C) :
    noCapEdges h C 0 := by
  intro p q hp hq e
  exact fixed_height_change ((W.seed _ _).mp e) (hp.trans hq.symm)

theorem room_except_walls {h : Nat} {p q : P} (e : fixed h p q) :
    ¬incidentTo (NarrowRoomLocal.I h) p q := by
  have split (a b : P) (hE : fixedDirect h a b) :
      ¬NarrowRoomLocal.I h a ∧ ¬NarrowRoomLocal.I h b := by
    rcases hE with ⟨i,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨i,_,rfl,rfl|rfl⟩
    all_goals
      simp only [NarrowRoomLocal.I,NarrowObliqueGuard.room,NarrowObliqueGuard.ht,roof,swap,
        rear,rearRight,rearUp,Int.natCast_add,Int.natCast_one]
      omega
  rcases e with a|b
  · exact fun x => x.elim (split _ _ a).1 (split _ _ a).2
  · exact fun x => x.elim (split _ _ b).2 (split _ _ b).1

theorem keep_test_edge {h n : Nat} {C : History} (W : Shape h C) (T : n≤2*h)
    {p q : P} (base : fixed h p q) : C n p q := by
  induction n with
  | zero => exact (W.seed _ _).mpr base
  | succ n ih => exact (W.step n (by omega) _ _).mpr (.inl (ih (by omega)))

theorem all_rear_touched {h n : Nat} {C : History} (W : Shape h C)
    (H : 1≤h) (T : n≤2*h) {p : P} (X : 0≤p.1) (Y : 0≤p.2)
    (B : NarrowObliqueGuard.ht p=(h:Int) ∨ NarrowObliqueGuard.ht p=(h:Int)-1) :
    meets C n p := by
  rcases p with ⟨x,y⟩
  simp only [NarrowObliqueGuard.ht] at B
  rcases B with high|low
  · by_cases x0 : x=0
    · have p : (x,y)=rearUp h 0 := by
        simp only [rearUp,Int.natCast_zero,Int.sub_zero,Prod.mk.injEq]
        omega
      exact ⟨rear h 0,keep_test_edge W T (.inr (.inr ⟨0,by omega,rfl,.inr p⟩))⟩
    · let i := (x-1).toNat
      have eq : (i:Int)=x-1 := Int.toNat_of_nonneg (by omega)
      have p : (x,y)=rearRight h i := by
        simp only [rearRight,Prod.mk.injEq]
        omega
      exact ⟨rear h i,keep_test_edge W T (.inr (.inr ⟨i,by omega,rfl,.inl p⟩))⟩
  · let i := x.toNat
    have eq : (i:Int)=x := Int.toNat_of_nonneg X
    have p : (x,y)=rear h i := by
      simp only [rear,Prod.mk.injEq]
      omega
    exact ⟨rearRight h i,keep_test_edge W T (.inl (.inr ⟨i,by omega,p,.inl rfl⟩))⟩

theorem all_roof_touched {h n : Nat} {C : History} (W : Shape h C) (H : 1≤h)
    (T : n≤2*h) {p : P} (B : NarrowRoomLocal.onRoof h (2*h) p) : meets C n p := by
  rcases B with ⟨l,a,b⟩|⟨r,a,b⟩
  · let i := p.1.toNat
    have eq : (i:Int)=p.1 := Int.toNat_of_nonneg a
    have pEq : p=roof h i := by
      apply Prod.ext
      · exact eq.symm
      · simpa only [roof,eq,NarrowObliqueGuard.left] using l
    by_cases E : i<2*h
    · exact ⟨roof h (i+1),keep_test_edge W T (.inl (.inl ⟨i,E,.inl ⟨pEq,rfl⟩⟩))⟩
    · have z : i-1+1=i := by omega
      exact ⟨roof h (i-1),keep_test_edge W T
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
