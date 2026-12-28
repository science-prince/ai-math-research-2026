import Lean

theorem wider_inline_geometry :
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

  let Shape (h : Nat) (C : History) : Prop :=
    (∀ p q, C 0 p q ↔ fixed h p q) ∧
    (∀ n, n<2*h → ∀ p q, C (n+1) p q ↔ C n p q ∨
      (modelAdded everywhere C (jets h) n p q ∨ modelAdded everywhere C (jets h) n q p))
  ∀ h (C : History), Shape h C → 4≤h →
    (∀ p u, p.1<p.2 → p.1≤2*(h:Int)-32 → ¬freshHead everywhere C (2*h-7) p u) →
    (∀ p u, p.1<p.2 → 2*(h:Int)-32<p.1 → ¬freshHead everywhere C (2*h-7) p u) →
    ∀ p u, ¬freshHead everywhere C (2*h) p u := by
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

  exact fun h C shape size far near =>
    exact_upper_near_far_partition (h:=h) (C:=C) shape size far near


#print axioms wider_inline_geometry
