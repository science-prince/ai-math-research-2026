
namespace NarrowLastSeven

def insideRoom (h : Nat) (p : P) : Prop :=
  (h:Int)<height p ∧ 2*p.2-p.1<2*(h:Int) ∧ 2*p.1-p.2<2*(h:Int)
def onLeftSide (h : Nat) (p : P) : Prop := 2*(h:Int)≤2*p.2-p.1
def nozzle (h t : Nat) (p q : P) : Prop :=
  ∃ m : Nat, 1≤m ∧ m<h ∧ t=2*m ∧
    p=(2*(m:Int),(h:Int)+m) ∧ q=(2*(m:Int)+1,(h:Int)+m-1)

theorem insideRoom_pos {h : Nat} {p : P} (r : insideRoom h p) :
    0<p.1 ∧ 0<p.2 := by
  unfold insideRoom height at r
  omega

theorem relative_birth_height (F : Flow N) (h n : Nat) {p q : P}
    (f : shiftHistory N h n p q) : height p ≤ (h:Int)+(3*(n:Int)+1)/2 := by
  have b := F.heightBound (2*h+n) (shiftPoint h p) (shiftPoint h q) f
  simp only [height,ceiling,shiftPoint,Int.natCast_mul,Int.natCast_add] at b ⊢
  omega

theorem not_rail_jump {h n : Nat} {p q : P} (S : onLeftSide h p)
    (Q : insideRoom h q) (R : ¬onLeftRoof h p) (B : height p ≤ (h:Int)+(3*(n:Int)+1)/2)
    (M : diagMove p q ∨ axisMove p q) :
    q.1=p.1+1 ∧ q.2=p.2-1 ∧
    onLeftRoof h (p.1,q.2) ∧ onLeftRoof h (q.1,p.2) ∧
    0≤p.1 ∧ 0≤q.1 ∧ p.1≤(n:Int) ∧ q.1≤(n:Int) := by
  have pp := insideRoom_pos Q
  unfold onLeftSide insideRoom height onLeftRoof diagMove axisMove at *
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  dsimp at *
  omega

theorem left_base_neighbor (F : Flow N) (k : Nat) :
    let h := (2:Nat)^k
    N (2*h) (shiftPoint h (roofPoint h 0)) (south (shiftPoint h (roofPoint h 0))) := by
  let h := (2:Nat)^k
  have pos : 0<h := Nat.pow_pos (by decide)
  have mS : (↑(h-1):Int)+1=(h:Int) := by omega
  have ph : shiftPoint h (roofPoint h 0)=evenTip ((↑(h-1):Int)+1) 0 := by
    rw [mS]
    simp [shiftPoint,roofPoint,evenTip] <;> omega
  have lit : pascal (h-1) 0=true := (pascal_succ_pow k 0).mpr ⟨Int.le_refl _,by omega⟩
  change N (2*h) (shiftPoint h (roofPoint h 0)) (south (shiftPoint h (roofPoint h 0)))
  rw [ph,show 2*h=2*(h-1)+2 by omega]
  exact (F.evenRow _ _ _).mpr (.inl ⟨lit,rfl⟩)

theorem free_left_enters_nozzle (F : PhaseRows N) (k n : Nat) {u p q : P}
    (T : n<2*2^k) (S : onLeftSide (2^k) p) (Q : insideRoom (2^k) q)
    (f : free N (2*2^k+n) u (shiftPoint (2^k) p) (shiftPoint (2^k) q)) :
    nozzle (2^k) n p q := by
  let h := (2:Nat)^k
  have hpos : 0<h := Nat.pow_pos (by decide)
  change n<2*h at T
  change onLeftSide h p at S
  change insideRoom h q at Q
  change free N (2*h+n) u (shiftPoint h p) (shiftPoint h q) at f
  change nozzle h n p q
  have mu := phaseUnit F (by omega) f
  have motion : diagMove p q ∨ axisMove p q := by
    unfold diagMove axisMove shiftPoint at *
    omega
  have ht : height p ≤ (h:Int)+(3*(n:Int)+1)/2 := by
    have b := F.flow.heightBound (2*h+n) (shiftPoint h p) u (touches f)
    simp only [height,ceiling,shiftPoint,Int.natCast_mul,Int.natCast_add] at b ⊢
    omega
  by_cases on : onLeftRoof h p
  · have P0 : 0≤p.1 := by
      have p0 := (insideRoom_pos Q).1
      unfold diagMove axisMove at motion
      omega
    let i := p.1.toNat
    have pEq : p=roofPoint h i := roof_as_point on P0
    have px : (i:Int)=p.1 := Int.toNat_of_nonneg P0
    have time : i≤n := by
      rw [pEq] at ht
      simp only [roofPoint,height] at ht
      omega
    have uniq : ∀ v, N (2*h+n) (shiftPoint h (roofPoint h i)) v ↔ v=u := by
      rw [←pEq]
      exact f.2.1
    have exactTime : i=n := by
      by_cases ne : i=n
      · exact ne
      · have high : i<n := Nat.lt_of_le_of_ne time ne
        have after : shiftHistory N h n (roofPoint h i) (roofPoint h (i+1)) := by
          have E := touched_at_roof_birth F.flow k i (by omega)
          exact edge_stays_le F.flow (by omega) (by omega) E
        have u1 := (uniq _).mp after
        by_cases zi : i=0
        · have old : N (2*h+n) (shiftPoint h (roofPoint h i))
                (south (shiftPoint h (roofPoint h i))) := by
            rw [zi]
            exact edge_stays F.flow (2*h) n (by omega) (left_base_neighbor F.flow k)
          have u2 := (uniq _).mp old
          have e := congrArg Prod.fst (u1.trans u2.symm)
          simp only [roofPoint,shiftPoint,south] at e
          omega
        · have old : shiftHistory N h n (roofPoint h i) (roofPoint h (i-1)) := by
            have E := touched_at_roof_birth F.flow k (i-1) (by omega)
            rw [show i-1+1=i by omega] at E
            exact F.flow.edgeSym _ _ _ (edge_stays_le F.flow (by omega) (by omega) E)
          have u2 := (uniq _).mp old
          have e := congrArg Prod.fst (u1.trans u2.symm)
          simp only [roofPoint,shiftPoint] at e
          omega
    rw [exactTime] at pEq uniq
    have tr := f.2.2.1
    rw [pEq] at tr
    by_cases N0 : n=0
    · rw [N0] at uniq tr
      have u0 := (uniq _).mp (by simpa using left_base_neighbor F.flow k)
      rw [←u0] at tr
      rw [pEq] at S
      have j := (branch_S _ _).mp tr
      simp only [shiftPoint,roofPoint] at j
      unfold insideRoom height at Q
      omega
    · have cap := touched_at_roof_birth F.flow k (n-1) (by omega)
      rw [show n-1+1=n by omega] at cap
      have u0 := (uniq _).mp (F.flow.edgeSym _ _ _ cap)
      rw [←u0] at tr
      let m := n/2
      rcases show n=2*m ∨ n=2*m+1 by omega with even|odd
      · have p0 : p=(2*(m:Int),(h:Int)+m) := by
          rw [pEq,even]
          simp only [roofPoint,Prod.mk.injEq]
          omega
        have step : shiftPoint h (roofPoint h (n-1)) = west (shiftPoint h (roofPoint h n)) := by
          simp only [shiftPoint,roofPoint,west,Prod.mk.injEq]
          omega
        rw [step] at tr
        have turn := (branch_W _ _).mp tr
        have q0 : q=(2*(m:Int)+1,(h:Int)+m-1) := by
          rw [←pEq,p0] at turn
          simp only [shiftPoint] at turn
          unfold insideRoom height at Q
          exact Prod.ext (by omega) (by omega)
        exact ⟨m,by omega,by omega,even,p0,q0⟩
      · have step : shiftPoint h (roofPoint h (n-1)) = west (south (shiftPoint h (roofPoint h n))) := by
          simp only [shiftPoint,roofPoint,west,south,Prod.mk.injEq]
          omega
        rw [step] at tr
        have turn := (branch_NE _ _).mp tr
        simp only [shiftPoint,roofPoint] at turn
        unfold insideRoom height at Q
        omega
  · have g := not_rail_jump S Q on ht motion
    have old := actual_left_roof_edges F.flow k n g.2.2.1 g.2.2.2.1
      (by omega) g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2 (by omega)
    have crossed : (shiftPoint h p).1 ≠ (shiftPoint h q).1 ∧
        (shiftPoint h p).2 ≠ (shiftPoint h q).2 := by unfold shiftPoint; omega
    have O := f.2.2.2.2
    exact False.elim (O ⟨crossed.1,crossed.2,old⟩)

#print axioms not_rail_jump
#print axioms left_base_neighbor
#print axioms free_left_enters_nozzle
end NarrowLastSeven


namespace NarrowLastSeven

theorem pascal_low_block (k a j : Nat) (A0 : a<2^k) (J0 : j<2^k) :
    pascal ((2:Nat)^k+a) (j:Int)=pascal a (j:Int) := by
  induction k generalizing a j with
  | zero =>
    have a0 : a=0 := by simp at A0; omega
    have j0 : j=0 := by simp at J0; omega
    subst a j
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at A0 J0 ⊢
    let a' := a/2
    let j' := j/2
    have old := ih a' j' (by omega) (by omega)
    rcases show a=2*a' ∨ a=2*a'+1 by omega with even|odd
    · have na : 2^k*2+a=2*(2^k+a') := by omega
      rcases show j=2*j' ∨ j=2*j'+1 by omega with ev|od
      · have nj : (j:Int)=2*(j':Int) := by omega
        rw [na,nj,even,(pascal_double _ _).1,(pascal_double _ _).1,old]
      · have nj : (j:Int)=2*(j':Int)+1 := by omega
        rw [na,nj,even,(pascal_double _ _).2,(pascal_double _ _).2]
    · have na : 2^k*2+a=2*(2^k+a')+1 := by omega
      rcases show j=2*j' ∨ j=2*j'+1 by omega with ev|od
      · have nj : (j:Int)=2*(j':Int) := by omega
        rw [na,nj,odd,(pascal_double_succ _ _).1,(pascal_double_succ _ _).1,old]
      · have nj : (j:Int)=2*(j':Int)+1 := by omega
        rw [na,nj,odd,(pascal_double_succ _ _).2,(pascal_double_succ _ _).2,old]

theorem left_nozzle_free (F : Flow N) (k n : Nat) {p q : P} (J : nozzle (2^k) n p q) :
    free N (2*2^k+n) (west (shiftPoint (2^k) p)) (shiftPoint (2^k) p) (shiftPoint (2^k) q) := by
  let h := (2:Nat)^k
  change nozzle h n p q at J
  obtain ⟨m,m0,M,rfl,rfl,rfl⟩ := J
  let a := h+m-1
  let p := shiftPoint h (2*(m:Int),(h:Int)+m)
  let q := shiftPoint h (2*(m:Int)+1,(h:Int)+m-1)
  change free N (2*h+2*m) (west p) p q
  have t : 2*h+2*m=2*a+2 := by omega
  have ha : ((a:Int)+1)=(h:Int)+m := by omega
  have ep : p=evenTip ((a:Int)+1) (m:Int) := by
    simp only [p,shiftPoint,evenTip,Prod.mk.injEq]
    omega
  have yes : pascal a ((m:Int)-1)=true := by
    have lit := pascal_pow_prefix k (m-1) (by omega)
    rw [show a=h+(m-1) by omega,show (m:Int)-1=↑(m-1:Nat) by omega]
    exact lit
  have no : pascal a (m:Int)=false := by
    have g := pascal_low_block k (m-1) m (by omega) M
    rw [show a=h+(m-1) by omega,g]
    cases test : pascal (m-1) (m:Int)
    · rfl
    · have b := (pascal_range _ _ test).2
      omega
  have s : single N (2*h+2*m) p (west p) := by
    intro u
    rw [t,ep,F.evenRow]
    simp [no,yes]
  have ac : active p := by
    rw [ep,evenTip_active (by omega)]
    omega
  have tr : turn (west p) p q := by
    apply (branch_W _ _).mpr
    simp only [p,q,shiftPoint]; omega
  have bd : ¬N (2*h+2*m) p q := by
    intro e
    have ee := congrArg Prod.snd ((s _).mp e)
    simp only [p,q,shiftPoint,west] at ee
    omega
  have bc : ¬(p.1≠q.1 ∧ p.2≠q.2 ∧ N (2*h+2*m) (p.1,q.2) (q.1,p.2)) := by
    rintro ⟨_,_,e⟩
    have hh := F.heightBound _ _ _ (F.edgeSym _ _ _ e)
    rw [t,ceiling_even] at hh
    simp only [p,q,shiftPoint,height] at hh
    omega
  exact ⟨ac,s,tr,bd,bc⟩

theorem left_nozzle_old_absent (F : Flow N) (k n : Nat) {p q : P} (J : nozzle (2^k) n p q) :
    ¬shiftHistory N (2^k) n p q := (left_nozzle_free F k n J).2.2.2.1

theorem left_nozzle_born (F : Flow N) (k n : Nat) {p q : P} (J : nozzle (2^k) n p q) :
    shiftHistory N (2^k) (n+1) p q := by
  have f := left_nozzle_free F k n J
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  change N (2*2^k+n+1) (shiftPoint (2^k) p) (shiftPoint (2^k) q)
  apply (F.nextNear (2*2^k+n) _ _ (by omega)).mpr
  exact .inr (.inl ⟨_,f⟩)

#print axioms pascal_low_block
#print axioms left_nozzle_free
#print axioms left_nozzle_old_absent
#print axioms left_nozzle_born
end NarrowLastSeven


namespace NarrowLastSeven

theorem mirror_involution (p : P) : mirrorPoint (mirrorPoint p)=p := by
  cases p
  rfl

theorem reflect_valid_turn {u p q : P} (ne : u≠p) (T : turn u p q) :
    turn (mirrorPoint u) (mirrorPoint p) (mirrorPoint q) := by
  rcases u with ⟨x,y⟩
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [turn,mirrorPoint,ne_eq,Prod.mk.injEq] at *
  by_cases dx : a-x=0 <;> by_cases dy : b-y=0 <;> simp [dx,dy] at T ⊢ <;> omega

theorem reflect_valid_free (F : Flow N) (S : reflectInvariant N) {t : Nat} {u p q : P}
    (ne : u≠p) (f : free N t u p q) :
    free N t (mirrorPoint u) (mirrorPoint p) (mirrorPoint q) := by
  have ac : active (mirrorPoint p) := by
    rcases p with ⟨a,b⟩
    have h := f.1
    simp only [active,mirrorPoint,ne_eq,Prod.mk.injEq] at h ⊢
    omega
  have E : single N t (mirrorPoint p) (mirrorPoint u) := by
    intro v
    constructor
    · intro e
      have e' := S _ _ _ e
      rw [mirror_involution] at e'
      have c := (f.2.1 _).mp e'
      have c' := congrArg mirrorPoint c
      rwa [mirror_involution] at c'
    · rintro rfl
      exact S _ _ _ (touches f)
  have old : ¬N t (mirrorPoint p) (mirrorPoint q) := by
    intro edge
    have o := S _ _ _ edge
    simp only [mirror_involution] at o
    exact f.2.2.2.1 o
  have blocked : ¬((mirrorPoint p).1≠(mirrorPoint q).1 ∧
      (mirrorPoint p).2≠(mirrorPoint q).2 ∧
      N t ((mirrorPoint p).1,(mirrorPoint q).2) ((mirrorPoint q).1,(mirrorPoint p).2)) := by
    rintro ⟨h₁,h₂,edge⟩
    have cross := F.edgeSym _ _ _ (S _ _ _ edge)
    exact f.2.2.2.2 ⟨h₂,h₁,cross⟩
  exact ⟨ac,E,reflect_valid_turn ne f.2.2.1,old,blocked⟩

theorem free_parent_ne (F : PhaseRows N) {t : Nat} {u p q : P}
    (T : 2≤t) (f : free N t u p q) : u≠p := by
  have fr : free N (t-1+1) u p q := by
    rwa [show t-1+1=t by omega]
  obtain ⟨_,prev⟩ := F.flow.incoming (t-1) _ _ _ (by omega) fr
  have m := phaseUnit F (by omega) prev
  rintro rfl
  unfold diagMove axisMove at m
  omega

def allNozzles (h n : Nat) (p q : P) : Prop :=
  nozzle h n p q ∨ nozzle h n (mirrorPoint p) (mirrorPoint q)

theorem jet_has_actual_free (F : Flow N) (S : reflectInvariant N) (k n : Nat)
    {p q : P} (J : allNozzles (2^k) n p q) :
    ∃ u, free N (2*2^k+n) u (shiftPoint (2^k) p) (shiftPoint (2^k) q) := by
  rcases J with l|r
  · exact ⟨_,left_nozzle_free F k n l⟩
  · have f := left_nozzle_free F k n r
    have e : west (shiftPoint (2^k) (mirrorPoint p)) ≠ shiftPoint (2^k) (mirrorPoint p) := by
      intro eq
      have h := congrArg Prod.fst eq
      simp only [west] at h
      omega
    have fr := reflect_valid_free F S e f
    exact ⟨_,fr⟩

theorem outside_offer_is_jet (F : PhaseRows N) (S : reflectInvariant N) (k n : Nat)
    (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k))
    {u p q : P} (T : n<2*2^k) (P : ¬insideRoom (2^k) p) (Q : insideRoom (2^k) q)
    (f : free N (2*2^k+n) u (shiftPoint (2^k) p) (shiftPoint (2^k) q)) :
    allNozzles (2^k) n p q := by
  let h : Nat := 2^k
  have hp : 0<h := Nat.pow_pos (by decide)
  change n<2*h at T
  change ¬insideRoom h p at P
  change insideRoom h q at Q
  have sides : onLeftSide h p ∨ onLeftSide h (mirrorPoint p) := by
    cases n with
    | zero =>
      rcases B _ _ _ f with l|r
      · simp only [shiftPoint,Prod.mk.injEq] at l
        simp only [onLeftSide,mirrorPoint]
        omega
      · simp only [shiftPoint,Prod.mk.injEq] at r
        simp only [onLeftSide,mirrorPoint]
        omega
    | succ n =>
      have D := all_free_beyond_rear F h n (by omega) B R f
      simp only [height,shiftPoint] at D
      simp only [insideRoom,height] at P
      simp only [onLeftSide,mirrorPoint]
      omega
  rcases sides with l|r
  · exact .inl (free_left_enters_nozzle F k n T l Q f)
  · have m := reflect_valid_free F.flow S (free_parent_ne F (by omega) f) f
    have Q' : insideRoom h (mirrorPoint q) := by
      simpa only [insideRoom,height,mirrorPoint,Int.add_comm, and_comm, and_left_comm] using Q
    exact .inr (free_left_enters_nozzle F k n T r Q' m)

theorem candidates_never_cross (F : PhaseRows N) {t : Nat} {u v p q : P} (T : 1≤t)
    (f : free N t u p q) (D : p.1≠q.1 ∧ p.2≠q.2) :
    ¬(free N t v (p.1,q.2) (q.1,p.2) ∨ free N t v (q.1,p.2) (p.1,q.2)) := by
  by_cases O : t%2=1
  · have eq : t=2*(t/2)+1 := by omega
    have d := F.axis _ _ _ _ (eq ▸ f)
    unfold axisMove at d
    omega
  · have eq : t=2*(t/2-1)+2 := by omega
    rw [eq] at f ⊢
    have first := F.evenPaint _ _ _ _ f
    have move := F.diag _ _ _ _ f
    rintro (g|g)
    all_goals
      have next := F.evenPaint _ _ _ _ g
      unfold diagMove height at *
      omega

#print axioms reflect_valid_turn
#print axioms reflect_valid_free
#print axioms free_parent_ne
#print axioms jet_has_actual_free
#print axioms outside_offer_is_jet
#print axioms candidates_never_cross
end NarrowLastSeven
