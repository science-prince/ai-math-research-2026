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

set_option maxHeartbeats 1900000

namespace NarrowObliqueGuard
abbrev P := Int × Int

def ht (p : P) : Int := p.1 + p.2

def room (h : Int) (p : P) : Prop :=
  h < ht p ∧ 2*p.2-p.1 < 2*h ∧ 2*p.1-p.2 < 2*h

def left (h : Int) (p : P) : Prop :=
  p.2 = h+(p.1+1)/2

def right (h : Int) (p : P) : Prop :=
  p.1 = h+(p.2+1)/2

def diagMove (p q : P) : Prop :=
  (q.1 = p.1+1 ∨ q.1=p.1-1) ∧ (q.2=p.2+1 ∨ q.2=p.2-1)

def axisMove (p q : P) : Prop :=
  ((q.1=p.1+1 ∨ q.1=p.1-1) ∧ q.2=p.2) ∨
  (q.1=p.1 ∧ (q.2=p.2+1 ∨ q.2=p.2-1))

def crossA (p q : P) : P := (q.1,p.2)
def crossB (p q : P) : P := (p.1,q.2)

theorem room_pos (h : Int) {p : P} (R : room h p) : 0 < p.1 ∧ 0 < p.2 := by
  unfold room ht at R; omega

theorem crossed_outside (h : Int) {p q : P} (R : room h p) (D : diagMove p q)
    (a : ¬room h (crossA p q)) (b : ¬room h (crossB p q)) (off : p.1 ≠ p.2) :
    (ht (crossA p q)=h ∧ ht (crossB p q)=h) ∨
    (left h (crossA p q) ∧ left h (crossB p q)) ∨
    (right h (crossA p q) ∧ right h (crossB p q)) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [room,ht,crossA,crossB,left,right,diagMove] at *
  rcases D with ⟨j|j,k|k⟩ <;> subst u <;> subst v <;> omega

theorem room_exit_roof (h : Int) {p q : P} (R : room h p)
    (D : diagMove p q ∨ axisMove p q) (Q : ¬room h q) :
    (0≤q.1 ∧ 0≤q.2 ∧ (ht q=h ∨ ht q=h-1)) ∨ left h q ∨ right h q ∨
    (diagMove p q ∧
      ((left h (crossA p q) ∧ left h (crossB p q)) ∨
        (right h (crossA p q) ∧ right h (crossB p q)))) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [room,ht,crossA,crossB,left,right,diagMove,axisMove] at *
  rcases D with D|D
  · rcases D with ⟨j|j,k|k⟩ <;> subst u <;> subst v <;> omega
  · rcases D with ⟨j|j,k⟩|⟨j,k|k⟩ <;> subst u <;> subst v <;> omega

theorem old_left_cross_age {h n : Int} {p q : P}
    (R : room h p) (D : diagMove p q) (K : n < 2*h)
    (reach : p.1 ≤ n ∨ p.2 ≤ n)
    (a : left h (crossA p q)) (b : left h (crossB p q)) :
    0≤(crossA p q).1 ∧ (crossA p q).1 ≤ n ∧
    0≤(crossB p q).1 ∧ (crossB p q).1 ≤ n := by
  have guardY : p.2 ≤ n → p.2 < 2*h := fun e => Int.lt_of_le_of_lt e K
  rcases reach with reach | reach
  all_goals
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    simp only [room,ht,crossA,crossB,left,diagMove] at *
    rcases D with ⟨j|j,k|k⟩ <;> subst u <;> subst v <;> omega

/-- The same age check after reflection. -/
theorem old_right_cross_age {h n : Int} {p q : P}
    (R : room h p) (D : diagMove p q) (K : n < 2*h)
    (reach : p.1 ≤ n ∨ p.2 ≤ n)
    (a : right h (crossA p q)) (b : right h (crossB p q)) :
    0≤(crossA p q).2 ∧ (crossA p q).2 ≤ n ∧
    0≤(crossB p q).2 ∧ (crossB p q).2 ≤ n := by
  have guardX : p.1 ≤ n → p.1 < 2*h := fun e => Int.lt_of_le_of_lt e K
  rcases reach with reach | reach
  all_goals
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    simp only [room,ht,crossA,crossB,right,diagMove] at *
    rcases D with ⟨j|j,k|k⟩ <;> subst u <;> subst v <;> omega

theorem reached_left_roof_age {h n : Int} {q : P} (L : left h q)
    (n0 : n≤2*h) (reach : q.1≤n ∨ q.2≤n) : q.1≤n := by
  simp only [left] at L
  omega

theorem reached_right_roof_age {h n : Int} {q : P} (L : right h q)
    (n0 : n≤2*h) (reach : q.1≤n ∨ q.2≤n) : q.2≤n := by
  simp only [right] at L
  omega

theorem jet_guard {h m : Int} (M : 1≤m) (B : m<h) :
    let p : P := (2*m,h+m)
    let q : P := (2*m+1,h+m-1)
    room h (crossA p q) ∧ room h (crossB p q) ∧ (room h q ∨ right h q) := by
  simp only [room,ht,crossA,crossB,right]
  omega

theorem jet_guard_swap {h m : Int} (M : 1≤m) (B : m<h) :
    let p : P := (h+m,2*m)
    let q : P := (h+m-1,2*m+1)
    room h (crossA p q) ∧ room h (crossB p q) ∧ (room h q ∨ left h q) := by
  simp only [room,ht,crossA,crossB,left]
  omega

#print axioms room_pos
#print axioms crossed_outside
#print axioms room_exit_roof
#print axioms old_left_cross_age
#print axioms old_right_cross_age
#print axioms reached_left_roof_age
#print axioms reached_right_roof_age
#print axioms jet_guard
#print axioms jet_guard_swap

end NarrowObliqueGuard


set_option maxHeartbeats 1500000

namespace NarrowRoomSimulation

abbrev P := Int × Int
abbrev History := Nat → P → P → Prop
abbrev Jets := Nat → P → P → Prop

def incidentTo (I : P → Prop) (p q : P) : Prop := I p ∨ I q
def meets (G : History) (n : Nat) (p : P) : Prop := ∃ u, G n p u
def single (G : History) (n : Nat) (p u : P) : Prop := ∀ v, G n p v ↔ v=u
def freshHead (I : P→Prop) (G : History) (n : Nat) (p u : P) : Prop :=
  I p ∧ 0<n ∧ ¬meets G (n-1) p ∧ single G n p u

def dxdy (p q : P) : P := (q.1-p.1,q.2-p.2)
def turn (u p q : P) : Prop :=
  let d := dxdy u p
  let e := dxdy p q
  if d.1=0 then e.2=d.2 ∧ (e.1=1 ∨ e.1=(-1))
  else if d.2=0 then e.1=d.1 ∧ (e.2=1 ∨ e.2=(-1))
  else (e.1=d.1 ∧ e.2=0) ∨ (e.1=0 ∧ e.2=d.2)

def diag (p q : P) : Prop := p.1≠q.1 ∧ p.2≠q.2
def crossA (p q : P) : P := (q.1,p.2)
def crossB (p q : P) : P := (p.1,q.2)

def raw (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
  (∃ u, freshHead I G n p u ∧ turn u p q) ∨ J n p q

def candidate (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
  raw I G J n p q ∧ ¬G n p q ∧ ¬(diag p q ∧ G n (crossA p q) (crossB p q))

def meetsCross (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
  diag p q ∧ (candidate I G J n (crossA p q) (crossB p q) ∨
    candidate I G J n (crossB p q) (crossA p q))

def modelAdded (I : P→Prop) (G : History) (J : Jets) (n : Nat) (p q : P) : Prop :=
  candidate I G J n p q ∧ ¬ meetsCross I G J n p q

def matchesAt (I : P→Prop) (A C : History) (n : Nat) : Prop :=
  ∀ p q, incidentTo I p q → (A n p q ↔ C n p q)

structure Boundaries (I : P→Prop) (A C : History) (J : Jets) (last : Nat) : Prop where
  start : matchesAt I A C 0
  jetHistory : ∀ n, n<last → matchesAt I A C n → ∀ p q, J n p q → (A n p q ↔ C n p q)
  jetCrossInterior : ∀ n, n<last → ∀ p q, J n p q →
    incidentTo I (crossA p q) (crossB p q)
  shield : ∀ n, n<last → ∀ p q, diag p q → ¬incidentTo I (crossA p q) (crossB p q) →
    ((∃ u, freshHead I A n p u ∧ turn u p q) ∨
     (∃ u, freshHead I C n p u ∧ turn u p q)) →
    (A n (crossA p q) (crossB p q) ↔ C n (crossA p q) (crossB p q))
  actualNoCross : ∀ n, n<last → ∀ p q, candidate I A J n p q → ¬meetsCross I A J n p q
  actualStep : ∀ n, n<last → ∀p q, incidentTo I p q →
    (A (n+1) p q ↔ A n p q ∨ (candidate I A J n p q ∨ candidate I A J n q p))
  modelStep : ∀ n, n<last → ∀p q, incidentTo I p q →
    (C (n+1) p q ↔ C n p q ∨ (modelAdded I C J n p q ∨ modelAdded I C J n q p))

variable {I : P→Prop} {A C : History} {J : Jets} {last t : Nat}

theorem heads_match_at (now : matchesAt I A C t)
    (prev : 0<t → matchesAt I A C (t-1)) (p u : P) :
    freshHead I A t p u ↔ freshHead I C t p u := by
  by_cases h : I p
  · by_cases tpos : 0<t
    · have E : meets A (t-1) p ↔ meets C (t-1) p := by
        unfold meets
        exact exists_congr (fun v => prev tpos _ _ (.inl h))
      have S : single A t p u ↔ single C t p u := by
        unfold single
        exact ⟨fun a v => (now p v (.inl h)).symm.trans (a v),
          fun c v => (now p v (.inl h)).trans (c v)⟩
      simp [freshHead,h,tpos,E,S]
    · simp [freshHead,tpos]
  · simp [freshHead,h]

theorem candidates_match_at (D : Boundaries I A C J last) (T : t<last)
    (now : matchesAt I A C t) (prev : 0<t → matchesAt I A C (t-1)) :
    ∀ p q, candidate I A J t p q ↔ candidate I C J t p q := by
  intro p q
  have rawEq : raw I A J t p q ↔ raw I C J t p q := by
    unfold raw
    exact or_congr (exists_congr (fun u => and_congr (heads_match_at now prev p u) Iff.rfl)) Iff.rfl
  have old (X : raw I A J t p q) : A t p q ↔ C t p q := by
    rcases X with ⟨u,f,_⟩|j
    · exact now p q (.inl f.1)
    · exact D.jetHistory t T now p q j
  have blk (X : raw I A J t p q) :
      (diag p q ∧ A t (crossA p q) (crossB p q)) ↔
      (diag p q ∧ C t (crossA p q) (crossB p q)) := by
    constructor <;> rintro ⟨d,w⟩ <;> refine ⟨d,?_⟩
    · by_cases z : incidentTo I (crossA p q) (crossB p q)
      · exact (now _ _ z).mp w
      · apply (D.shield t T _ _ d z ?_).mp w
        rcases X with h|j
        · exact .inl h
        · exact False.elim (z (D.jetCrossInterior t T _ _ j))
    · by_cases z : incidentTo I (crossA p q) (crossB p q)
      · exact (now _ _ z).mpr w
      · apply (D.shield t T _ _ d z ?_).mpr w
        rcases X with h|j
        · exact .inl h
        · exact False.elim (z (D.jetCrossInterior t T _ _ j))
  constructor
  · rintro ⟨rawA,hA,bA⟩
    exact ⟨rawEq.mp rawA,fun e=>hA ((old rawA).mpr e),fun e=>bA ((blk rawA).mpr e)⟩
  · rintro ⟨rawC,hC,bC⟩
    have rawA := rawEq.mpr rawC
    exact ⟨rawA,fun e=>hC ((old rawA).mp e),fun e=>bC ((blk rawA).mp e)⟩

theorem compare_rooms (D : Boundaries I A C J last) :
    ∀ n, n≤last → matchesAt I A C n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lim
    cases n with
    | zero => exact D.start
    | succ n =>
      have inT : n<last := by omega
      have now := ih n (by omega) (by omega)
      have prev (P : 0<n) := ih (n-1) (by omega) (by omega)
      have cp := candidates_match_at D inT now prev
      have sameAdded (p q : P) : candidate I A J n p q ↔ modelAdded I C J n p q := by
        constructor
        · intro a
          refine ⟨(cp _ _).mp a,?_⟩
          have D0 := D.actualNoCross n inT p q a
          simp only [meetsCross] at D0 ⊢
          rw [←cp (crossA p q) (crossB p q),←cp (crossB p q) (crossA p q)]
          exact D0
        · exact fun a => (cp _ _).mpr a.1
      intro p q ip
      rw [D.actualStep n inT _ _ ip,D.modelStep n inT _ _ ip,now p q ip,sameAdded p q,sameAdded q p]

theorem compare_live_rosters (D : Boundaries I A C J last) (n : Nat) (lim : n≤last) :
    ∀ p u, freshHead I A n p u ↔ freshHead I C n p u :=
  heads_match_at (compare_rooms D n lim) (fun _ => compare_rooms D (n-1) (by omega))

theorem empty_room_terminal_transfer (D : Boundaries I A C J last)
    (quiet : ∀p u, ¬freshHead I C last p u) :
    ∀p u, ¬freshHead I A last p u := by
  intro p u a
  exact quiet _ _ ((compare_live_rosters D last (by omega) p u).mp a)

#print axioms heads_match_at
#print axioms candidates_match_at
#print axioms compare_rooms
#print axioms compare_live_rosters
#print axioms empty_room_terminal_transfer

end NarrowRoomSimulation


namespace NarrowRoomLocal
open NarrowRoomSimulation

def I (h : Nat) : P → Prop := NarrowObliqueGuard.room h
def onRoof (h t : Nat) (p : P) : Prop :=
  (NarrowObliqueGuard.left h p ∧ 0≤p.1 ∧ p.1≤(t:Int)) ∨
  (NarrowObliqueGuard.right h p ∧ 0≤p.2 ∧ p.2≤(t:Int))

structure LocalWalls (h : Nat) (A C : History) : Prop where
  rearRoom : ∀ (t : Nat) p, 0≤p.1 → 0≤p.2 →
    (NarrowObliqueGuard.ht p=h ∨ NarrowObliqueGuard.ht p=(h:Int)-1) → meets C t p
  roofRoom : ∀ (t : Nat) p, onRoof h (2*h) p → meets C t p
  noCapActual : ∀ (t : Nat) p q, diag p q →
    0≤p.1 → 0≤p.2 → 0≤q.1 → 0≤q.2 → NarrowObliqueGuard.ht p=h →
    NarrowObliqueGuard.ht q=h → ¬A t p q
  noCapRoom : ∀ (t : Nat) p q, diag p q →
    0≤p.1 → 0≤p.2 → 0≤q.1 → 0≤q.2 → NarrowObliqueGuard.ht p=h →
    NarrowObliqueGuard.ht q=h → ¬C t p q
  leftEdgeActual : ∀ (t : Nat) p q, NarrowObliqueGuard.left h p → NarrowObliqueGuard.left h q →
    (p.1=q.1+1 ∨ p.1=q.1-1) → 0≤p.1 → 0≤q.1 →
    p.1≤(t:Int) → q.1≤(t:Int) → t≤2*h → A t p q
  leftEdgeRoom : ∀ (t : Nat) p q, NarrowObliqueGuard.left h p → NarrowObliqueGuard.left h q →
    (p.1=q.1+1 ∨ p.1=q.1-1) → 0≤p.1 → 0≤q.1 →
    p.1≤2*(h:Int) → q.1≤2*(h:Int) → C t p q
  rightEdgeActual : ∀ (t : Nat) p q, NarrowObliqueGuard.right h p → NarrowObliqueGuard.right h q →
    (p.2=q.2+1 ∨ p.2=q.2-1) → 0≤p.2 → 0≤q.2 →
    p.2≤(t:Int) → q.2≤(t:Int) → t≤2*h → A t p q
  rightEdgeRoom : ∀ (t : Nat) p q, NarrowObliqueGuard.right h p → NarrowObliqueGuard.right h q →
    (p.2=q.2+1 ∨ p.2=q.2-1) → 0≤p.2 → 0≤q.2 →
    p.2≤2*(h:Int) → q.2≤2*(h:Int) → C t p q

theorem cross_diag_of_motion (p q : P) (d : NarrowObliqueGuard.diagMove p q) :
    diag (crossA p q) (crossB p q) := by
  simp only [diag,crossA,crossB,NarrowObliqueGuard.diagMove] at *
  omega

theorem left_rail_old {h t : Nat} {A C : History} (W : LocalWalls h A C)
    {p q : P} (T : t<2*h) (P0 : I h p) (M : NarrowObliqueGuard.diagMove p q)
    (reach : p.1 ≤ (t:Int) ∨ p.2 ≤ (t:Int))
    (a : NarrowObliqueGuard.left h (crossA p q))
    (b : NarrowObliqueGuard.left h (crossB p q)) :
    A t (crossA p q) (crossB p q) ∧ C t (crossA p q) (crossB p q) := by
  have time : (t:Int)<2*(h:Int) := by omega
  obtain ⟨lo₁,hi₁,lo₂,hi₂⟩ := NarrowObliqueGuard.old_left_cross_age P0 M time reach a b
  have adjacent : (crossA p q).1=(crossB p q).1+1 ∨ (crossA p q).1=(crossB p q).1-1 := M.1
  exact ⟨W.leftEdgeActual t _ _ a b adjacent lo₁ lo₂ hi₁ hi₂ (Nat.le_of_lt T),
    W.leftEdgeRoom t _ _ a b adjacent lo₁ lo₂ (Int.le_trans hi₁ (Int.le_of_lt time)) (Int.le_trans hi₂ (Int.le_of_lt time))⟩

theorem right_rail_old {h t : Nat} {A C : History} (W : LocalWalls h A C)
    {p q : P} (T : t<2*h) (P0 : I h p) (M : NarrowObliqueGuard.diagMove p q)
    (reach : p.1 ≤ (t:Int) ∨ p.2 ≤ (t:Int))
    (a : NarrowObliqueGuard.right h (crossA p q))
    (b : NarrowObliqueGuard.right h (crossB p q)) :
    A t (crossA p q) (crossB p q) ∧ C t (crossA p q) (crossB p q) := by
  have time : (t:Int)<2*(h:Int) := by omega
  obtain ⟨lo₁,hi₁,lo₂,hi₂⟩ := NarrowObliqueGuard.old_right_cross_age P0 M time reach a b
  have adjacent : (crossA p q).2=(crossB p q).2+1 ∨ (crossA p q).2=(crossB p q).2-1 := by
    have g := M.2
    simp only [crossA,crossB]; omega
  exact ⟨W.rightEdgeActual t _ _ a b adjacent lo₁ lo₂ hi₁ hi₂ (Nat.le_of_lt T),
    W.rightEdgeRoom t _ _ a b adjacent lo₁ lo₂ (Int.le_trans hi₁ (Int.le_of_lt time)) (Int.le_trans hi₂ (Int.le_of_lt time))⟩

theorem real_room_exterior_shield {h t : Nat} {A C : History} (W : LocalWalls h A C)
    {p q : P} (T : t<2*h) (P0 : I h p) (off : p.1≠p.2)
    (M : NarrowObliqueGuard.diagMove p q) (reach : p.1≤(t:Int) ∨ p.2≤(t:Int))
    (Z : ¬incidentTo (I h) (crossA p q) (crossB p q)) :
    A t (crossA p q) (crossB p q) ↔ C t (crossA p q) (crossB p q) := by
  have ha : ¬NarrowObliqueGuard.room h (NarrowObliqueGuard.crossA p q) := fun z => Z (.inl z)
  have hb : ¬NarrowObliqueGuard.room h (NarrowObliqueGuard.crossB p q) := fun z => Z (.inr z)
  rcases NarrowObliqueGuard.crossed_outside _ P0 M ha hb off with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · have d := cross_diag_of_motion p q M
    have r := NarrowObliqueGuard.room_pos _ P0
    have l : 0≤q.1 ∧ 0≤q.2 := by unfold NarrowObliqueGuard.diagMove at M; omega
    exact ⟨fun x => False.elim (W.noCapActual t _ _ d l.1 (Int.le_of_lt r.2)
      (Int.le_of_lt r.1) l.2 a b x),
      fun x => False.elim (W.noCapRoom t _ _ d l.1 (Int.le_of_lt r.2)
        (Int.le_of_lt r.1) l.2 a b x)⟩
  · have old := left_rail_old W T P0 M reach a b
    exact ⟨fun _ => old.2,fun _ => old.1⟩
  · have old := right_rail_old W T P0 M reach a b
    exact ⟨fun _ => old.2,fun _ => old.1⟩

theorem room_exit_not_fresh {h t : Nat} {A C : History} (W : LocalWalls h A C)
    {p q : P} (T : t<2*h) (P0 : I h p) (D : NarrowObliqueGuard.diagMove p q ∨ NarrowObliqueGuard.axisMove p q)
    (R : p.1 ≤ (t:Int) ∨ p.2 ≤ (t:Int))
    (E : ¬(diag p q ∧ C t (crossA p q) (crossB p q))) (Q : ¬I h q) :
    meets C t q := by
  have r := NarrowObliqueGuard.room_pos _ P0
  have q0 : 0≤q.1 ∧ 0≤q.2 := by
    rcases D with s|s
    · unfold NarrowObliqueGuard.diagMove at s; omega
    · unfold NarrowObliqueGuard.axisMove at s; omega
  have reach : q.1 ≤ 2*(h:Int) ∨ q.2 ≤ 2*(h:Int) := by
    rcases D with s|s
    · unfold NarrowObliqueGuard.diagMove at s; omega
    · unfold NarrowObliqueGuard.axisMove at s; omega
  rcases NarrowObliqueGuard.room_exit_roof _ P0 D Q with ⟨a,b,c⟩|a|b|⟨d,⟨a,b⟩|⟨a,b⟩⟩
  · exact W.rearRoom t q a b c
  · exact W.roofRoom _ _ (.inl ⟨a,q0.1,NarrowObliqueGuard.reached_left_roof_age a (by omega) reach⟩)
  · exact W.roofRoom _ _ (.inr ⟨b,q0.2,NarrowObliqueGuard.reached_right_roof_age b (by omega) reach⟩)
  · have old := left_rail_old W T P0 d R a b
    have g : diag p q := by unfold diag; unfold NarrowObliqueGuard.diagMove at d; omega
    exact False.elim (E ⟨g,old.2⟩)
  · have old := right_rail_old W T P0 d R a b
    have g : diag p q := by unfold diag; unfold NarrowObliqueGuard.diagMove at d; omega
    exact False.elim (E ⟨g,old.2⟩)

#print axioms cross_diag_of_motion
#print axioms left_rail_old
#print axioms right_rail_old
#print axioms real_room_exterior_shield
#print axioms room_exit_not_fresh

end NarrowRoomLocal


namespace NarrowRoomSimulation

def everywhere (_ : P) : Prop := True
def confined (I : P→Prop) (C : History) (n : Nat) : Prop :=
  ∀ p u, freshHead everywhere C n p u → I p
def noCapEdges (h : Int) (C : History) (n : Nat) : Prop :=
  ∀ p q, NarrowObliqueGuard.ht p=h → NarrowObliqueGuard.ht q=h → ¬C n p q

theorem confinement_freshHead (Q : confined I C t) {p u : P} :
    freshHead everywhere C t p u ↔ freshHead I C t p u := by
  exact ⟨fun f => ⟨Q _ _ f,f.2⟩,fun f=>⟨True.intro,f.2⟩⟩

theorem confinement_added (Q : confined I C t) (p q : P) :
    modelAdded everywhere C J t p q ↔ modelAdded I C J t p q := by
  have rawSame (x y : P) : raw everywhere C J t x y ↔ raw I C J t x y := by
    unfold raw
    exact or_congr (exists_congr (fun _=>and_congr (confinement_freshHead Q) Iff.rfl)) Iff.rfl
  have candSame (x y : P) : candidate everywhere C J t x y ↔ candidate I C J t x y :=
    and_congr (rawSame _ _) Iff.rfl
  simp only [modelAdded,meetsCross,candSame]

theorem candidate_match_now (now : matchesAt I A C t)
    (prev : 0<t → matchesAt I A C (t-1))
    (jetHistory : ∀ p q, J t p q → (A t p q ↔ C t p q))
    (jetCrossInterior : ∀ p q, J t p q → incidentTo I (crossA p q) (crossB p q))
    (shield : ∀ p q, diag p q → ¬incidentTo I (crossA p q) (crossB p q) →
      (∃ u, freshHead I A t p u ∧ turn u p q) →
      (A t (crossA p q) (crossB p q) ↔ C t (crossA p q) (crossB p q))) :
    ∀ p q, candidate I A J t p q ↔ candidate I C J t p q := by
  intro p q
  have rawEq : raw I A J t p q ↔ raw I C J t p q := by
    unfold raw
    exact or_congr (exists_congr (fun u => and_congr (heads_match_at now prev p u) Iff.rfl)) Iff.rfl
  have old (X : raw I A J t p q) : A t p q ↔ C t p q := by
    rcases X with ⟨u,f,_⟩|j
    · exact now p q (.inl f.1)
    · exact jetHistory p q j
  have blk (X : raw I A J t p q) :
      (diag p q ∧ A t (crossA p q) (crossB p q)) ↔
      (diag p q ∧ C t (crossA p q) (crossB p q)) := by
    constructor <;> rintro ⟨d,w⟩ <;> refine ⟨d,?_⟩
    · by_cases z : incidentTo I (crossA p q) (crossB p q)
      · exact (now _ _ z).mp w
      · apply (shield _ _ d z ?_).mp w
        rcases X with h|j
        · exact h
        · exact False.elim (z (jetCrossInterior _ _ j))
    · by_cases z : incidentTo I (crossA p q) (crossB p q)
      · exact (now _ _ z).mpr w
      · apply (shield _ _ d z ?_).mpr w
        rcases X with h|j
        · exact h
        · exact False.elim (z (jetCrossInterior _ _ j))
  constructor
  · rintro ⟨rawA,hA,bA⟩
    exact ⟨rawEq.mp rawA,fun e=>hA ((old rawA).mpr e),fun e=>bA ((blk rawA).mpr e)⟩
  · rintro ⟨rawC,hC,bC⟩
    have rawA := rawEq.mpr rawC
    exact ⟨rawA,fun e=>hC ((old rawA).mp e),fun e=>bC ((blk rawA).mp e)⟩


structure DrivenRoom (h : Nat) (A C : History) (J : Jets) : Prop where
  clip0 : matchesAt (NarrowRoomLocal.I h) A C 0
  cap0 : noCapEdges h C 0
  jetHistory : ∀ n, n<2*h → matchesAt (NarrowRoomLocal.I h) A C n → ∀ p q, J n p q →
    (A n p q ↔ C n p q)
  jetCrossInterior : ∀ n, n<2*h → ∀ p q, J n p q →
    incidentTo (NarrowRoomLocal.I h) (crossA p q) (crossB p q)
  shield : ∀ n, n<2*h → noCapEdges h C n → ∀ p q, diag p q →
    ¬incidentTo (NarrowRoomLocal.I h) (crossA p q) (crossB p q) →
    (∃ u, freshHead (NarrowRoomLocal.I h) A n p u ∧ turn u p q) →
    (A n (crossA p q) (crossB p q) ↔ C n (crossA p q) (crossB p q))
  actualNoCross : ∀ n, n<2*h → ∀ p q, candidate (NarrowRoomLocal.I h) A J n p q →
    ¬meetsCross (NarrowRoomLocal.I h) A J n p q
  actualStep : ∀ n, n<2*h → ∀ p q, incidentTo (NarrowRoomLocal.I h) p q →
    (A (n+1) p q ↔ A n p q ∨ (candidate (NarrowRoomLocal.I h) A J n p q ∨
      candidate (NarrowRoomLocal.I h) A J n q p))
  modelFullStep : ∀ n, n<2*h → ∀ p q, (C (n+1) p q ↔ C n p q ∨
    (modelAdded everywhere C J n p q ∨ modelAdded everywhere C J n q p))
  exitGuard : ∀ n, n<2*h → noCapEdges h C n → ∀ p q,
    (∃ u, freshHead (NarrowRoomLocal.I h) A n p u ∧ turn u p q) →
    ¬(diag p q ∧ C n (crossA p q) (crossB p q)) → ¬NarrowRoomLocal.I h q → meets C n q
  jetTouches : ∀ n, n<2*h → ∀ p q, J n p q →
    (¬NarrowRoomLocal.I h p → meets C n p) ∧ (¬NarrowRoomLocal.I h q → meets C n q)
  jetHeight : ∀ n, n<2*h → ∀ p q, J n p q → (h:Int)<NarrowObliqueGuard.ht p

theorem room_induction {h : Nat} (D : DrivenRoom h A C J) :
    ∀ n, n≤2*h → matchesAt (NarrowRoomLocal.I h) A C n ∧
      confined (NarrowRoomLocal.I h) C n ∧ noCapEdges h C n := by
  let K := NarrowRoomLocal.I h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lim
    cases n with
    | zero => exact ⟨D.clip0,fun _ _ f=>False.elim (Nat.lt_irrefl 0 f.2.1),D.cap0⟩
    | succ n =>
      have T : n<2*h := by omega
      have ⟨now,conf,cap⟩ := ih n (by omega) (by omega)
      have prev (P : 0<n) := (ih (n-1) (by omega) (by omega)).1
      have cp := candidate_match_now now prev
        (D.jetHistory n T now) (D.jetCrossInterior n T) (D.shield n T cap)
      have modelStep (p q : P) : C (n+1) p q ↔
          C n p q ∨ (modelAdded K C J n p q ∨ modelAdded K C J n q p) := by
        rw [D.modelFullStep n T p q,confinement_added conf p q,confinement_added conf q p]
      have sameAdded (p q : P) : candidate K A J n p q ↔ modelAdded K C J n p q := by
        constructor
        · intro a
          refine ⟨(cp _ _).mp a,?_⟩
          have b := D.actualNoCross n T p q a
          simp only [meetsCross] at b ⊢
          rw [←cp (crossA p q) (crossB p q),←cp (crossB p q) (crossA p q)]
          exact b
        · exact fun a => (cp _ _).mpr a.1
      constructor
      · intro p q hp
        rw [D.actualStep n T p q hp,modelStep p q,now p q hp,sameAdded p q,sameAdded q p]
      constructor
      · intro p u f
        by_cases hp : K p
        · exact hp
        · have edge := (f.2.2.2 u).mpr rfl
          have fresh : ¬meets C n p := by simpa using f.2.2.1
          rcases (modelStep p u).mp edge with old|a|a
          · exact False.elim (fresh ⟨u,old⟩)
          · rcases a.1.1 with ⟨_,hd,_⟩|j
            · exact False.elim (hp hd.1)
            · exact False.elim (fresh ((D.jetTouches n T _ _ j).1 hp))
          · rcases a.1.1 with ⟨v,hd,tr⟩|j
            · have hA := (heads_match_at now prev u v).mpr hd
              exact False.elim (fresh (D.exitGuard n T cap u p ⟨v,hA,tr⟩ a.1.2.2 hp))
            · exact False.elim (fresh ((D.jetTouches n T _ _ j).2 hp))
      · intro p q hp hq e
        have above (u v : P) (c : modelAdded K C J n u v) : (h:Int)<NarrowObliqueGuard.ht u := by
          rcases c.1.1 with ⟨_,d,_⟩|j
          · exact d.1.1
          · exact D.jetHeight n T _ _ j
        rcases (modelStep p q).mp e with old|a|a
        · exact cap _ _ hp hq old
        · exact (Int.ne_of_lt (above _ _ a)) hp.symm
        · exact (Int.ne_of_lt (above _ _ a)) hq.symm

theorem driven_room_endpoint {h : Nat} (D : DrivenRoom h A C J)
    (quiet : ∀ p u, ¬freshHead everywhere C (2*h) p u) :
    ∀ p u, ¬freshHead (NarrowRoomLocal.I h) A (2*h) p u := by
  have ⟨now,conf,_⟩ := room_induction D (2*h) (by omega)
  have prev (_ : 0<2*h) := (room_induction D (2*h-1) (by omega)).1
  intro p u f
  exact quiet _ _
    ((confinement_freshHead conf).mpr ((heads_match_at now prev p u).mp f))

#print axioms confinement_freshHead
#print axioms confinement_added
#print axioms candidate_match_now
#print axioms room_induction
#print axioms driven_room_endpoint
end NarrowRoomSimulation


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
