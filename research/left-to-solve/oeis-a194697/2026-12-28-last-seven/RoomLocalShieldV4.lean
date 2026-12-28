
import Lean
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
