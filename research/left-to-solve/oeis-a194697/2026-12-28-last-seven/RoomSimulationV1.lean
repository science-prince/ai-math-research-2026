
import Lean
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
