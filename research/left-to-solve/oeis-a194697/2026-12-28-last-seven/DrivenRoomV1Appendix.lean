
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
