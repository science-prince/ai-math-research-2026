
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
