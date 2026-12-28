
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
