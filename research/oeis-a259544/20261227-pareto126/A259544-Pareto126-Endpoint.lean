import NormalizeCoverV2
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace A259544ShortSubsetV1
open PackedOuterEightV1 (Good)

def HasShort (s : List Nat) (K : Nat) : Prop :=
  ∃ t : List Nat, t.Sublist s ∧ t.length=7 ∧ ∃ lo hi : Nat,
    hi≤lo+K ∧ ∀ x∈t, lo≤x ∧ x≤hi

theorem short_at_end {K a b c d x y z w : Nat}
    (ord : z ≤ w) (short : HasShort [a,b,c,d,x,y,z,w] K) :
    z ≤ a+K ∨ w ≤ b+K := by
  obtain ⟨t,ht,sz,lo,hi,hd,bd⟩ := short
  by_cases ha : a∈t
  · by_cases hw : w∈t
    · exact Or.inl (by
        have L := (bd a ha).1
        have R := (bd w hw).2
        omega)
    · have htl : t.Sublist [a,b,c,d,x,y,z] :=
        List.Sublist.of_sublist_append_left (by
          intro u hu hf
          have e : u=w := by simpa using hf
          exact hw (e ▸ hu)) ht
      have eq : t=[a,b,c,d,x,y,z] := htl.eq_of_length (by simp [sz])
      have L := (bd a ha).1
      have R := (bd z (by rw [eq]; simp)).2
      exact Or.inl (by omega)
  · have htr : t.Sublist [b,c,d,x,y,z,w] := by
      rcases List.sublist_cons_iff.mp ht with t0 | ⟨k,rfl,t0⟩
      · exact t0
      · exact (ha List.mem_cons_self).elim
    have eq : t=[b,c,d,x,y,z,w] := htr.eq_of_length (by simp [sz])
    have L := (bd b (by rw [eq]; simp)).1
    have R := (bd w (by rw [eq]; simp)).2
    exact Or.inr (by omega)

theorem shift (s : List Nat) (a : Nat) (lo : ∀ x ∈ s, a ≤ x) (h : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) :
    (∀ u v : List Nat, u.Sublist (s.map (fun x => x - a)) → v.Sublist (s.map (fun x => x - a)) →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  have eq (v : List Nat) (u : ∀ x ∈ v, a ≤ x) :
      (v.map (fun x => x - a)).sum + a * v.length = v.sum := by
    induction v with
    | nil => simp
    | cons y t ih =>
      have b := u y List.mem_cons_self
      have l := ih (fun x hx => u x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.sum_cons]
      omega
  intro u v hu hv lu lv e
  obtain ⟨i,f,rfl⟩ := List.sublist_map_iff.mp hu
  obtain ⟨j,g,rfl⟩ := List.sublist_map_iff.mp hv
  rw [List.length_map] at lu lv
  rw [List.length_map,List.length_map] at e
  apply congrArg _
  apply h _ _ f g lu lv
  rw [←eq i (fun x hx => lo x (f.subset hx)),←eq j (fun x hx => lo x (g.subset hx)),
    Nat.add_mul,Nat.add_mul,e,Nat.mul_assoc a i.length j.length,
    Nat.mul_assoc a j.length i.length,Nat.mul_comm j.length i.length]

theorem reflect (s : List Nat) (a : Nat) (up : ∀ x ∈ s, x ≤ a) (h : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) :
    (∀ u v : List Nat, u.Sublist (s.reverse.map (fun x => a - x)) → v.Sublist (s.reverse.map (fun x => a - x)) →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  have eq (v : List Nat) (u : ∀ x ∈ v, x ≤ a) :
      (v.map (fun x => a - x)).sum + v.sum = a * v.length := by
    induction v with
    | nil => simp
    | cons y t ih =>
      have b := u y List.mem_cons_self
      have l := ih (fun x hx => u x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.sum_cons]
      omega
  intro u v hu hv lu lv e
  obtain ⟨i,f,rfl⟩ := List.sublist_map_iff.mp hu
  obtain ⟨j,g,rfl⟩ := List.sublist_map_iff.mp hv
  rw [List.length_map] at lu lv
  rw [List.length_map,List.length_map] at e
  have L := congrArg (fun q => q * j.length) (eq i (fun x hx =>
    up x (List.mem_reverse.mp (f.subset hx))))
  have R := congrArg (fun q => q * i.length) (eq j (fun x hx =>
    up x (List.mem_reverse.mp (g.subset hx))))
  rw [Nat.add_mul,Nat.mul_assoc a i.length j.length,e] at L
  rw [Nat.add_mul,Nat.mul_assoc a j.length i.length,Nat.mul_comm j.length i.length] at R
  have rev : i.reverse = j.reverse := by
    apply h _ _ (List.sublist_reverse_iff.mp f) (List.sublist_reverse_iff.mp g)
    · rwa [List.length_reverse]
    · rwa [List.length_reverse]
    · rw [List.length_reverse,List.length_reverse,List.sum_reverse,List.sum_reverse]
      omega
  have := congrArg List.reverse rev
  rw [List.reverse_reverse,List.reverse_reverse] at this
  rw [this]


/-- A numerical certification can focus on appending to a short seven-point
    prefix; no new inside-insertion analysis is needed. -/
def RightAppendLower (K D : Nat) : Prop :=
  ∀ b c d x y z w : Nat, [0,b,c,d,x,y,z,w].Pairwise (· < ·) →
      Good [0,b,c,d,x,y,z,w] → z≤K → D≤w

theorem positive_bound_from_append {K D a b c d x y z w : Nat}
    (lower : RightAppendLower K D) (positive : 0 < a)
    (ord : [a,b,c,d,x,y,z,w].Pairwise (· < ·))
    (good : Good [a,b,c,d,x,y,z,w])
    (short : HasShort [a,b,c,d,x,y,z,w] K) : D+1≤w := by
  have o := ord
  simp at o
  rcases short_at_end (by omega) short with wide | rev
  · have n := shift [a,b,c,d,x,y,z,w] a (by simp; omega) good
    change Good [a-a,b-a,c-a,d-a,x-a,y-a,z-a,w-a] at n
    rw [Nat.sub_self] at n
    have claim := lower (b-a) (c-a) (d-a) (x-a) (y-a) (z-a) (w-a)
      (by simp; omega) n (by omega)
    omega
  · have n := reflect [a,b,c,d,x,y,z,w] w (by simp; omega) good
    change Good [w-w,w-z,w-y,w-x,w-d,w-c,w-b,w-a] at n
    rw [Nat.sub_self] at n
    have claim := lower (w-z) (w-y) (w-x) (w-d) (w-c) (w-b) (w-a)
      (by simp; omega) n (by omega)
    omega

end A259544ShortSubsetV1
#print axioms A259544ShortSubsetV1.short_at_end
#print axioms A259544ShortSubsetV1.positive_bound_from_append
