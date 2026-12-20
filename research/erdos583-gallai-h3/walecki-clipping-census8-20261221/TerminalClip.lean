import StarTheorem

/-! A second deficient center: delete any chosen hub edge to slots 1,…,l.
    The clipped decomposition still uses exactly l+1 nonempty paths. -/
namespace E583

theorem path_pos_unique {p : Path} {n a b t u : Nat} (hs : p.Simple n)
    (ht : t < p.last) (hu : u < p.last)
    (he : Pair a b (p.vertex t) (p.vertex (t+1))) (hf : Pair a b (p.vertex u) (p.vertex (u+1))) :
    t = u := by
  rcases pair_trans he hf with ⟨h,_⟩ | ⟨h,g⟩
  · exact hs.2 t u (by omega) (by omega) h
  · have h' := hs.2 t (u+1) (by omega) (by omega) h
    have g' := hs.2 (t+1) u (by omega) (by omega) g
    omega

def dropFirst (p : Path) : Path := ⟨p.last-1,fun t => p.vertex (t+1)⟩
def dropLast (p : Path) : Path := ⟨p.last-1,p.vertex⟩

theorem dropFirst_simple {p : Path} {n : Nat} (hs : p.Simple n) (hp : 1 ≤ p.last) :
    (dropFirst p).Simple n := by
  constructor
  · intro t ht
    change t ≤ p.last-1 at ht
    exact hs.1 (t+1) (by omega)
  · intro t u ht hu h
    change t ≤ p.last-1 at ht
    change u ≤ p.last-1 at hu
    have he := hs.2 (t+1) (u+1) (by omega) (by omega) h
    omega

theorem dropLast_simple {p : Path} {n : Nat} (hs : p.Simple n) :
    (dropLast p).Simple n := by
  constructor
  · intro t ht
    change t ≤ p.last-1 at ht
    exact hs.1 t (by omega)
  · intro t u ht hu h
    change t ≤ p.last-1 at ht
    change u ≤ p.last-1 at hu
    exact hs.2 t u (by omega) (by omega) h

theorem dropFirst_uses {p : Path} {n a b : Nat} (hs : p.Simple n) (hp : 1 ≤ p.last) :
    (dropFirst p).Uses a b ↔ p.Uses a b ∧ ¬ Pair a b (p.vertex 0) (p.vertex 1) := by
  constructor
  · rintro ⟨t,ht,he⟩
    change t < p.last-1 at ht
    change Pair a b (p.vertex (t+1)) (p.vertex (t+1+1)) at he
    refine ⟨⟨t+1,by omega,he⟩,?_⟩
    intro h
    have hne := path_pos_unique hs (by omega : t+1 < p.last) (by omega : 0 < p.last) he h
    omega
  · rintro ⟨⟨t,ht,he⟩,h⟩
    have h1 : 1 ≤ t := by
      by_cases hn : t=0
      · subst t
        exact (h he).elim
      · omega
    refine ⟨t-1,by change t-1 < p.last-1; omega,?_⟩
    change Pair a b (p.vertex (t-1+1)) (p.vertex (t-1+1+1))
    simpa only [show t-1+1=t by omega] using he

theorem dropLast_uses {p : Path} {n a b : Nat} (hs : p.Simple n) (hp : 1 ≤ p.last) :
    (dropLast p).Uses a b ↔ p.Uses a b ∧ ¬ Pair a b (p.vertex (p.last-1)) (p.vertex p.last) := by
  have hlast : p.last-1+1 = p.last := by omega
  constructor
  · rintro ⟨t,ht,he⟩
    change t < p.last-1 at ht
    refine ⟨⟨t,by omega,he⟩,?_⟩
    intro h
    have hh : Pair a b (p.vertex (p.last-1)) (p.vertex (p.last-1+1)) := by
      simpa only [hlast] using h
    have hne := path_pos_unique hs (by omega : t < p.last) (by omega : p.last-1 < p.last) he hh
    omega
  · rintro ⟨⟨t,ht,he⟩,h⟩
    have h1 : t < p.last-1 := by
      by_cases hn : t=p.last-1
      · subst t
        exact (h (by simpa only [hlast] using he)).elim
      · omega
    exact ⟨t,h1,he⟩

def clipRow (l d i : Nat) : Path :=
  if i ≤ d-l then dropFirst (row l d i) else dropLast (row l d i)

theorem row_length_lower {l d i : Nat} (hl : 1 ≤ l) : 2 ≤ (row l d i).last := by
  unfold row rowPos Path.map
  split <;> (try split) <;> simp <;> omega

theorem clip_simple {l d i : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1) :
    0 < (clipRow l d i).last ∧ (clipRow l d i).Simple (2*l+2) := by
  have hl := row_length_lower (d:=d) (i:=i) (by omega : 1 ≤ l)
  have hr := row_simple hi hil hd
  unfold clipRow
  split
  · exact ⟨by change 0 < (row l d i).last-1; omega,dropFirst_simple hr (by omega)⟩
  · exact ⟨by change 0 < (row l d i).last-1; omega,dropLast_simple hr⟩

theorem row_double_boundary {l d i : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (h : i ≤ d-l) :
    (row l d i).vertex 0 = i ∧ (row l d i).vertex 1 = 2*l := by
  unfold row rowPos Path.map
  rw [if_pos h]
  exact ⟨label_first (by omega),label_hub l i⟩

theorem row_single_boundary {l d i : Nat} (_hi : 1 ≤ i) (hil : i ≤ l) (h : ¬ i ≤ d-l) :
    (row l d i).vertex ((row l d i).last-1) = 2*l ∧
      (row l d i).vertex (row l d i).last = i := by
  have hl : 1 ≤ l := by omega
  have h0 : 2*l ≠ 0 := by omega
  have hL : ¬ 2*l+1 ≤ 2*l := by omega
  have hp : singlePos l (2*l) = 2*l := by simp [singlePos,h0]
  have hq : singlePos l (2*l+1) = 0 := by simp [singlePos,hL]
  unfold row rowPos Path.map
  rw [if_neg h]
  split
  · change rowLabel l i (singlePos l (2*l+1-1)) = 2*l ∧
      rowLabel l i (singlePos l (2*l+1)) = i
    simpa only [show 2*l+1-1=2*l by omega,hp,hq] using ⟨label_hub l i,label_first hl⟩
  · change rowLabel l i (singlePos l (2*l-1+1)) = 2*l ∧
      rowLabel l i (singlePos l (2*l+1)) = i
    simpa only [show 2*l-1+1=2*l by omega,hp,hq] using ⟨label_hub l i,label_first hl⟩

theorem clip_uses {l d i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1) :
    (clipRow l d i).Uses a b ↔ (row l d i).Uses a b ∧ ¬ Pair a b (2*l) i := by
  have hl := row_length_lower (d:=d) (i:=i) (by omega : 1 ≤ l)
  have hr := row_simple hi hil hd
  unfold clipRow
  split
  · rename_i h
    have hc := row_double_boundary hi hil h
    rw [dropFirst_uses hr (by omega),hc.1,hc.2,pair_flip_right]
  · rename_i h
    have hc := row_single_boundary hi hil h
    rw [dropLast_uses hr (by omega),hc.1,hc.2]

def Removed (l : Nat) (B : Nat → Prop) (a b : Nat) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ l ∧ B i ∧ Pair a b (2*l) i

def clippedRows (l d : Nat) (B : Nat → Prop) [DecidablePred B] (k : Fin (l+1)) : Path :=
  if k.val < l then
    if B (k.val+1) then clipRow l d (k.val+1) else row l d (k.val+1)
  else spare l d

theorem removed_tag {l d i a b : Nat} {B : Nat → Prop}
    (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1)
    (h : (row l d i).Uses a b) :
    Removed l B a b ↔ B i ∧ Pair a b (2*l) i := by
  constructor
  · rintro ⟨j,hj,hjl,hB,he⟩
    have hu := (row_uses_iff hj hjl hd).mpr (Or.inr (Or.inl (Or.inl he)))
    have hij := row_unique hi hil hj hjl hd h hu
    subst j
    exact ⟨hB,he⟩
  · rintro ⟨hB,he⟩
    exact ⟨i,hi,hil,hB,he⟩

theorem clippedRows_uses {l d a b : Nat} {B : Nat → Prop} [DecidablePred B]
    (hl : 1 ≤ l) (hd : d ≤ 2*l-1) (k : Fin (l+1)) :
    (clippedRows l d B k).Uses a b ↔ (starRows l d k).Uses a b ∧ ¬ Removed l B a b := by
  unfold clippedRows starRows
  split
  · rename_i hk
    have hi : 1 ≤ k.val+1 := by omega
    have hil : k.val+1 ≤ l := by omega
    split
    · rename_i hB
      rw [clip_uses hi hil hd]
      constructor
      · rintro ⟨h,hn⟩
        exact ⟨h,fun hh => hn ((removed_tag hi hil hd h).mp hh).2⟩
      · rintro ⟨h,hn⟩
        exact ⟨h, fun hh => hn ((removed_tag hi hil hd h).mpr ⟨hB,hh⟩)⟩
    · rename_i hB
      exact ⟨fun h => ⟨h,fun hr => hB ((removed_tag hi hil hd h).mp hr).1⟩,And.left⟩
  · rename_i hk
    constructor
    · intro h
      refine ⟨h,?_⟩
      rintro ⟨i,hi,hil,_,he⟩
      exact rim_hub_disjoint (spare_sound hl hd h) ⟨i,by omega,he⟩
    · exact And.left

theorem clipped_decomposition (l d : Nat) (B : Nat → Prop) [DecidablePred B]
    (hl : 1 ≤ l) (hd : d ≤ 2*l-1) :
    Decomposition (2*l+2) (l+1) (fun a b => GraphEdge l d a b ∧ ¬ Removed l B a b) := by
  refine ⟨clippedRows l d B,?_,?_,?_⟩
  · intro k
    unfold clippedRows
    split
    · split
      · exact clip_simple (by omega : 1 ≤ k.val+1) (by omega) hd
      · exact ⟨by have := row_length_lower (d:=d) (i:=k.val+1) hl; omega,
          row_simple (by omega : 1 ≤ k.val+1) (by omega) hd⟩
    · exact ⟨by change 0 < l+(d-l); omega,spare_simple hl hd⟩
  · intro a b
    constructor
    · rintro ⟨h,hn⟩
      rcases graph_cover hl hd h with ⟨i,hi,hil,he⟩ | he
      · let k : Fin (l+1) := ⟨i-1,by omega⟩
        have hh : k.val+1=i := by dsimp [k]; omega
        have hk : k.val<l := by dsimp [k]; omega
        exact ⟨k,(clippedRows_uses hl hd k).mpr ⟨by simpa only [starRows,hk,if_true,hh] using he,hn⟩⟩
      · let k : Fin (l+1) := ⟨l,by omega⟩
        have hk : ¬ k.val<l := by dsimp [k]; omega
        exact ⟨k,(clippedRows_uses hl hd k).mpr ⟨by simpa only [starRows,hk,if_false] using he,hn⟩⟩
    · rintro ⟨k,h⟩
      obtain ⟨he,hn⟩ := (clippedRows_uses hl hd k).mp h
      refine ⟨?_,hn⟩
      unfold starRows at he
      split at he
      · exact row_sound (by omega : 1 ≤ k.val+1) (by omega) hd he
      · exact Or.inl (spare_sound hl hd he)
  · intro k j a b h h'
    have hk := k.isLt
    have hj := j.isLt
    have he := ((clippedRows_uses hl hd k).mp h).1
    have he' := ((clippedRows_uses hl hd j).mp h').1
    unfold starRows at he he'
    split at he <;> split at he'
    · have heq := row_unique (by omega : 1 ≤ k.val+1) (by omega)
          (by omega : 1 ≤ j.val+1) (by omega) hd he he'
      exact Fin.ext (by omega)
    · exact (row_spare_disjoint (by omega : 1 ≤ k.val+1) (by omega) hd he he').elim
    · exact (row_spare_disjoint (by omega : 1 ≤ j.val+1) (by omega) hd he' he).elim
    · exact Fin.ext (by omega)

theorem clipped_zero_universal {l d a : Nat} {B : Nat → Prop}
    (hl : 1 ≤ l) (hd : 1 ≤ d) (ha : a < 2*l+2) (ha0 : a ≠ 0) :
    GraphEdge l d 0 a ∧ ¬ Removed l B 0 a := by
  refine ⟨?_,?_⟩
  · by_cases h1 : a < 2*l
    · exact Or.inl ⟨by omega,h1,by omega⟩
    · by_cases h2 : a = 2*l
      · exact Or.inr (Or.inl ⟨0,by omega,Or.inr ⟨rfl,h2⟩⟩)
      · have h3 : a = 2*l+1 := by omega
        exact Or.inr (Or.inr ⟨0,Or.inl ⟨by omega,by omega⟩,Or.inr ⟨rfl,h3⟩⟩)
  · rintro ⟨i,hi,hil,_,he⟩
    unfold Pair at he
    omega

#print axioms clipped_decomposition
#print axioms clipped_zero_universal
end E583
