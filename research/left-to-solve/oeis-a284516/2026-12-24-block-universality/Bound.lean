import Greedy
import Routes
set_option autoImplicit false

namespace RepeatFamily
open RepeatGreedy RepeatRoutes

def padValue (stem : List Nat) (bits : List Bool) : Nat := dec (stem++pad bits)

def candidates (stem : List Nat) (r : Nat) : List Nat := (codes r).map (padValue stem)

theorem word_digits (stem : List Nat) (bits : List Bool) (h : ∀ d ∈ stem, d<10) :
    ∀ d ∈ stem++pad bits, d<10 := by
  intro d hd
  rcases List.mem_append.mp hd with hs | hp
  · exact h d hs
  · exact pad_digits bits d hp

theorem code_value_inj {stem : List Nat} {b c : List Bool}
    (len : b.length=c.length) (h : ∀ d ∈ stem, d<10)
    (eq : padValue stem b=padValue stem c) : b=c := by
  have len2 : (stem++pad b).length = (stem++pad c).length := by
    simp [pad_length,len]
  have e := fixed_width len2 (word_digits stem b h) (word_digits stem c h) eq
  have hcut := congrArg (List.drop stem.length) e
  simpa only [List.drop_append_length] using pad_inj (by simpa only [List.drop_append_length] using hcut)

theorem candidate_count (stem : List Nat) (r : Nat) :
    (candidates stem r).length = 2^r := by simp [candidates,codes_count]

theorem candidate_nodup (stem : List Nat) (r : Nat)
    (h : ∀ d ∈ stem, d<10) : (candidates stem r).Nodup := by
  unfold candidates
  have map_if {xs : List (List Bool)} (nn : xs.Nodup)
      (hm : ∀ a ∈ xs, ∀ b ∈ xs, padValue stem a = padValue stem b → a=b) :
      (xs.map (padValue stem)).Nodup := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.nodup_cons] at nn
      simp only [List.map, List.nodup_cons]
      constructor
      · intro hx
        obtain ⟨z,hz,e⟩ := List.mem_map.mp hx
        have he := hm z (List.mem_cons_of_mem a hz) a (by simp) e
        exact nn.1 (he ▸ hz)
      · apply ih nn.2
        intro b hb c hc eq
        exact hm b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) eq
  apply map_if (codes_distinct r)
  intro a ha b hb e
  exact code_value_inj ((codes_lengths r a ha).trans (codes_lengths r b hb).symm) h e

theorem candidates_scoped {q a b : Frame} {front approach w back : List Nat}
    {first L : Nat} (r : Nat)
    (firstPos : 0<first)
    (hin : run q (first::front) = some reset)
    (ha : run reset approach = some a)
    (hw : run a w = some b)
    (hb : run b back = some reset)
    (len1 : (first::front).length ≤ 26) (len2 : approach.length ≤ 23)
    (len3 : back.length ≤ 25)
    (hd : ∀ d ∈ (first::front) ++ approach ++ w ++ back, d<10)
    (hL : w.length+74+7*r ≤ L) :
    let stem := (first::front) ++ approach ++ w ++ back
    let c := candidates stem r
    c.Nodup ∧ c.length=2^r ∧
    ∀ x ∈ c, 0<x ∧ x<10^L ∧ ∃ l t, x=dec (l++w++t) ∧ run q (l++w++t)=some reset := by
  intro stem c
  have cc : c=candidates stem r := rfl
  refine ⟨candidate_nodup stem r hd, candidate_count stem r, ?_⟩
  intro x mem
  change x ∈ (codes r).map (padValue stem) at mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.1 mem
  have len := codes_lengths r p hp
  have ⟨hr,hbnd⟩ := bounded_route p hin ha hw hb len1 len2 len3
  have hstem : stem ++ pad p = (first::front) ++ approach ++ w ++ back ++ pad p := rfl
  have hbig : (stem ++ pad p).length ≤ L := by rw [hstem]; omega
  subst x
  refine ⟨dec_pos firstPos, dec_bound _ hbig (word_digits stem p hd), ?_⟩
  refine ⟨(first::front)++approach, back++pad p, ?_, ?_⟩
  · simp [padValue,stem,List.append_assoc]
  · simpa [List.append_assoc] using hr

theorem greedy_from_candidates {test : Nat → Bool} {feasible : Nat → Nat → Prop}
    {seen : List Nat} {B k : Nat} (hb : 0<B)
    (hn : seen.Nodup) (len : B ≤ seen.length) (hp : ∀ x ∈ seen, 0<x)
    (least : ∀ i (hi : i < seen.length) x, feasible i x → x ∉ seen.take i → seen[i] ≤ x)
    (supply : ∀ i, i < seen.length → ∃ c : List Nat, c.Nodup ∧ k ≤ c.length ∧
      ∀ x ∈ c, test x ∧ feasible i x ∧ x<B) :
    k ≤ (seen.filter test).length := by
  apply greedy_hits hb hn len hp
  intro i hi h
  obtain ⟨c, cn, ck, ch⟩ := supply i hi
  obtain ⟨x,hx,unusedX⟩ := unused (seen:=seen.take i) cn (fun z hz => (ch z hz).1) (by omega)
  have hlt := least i hi x (ch x hx).2.1 unusedX
  exact Nat.lt_of_le_of_lt hlt (ch x hx).2.2

end RepeatFamily
#print axioms RepeatFamily.word_digits
#print axioms RepeatFamily.code_value_inj
#print axioms RepeatFamily.candidate_count
#print axioms RepeatFamily.candidate_nodup
#print axioms RepeatFamily.candidates_scoped
#print axioms RepeatFamily.greedy_from_candidates
