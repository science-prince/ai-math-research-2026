import OMAReductions.R_oeis_a369713_R2
import N67Review.Chunk0
import N67Review.Chunk1
import N67Review.Chunk2
import N67Review.Chunk3
import N67Review.Chunk4
import N67Review.Chunk5
import N67Review.Chunk6
import N67Review.Chunk7
import N67Review.Chunk8
import N67Review.Chunk9
import N67Review.Chunk10
import N67Review.Chunk11
import N67Review.Chunk12
import N67Review.Chunk13
import N67Review.Chunk14
import N67Review.Chunk15
import N67Review.Chunk16
import N67Review.Chunk17
import N67Review.Chunk18
import N67Review.Chunk19
import N67Review.Chunk20
import N67Review.Chunk21
import N67Review.Chunk22
import N67Review.Chunk23
import N67Review.Chunk24
import N67Review.Chunk25
import N67Review.Chunk26
import N67Review.Chunk27
import N67Review.Chunk28
import N67Review.Chunk29
import N67Review.Chunk30
import N67Review.Chunk31
import N67Review.Chunk32
import N67Review.Chunk33
import N67Review.Chunk34
import N67Review.Chunk35
import N67Review.Chunk36
import N67Review.Chunk37
import N67Review.Chunk38
import N67Review.Chunk39
import N67Review.Chunk40

-- Credit: @science-prince. R2 reduction by @survexman.
-- Private strict Lean review evidence: the official step-disproof submission gate is not enabled.
namespace N67Sign
theorem rowCertified (i : Nat) (hi : i < 643) : verifyRow i = true := by
  by_cases h0 : i < 16
  · exact List.all_eq_true.mp checked0 i (List.mem_range'_1.mpr (by omega))
  ·
    by_cases h1 : i < 32
    · exact List.all_eq_true.mp checked1 i (List.mem_range'_1.mpr (by omega))
    ·
      by_cases h2 : i < 48
      · exact List.all_eq_true.mp checked2 i (List.mem_range'_1.mpr (by omega))
      ·
        by_cases h3 : i < 64
        · exact List.all_eq_true.mp checked3 i (List.mem_range'_1.mpr (by omega))
        ·
          by_cases h4 : i < 80
          · exact List.all_eq_true.mp checked4 i (List.mem_range'_1.mpr (by omega))
          ·
            by_cases h5 : i < 96
            · exact List.all_eq_true.mp checked5 i (List.mem_range'_1.mpr (by omega))
            ·
              by_cases h6 : i < 112
              · exact List.all_eq_true.mp checked6 i (List.mem_range'_1.mpr (by omega))
              ·
                by_cases h7 : i < 128
                · exact List.all_eq_true.mp checked7 i (List.mem_range'_1.mpr (by omega))
                ·
                  by_cases h8 : i < 144
                  · exact List.all_eq_true.mp checked8 i (List.mem_range'_1.mpr (by omega))
                  ·
                    by_cases h9 : i < 160
                    · exact List.all_eq_true.mp checked9 i (List.mem_range'_1.mpr (by omega))
                    ·
                      by_cases h10 : i < 176
                      · exact List.all_eq_true.mp checked10 i (List.mem_range'_1.mpr (by omega))
                      ·
                        by_cases h11 : i < 192
                        · exact List.all_eq_true.mp checked11 i (List.mem_range'_1.mpr (by omega))
                        ·
                          by_cases h12 : i < 208
                          · exact List.all_eq_true.mp checked12 i (List.mem_range'_1.mpr (by omega))
                          ·
                            by_cases h13 : i < 224
                            · exact List.all_eq_true.mp checked13 i (List.mem_range'_1.mpr (by omega))
                            ·
                              by_cases h14 : i < 240
                              · exact List.all_eq_true.mp checked14 i (List.mem_range'_1.mpr (by omega))
                              ·
                                by_cases h15 : i < 256
                                · exact List.all_eq_true.mp checked15 i (List.mem_range'_1.mpr (by omega))
                                ·
                                  by_cases h16 : i < 272
                                  · exact List.all_eq_true.mp checked16 i (List.mem_range'_1.mpr (by omega))
                                  ·
                                    by_cases h17 : i < 288
                                    · exact List.all_eq_true.mp checked17 i (List.mem_range'_1.mpr (by omega))
                                    ·
                                      by_cases h18 : i < 304
                                      · exact List.all_eq_true.mp checked18 i (List.mem_range'_1.mpr (by omega))
                                      ·
                                        by_cases h19 : i < 320
                                        · exact List.all_eq_true.mp checked19 i (List.mem_range'_1.mpr (by omega))
                                        ·
                                          by_cases h20 : i < 336
                                          · exact List.all_eq_true.mp checked20 i (List.mem_range'_1.mpr (by omega))
                                          ·
                                            by_cases h21 : i < 352
                                            · exact List.all_eq_true.mp checked21 i (List.mem_range'_1.mpr (by omega))
                                            ·
                                              by_cases h22 : i < 368
                                              · exact List.all_eq_true.mp checked22 i (List.mem_range'_1.mpr (by omega))
                                              ·
                                                by_cases h23 : i < 384
                                                · exact List.all_eq_true.mp checked23 i (List.mem_range'_1.mpr (by omega))
                                                ·
                                                  by_cases h24 : i < 400
                                                  · exact List.all_eq_true.mp checked24 i (List.mem_range'_1.mpr (by omega))
                                                  ·
                                                    by_cases h25 : i < 416
                                                    · exact List.all_eq_true.mp checked25 i (List.mem_range'_1.mpr (by omega))
                                                    ·
                                                      by_cases h26 : i < 432
                                                      · exact List.all_eq_true.mp checked26 i (List.mem_range'_1.mpr (by omega))
                                                      ·
                                                        by_cases h27 : i < 448
                                                        · exact List.all_eq_true.mp checked27 i (List.mem_range'_1.mpr (by omega))
                                                        ·
                                                          by_cases h28 : i < 464
                                                          · exact List.all_eq_true.mp checked28 i (List.mem_range'_1.mpr (by omega))
                                                          ·
                                                            by_cases h29 : i < 480
                                                            · exact List.all_eq_true.mp checked29 i (List.mem_range'_1.mpr (by omega))
                                                            ·
                                                              by_cases h30 : i < 496
                                                              · exact List.all_eq_true.mp checked30 i (List.mem_range'_1.mpr (by omega))
                                                              ·
                                                                by_cases h31 : i < 512
                                                                · exact List.all_eq_true.mp checked31 i (List.mem_range'_1.mpr (by omega))
                                                                ·
                                                                  by_cases h32 : i < 528
                                                                  · exact List.all_eq_true.mp checked32 i (List.mem_range'_1.mpr (by omega))
                                                                  ·
                                                                    by_cases h33 : i < 544
                                                                    · exact List.all_eq_true.mp checked33 i (List.mem_range'_1.mpr (by omega))
                                                                    ·
                                                                      by_cases h34 : i < 560
                                                                      · exact List.all_eq_true.mp checked34 i (List.mem_range'_1.mpr (by omega))
                                                                      ·
                                                                        by_cases h35 : i < 576
                                                                        · exact List.all_eq_true.mp checked35 i (List.mem_range'_1.mpr (by omega))
                                                                        ·
                                                                          by_cases h36 : i < 592
                                                                          · exact List.all_eq_true.mp checked36 i (List.mem_range'_1.mpr (by omega))
                                                                          ·
                                                                            by_cases h37 : i < 608
                                                                            · exact List.all_eq_true.mp checked37 i (List.mem_range'_1.mpr (by omega))
                                                                            ·
                                                                              by_cases h38 : i < 624
                                                                              · exact List.all_eq_true.mp checked38 i (List.mem_range'_1.mpr (by omega))
                                                                              ·
                                                                                by_cases h39 : i < 640
                                                                                · exact List.all_eq_true.mp checked39 i (List.mem_range'_1.mpr (by omega))
                                                                                ·
                                                                                  exact List.all_eq_true.mp checked40 i (List.mem_range'_1.mpr (by omega))

end N67Sign

namespace N67Sign

open OMA.S_oeis_a369713 A369713R2Aux
open Classical Finset Multiset

-- General binary-merge characterization of the exact registered Refines.
private def mergeAt (x : Multiset ℕ) (a b : ℕ) : Multiset ℕ :=
  (a*b) ::ₘ ((x.erase a).erase b)

private theorem block_mem {a : ℕ} {bs : Multiset (Multiset ℕ)}
    (ha : a ∈ bs.sum) : ∃ z ∈ bs, a ∈ z := by
  induction bs using Multiset.induction_on with
  | empty => simp at ha
  | cons z rs ih =>
    rw [Multiset.sum_cons, Multiset.mem_add] at ha
    rcases ha with h | h
    · exact ⟨z, by simp, h⟩
    · obtain ⟨w, hw, ha⟩ := ih h
      exact ⟨w, by simp [hw], ha⟩

private theorem card_sum_le_of_small (bs : Multiset (Multiset ℕ))
    (h : ∀ z ∈ bs, z.card ≤ 1) : bs.sum.card ≤ bs.card := by
  induction bs using Multiset.induction_on with
  | empty => simp
  | cons z rs ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have hr := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons]
    omega

private theorem step_of_refines {x y : Multiset ℕ}
    (hy : ∀ a ∈ y, 1 < a) (hne : x ≠ y) (h : Refines x y) :
    ∃ a ∈ x, ∃ b ∈ x.erase a, Refines (mergeAt x a b) y := by
  obtain ⟨bs,hx,hp⟩ := h
  have hnz : ∀ z ∈ bs, z ≠ 0 := by
    intro z hz h0
    have hmem : z.prod ∈ y := by rw [← hp]; exact Multiset.mem_map_of_mem _ hz
    have hh := hy _ hmem
    simp [h0] at hh
  obtain ⟨hle, heq⟩ := blocks_aux bs hnz
  have hlt : bs.card < bs.sum.card := lt_of_le_of_ne hle (fun hh => hne
    (by rw [← hx, ← hp]; exact (heq hh.symm).symm))
  have hex : ∃ z ∈ bs, 1 < z.card := by
    by_contra! hsmall
    have hh := card_sum_le_of_small bs hsmall
    omega
  obtain ⟨z,hz,hzbig⟩ := hex
  have hzne : z ≠ 0 := by intro h0; simp [h0] at hzbig
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hzne
  have hrestne : z.erase a ≠ 0 := by
    intro h0
    have hh := Multiset.card_erase_add_one ha
    simp [h0] at hh
    omega
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero hrestne
  let q := (z.erase a).erase b
  let rest := bs.erase z
  have hbs : z ::ₘ rest = bs := Multiset.cons_erase hz
  have hze : z = a ::ₘ b ::ₘ q := by
    dsimp only [q]
    rw [Multiset.cons_erase hb, Multiset.cons_erase ha]
  have hxe : x = a ::ₘ b ::ₘ (q + rest.sum) := by
    rw [← hx, ← hbs, Multiset.sum_cons, hze, Multiset.cons_add, Multiset.cons_add]
  have hax : a ∈ x := by rw [hxe]; simp
  have hbx : b ∈ x.erase a := by rw [hxe, Multiset.erase_cons_head]; simp
  refine ⟨a,hax,b,hbx,((a*b) ::ₘ q) ::ₘ rest, ?_, ?_⟩
  · simp [mergeAt, hxe, Multiset.cons_add]
  · rw [← hp, ← hbs, Multiset.map_cons, Multiset.map_cons, hze]
    simp [mul_assoc]

private theorem lift_refines {x y : Multiset ℕ} {a b : ℕ}
    (ha : a ∈ x) (hb : b ∈ x.erase a) (h : Refines (mergeAt x a b) y) :
    Refines x y := by
  obtain ⟨bs,hs,hp⟩ := h
  have hab : a*b ∈ bs.sum := by rw [hs, mergeAt]; simp
  obtain ⟨z,hz,haz⟩ := block_mem hab
  let q := z.erase (a*b)
  let rest := bs.erase z
  have hbs : z ::ₘ rest = bs := Multiset.cons_erase hz
  have hze : z = (a*b) ::ₘ q := (Multiset.cons_erase haz).symm
  have hq : q + rest.sum = (x.erase a).erase b := by
    have hh := hs
    rw [← hbs, Multiset.sum_cons, hze, Multiset.cons_add, mergeAt] at hh
    exact (Multiset.cons_inj_right (a*b)).mp hh
  have hxe : a ::ₘ b ::ₘ (x.erase a).erase b = x := by
    rw [Multiset.cons_erase hb, Multiset.cons_erase ha]
  refine ⟨(a ::ₘ b ::ₘ q) ::ₘ rest, ?_, ?_⟩
  · simp [Multiset.cons_add,hq,hxe]
  · rw [← hp, ← hbs, Multiset.map_cons, Multiset.map_cons, hze]
    simp [mul_assoc]

private theorem refine_self (x : Multiset ℕ) : Refines x x := by
  refine ⟨x.map (fun a => ({a} : Multiset ℕ)), ?_, ?_⟩
  · induction x using Multiset.induction_on with
    | empty => simp
    | cons a xs ih => simp [ih]
  · induction x using Multiset.induction_on with
    | empty => simp
    | cons a xs ih => simp [ih]

private theorem pair_merge_mem (l : List ℕ) (y : Multiset ℕ) :
    (∃ z ∈ pairMerges l, (z : Multiset ℕ) = y) ↔
      ∃ a ∈ (l : Multiset ℕ), ∃ b ∈ (l : Multiset ℕ).erase a,
        y = mergeAt (l : Multiset ℕ) a b := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    refine ⟨a, by simpa using ha, b, ?_, ?_⟩
    · simpa only [Multiset.coe_erase, Multiset.mem_coe] using hb
    · simp [mergeAt]
  · rintro ⟨a,ha,b,hb,rfl⟩
    have ha' : a ∈ l := Multiset.mem_coe.mp ha
    have hb' : b ∈ l.erase a := by simpa only [Multiset.coe_erase, Multiset.mem_coe] using hb
    refine ⟨(a*b) :: ((l.erase a).erase b), List.mem_flatMap.mpr
      ⟨a,ha',List.mem_map.mpr ⟨b,hb',rfl⟩⟩, ?_⟩
    simp [mergeAt]

private theorem sameBags_spec (l r : List (List ℕ)) :
    sameBags l r = true ↔
      (∀ x ∈ l, ∃ y ∈ r, (x : Multiset ℕ) = y) ∧
      (∀ x ∈ r, ∃ y ∈ l, (x : Multiset ℕ) = y) := by
  simp [sameBags, List.isPerm_iff, Multiset.coe_eq_coe]

private theorem mask_spec (js : List Nat) (i : Nat) :
    (ms js).testBit i = true ↔ ∃ j ∈ js, i = j ∨ (row j).u.testBit i = true := by
  induction js with
  | nil => simp [ms]
  | cons j js ih =>
    simp only [ms, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true_iff,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · intro h
      rcases h with (h | h) | ⟨k,hk,h⟩
      · exact ⟨j, Or.inl rfl, Or.inl h.symm⟩
      · exact ⟨j, Or.inl rfl, Or.inr h⟩
      · exact ⟨k, Or.inr hk, h⟩
    · intro h
      obtain ⟨k,hk,hk'⟩ := h
      rcases hk with rfl | hk
      · rcases hk' with he | hb
        · exact Or.inl (Or.inl he.symm)
        · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨k,hk,hk'⟩

-- A simple direct factorization membership proof; adapted from the existing R1/R3 helpers.
private theorem factor_mem {n : ℕ} {x : Multiset ℕ} (hn : 0 < n)
    (hp : x.prod = n) (hpos : ∀ a ∈ x, 2 ≤ a)
    (hcard : x.card < n+1) : x ∈ factorizations n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ?_, hp⟩
  let t : Sym ℕ x.card := ⟨x,rfl⟩
  refine ⟨x.card,Finset.mem_range.mpr hcard,Finset.mem_image.mpr ⟨t,?_,rfl⟩⟩
  apply Finset.mem_sym_iff.mpr
  intro a ha
  have hdvd : a ∣ n := hp ▸ Multiset.dvd_prod ha
  exact Finset.mem_Icc.mpr ⟨hpos a ha,Nat.le_of_dvd hn hdvd⟩

end N67Sign

namespace N67Sign
open OMA.S_oeis_a369713 A369713R2Aux
open scoped BigOperators
open Classical Finset Multiset

private def part (i : Nat) : Multiset ℕ := (row i).p
private def kids (i : Nat) : List Nat := (row i).c
private def bits (i : Nat) : Nat := (row i).u
private def val (i : Nat) : ℤ := (row i).v
private def upperIdx (i : Nat) : Finset Nat := (Finset.range i).filter (fun j => (bits i).testBit j)

private theorem rowFacts (i : Nat) (hi : i < 643) :
    (row i).p.prod = 16777216 ∧ (∀ a ∈ (row i).p, 2 ≤ a) ∧
    (row i).p.Pairwise (· ≤ ·) ∧ (∀ j ∈ kids i, j < i) ∧
    sameBags (pairMerges (row i).p) ((kids i).map (fun j => (row j).p)) = true ∧
    bits i = ms (kids i) ∧
    val i = (if (row i).p.length == 1 then 1 else
      -((List.range i).filter (fun j => (bits i).testBit j) |>.map (fun j => (row j).v)).sum) ∧
    (if i < 642 then decide (partKey (row i).p < partKey (row (i+1)).p) else true) = true := by
  have h := rowCertified i hi
  simpa only [verifyRow, kids, bits, val, Bool.and_eq_true_iff, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq, and_assoc] using h


private theorem row_val_pos (i : Nat) (hi : i < 643) :
    ∀ a ∈ part i, 2 ≤ a := by
  intro a ha
  exact (rowFacts i hi).2.1 a (Multiset.mem_coe.mp ha)

private theorem card_le_prod (s : Multiset ℕ) (hs : ∀ a ∈ s, 1 < a) :
    s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (by simp)
    have hs' : ∀ b ∈ s, 1 < b := fun b hb => hs b (by simp [hb])
    have hc := ih hs'
    have hpos : 0 < s.prod := Multiset.prod_pos (fun b hb => lt_trans Nat.zero_lt_one (hs' b hb))
    rw [Multiset.card_cons,Multiset.prod_cons]
    nlinarith

private theorem part_mem (i : Nat) (hi : i < 643) :
    part i ∈ factorizations 16777216 := by
  have hp : (part i).prod = 16777216 := by
    simpa [part] using (rowFacts i hi).1
  have hpos := row_val_pos i hi
  have hc := card_le_prod (part i) (fun a ha => hpos a ha)
  rw [hp] at hc
  exact factor_mem (by decide) hp hpos (by omega)

private theorem key_step (i : Nat) (hi : i < 642) :
    partKey (row i).p < partKey (row (i+1)).p := by
  have hh := (rowFacts i (by omega)).2.2.2.2.2.2.2
  simpa [hi] using hh

private theorem key_strict {i j : Nat} (hij : i < j) (hj : j < 643) :
    partKey (row i).p < partKey (row j).p := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i
      exact key_step j (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (key_step j (by omega))

private theorem unique_parts {i j : Nat} (hi : i < 643) (hj : j < 643)
    (h : part i = part j) : i = j := by
  have heq : (row i).p = (row j).p :=
    List.Perm.eq_of_pairwise' (rowFacts i hi).2.2.1 (rowFacts j hj).2.2.1
      (Multiset.coe_eq_coe.mp h)
  by_contra he
  by_cases hij : i < j
  · have hh := key_strict hij hj
    rw [heq] at hh
    exact (lt_irrefl _) hh
  · have hh := key_strict (i:=j) (j:=i) (by omega) hi
    rw [heq] at hh
    exact (lt_irrefl _) hh

private theorem kid_lt (i : Nat) (hi : i < 643) {j : Nat} (hj : j ∈ kids i) :
    j < i := (rowFacts i hi).2.2.2.1 j hj

private theorem kid_spec (i : Nat) (hi : i < 643) (y : Multiset ℕ) :
    (∃ j ∈ kids i, part j = y) ↔
      ∃ a ∈ part i, ∃ b ∈ (part i).erase a, y = mergeAt (part i) a b := by
  have h := (sameBags_spec _ _).mp (rowFacts i hi).2.2.2.2.1
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨z,hz,he⟩ := h.2 (row j).p
      (List.mem_map.mpr ⟨j,hj,rfl⟩)
    exact (pair_merge_mem (row i).p (part j)).mp ⟨z,hz,he.symm⟩
  · intro hy
    obtain ⟨z,hz,he⟩ := (pair_merge_mem (row i).p y).mpr hy
    obtain ⟨p,hp,hzp⟩ := h.1 z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact ⟨j,hj,hzp.symm.trans he⟩

private theorem refine_by_kid (i : Nat) (hi : i < 643) {y : Multiset ℕ}
    (hy : y ∈ factorizations 16777216) :
    Refines (part i) y ↔ y = part i ∨ ∃ j ∈ kids i, Refines (part j) y := by
  constructor
  · intro hr
    by_cases he : y = part i
    · exact Or.inl he
    · obtain ⟨a,ha,b,hb,hm⟩ := step_of_refines (mem_fact_ge_two hy) (Ne.symm he) hr
      obtain ⟨j,hj,heq⟩ := (kid_spec i hi _).mpr ⟨a,ha,b,hb,rfl⟩
      exact Or.inr ⟨j,hj,heq.symm ▸ hm⟩
  · rintro (rfl | ⟨j,hj,hjR⟩)
    · exact refine_self _
    · obtain ⟨a,ha,b,hb,he⟩ := (kid_spec i hi (part j)).mp ⟨j,hj,rfl⟩
      rw [he] at hjR
      exact lift_refines ha hb hjR

private theorem bit_of_kids (i : Nat) (hi : i < 643) (j : Nat) :
    (bits i).testBit j = true ↔ ∃ k ∈ kids i, j = k ∨ (bits k).testBit j = true := by
  rw [(rowFacts i hi).2.2.2.2.2.1]
  exact mask_spec (kids i) j

private theorem bit_below (i : Nat) (hi : i < 643) {j : Nat}
    (hb : (bits i).testBit j = true) : j < i := by
  induction i using Nat.strong_induction_on with
  | h i IH =>
    obtain ⟨k,hk,hh⟩ := (bit_of_kids i hi j).mp hb
    have hki := kid_lt i hi hk
    rcases hh with rfl | hh
    · exact hki
    · exact lt_trans (IH k hki (lt_trans hki hi) hh) hki

private theorem upper_correct (i : Nat) (hi : i < 643) :
    ∀ y ∈ factorizations 16777216, Refines (part i) y ↔
      y = part i ∨ ∃ j < i, (bits i).testBit j = true ∧ y = part j := by
  induction i using Nat.strong_induction_on with
  | h i IH =>
    intro y hy
    rw [refine_by_kid i hi hy]
    constructor
    · rintro (he | ⟨k,hk,hr⟩)
      · exact Or.inl he
      · have hki := kid_lt i hi hk
        rcases (IH k hki (lt_trans hki hi) y hy).mp hr with he | ⟨j,hjk,hbit,he⟩
        · exact Or.inr ⟨k,hki,(bit_of_kids i hi k).mpr ⟨k,hk,Or.inl rfl⟩,he⟩
        · exact Or.inr ⟨j,lt_trans hjk hki,(bit_of_kids i hi j).mpr ⟨k,hk,Or.inr hbit⟩,he⟩
    · rintro (he | ⟨j,hji,hbit,he⟩)
      · exact Or.inl he
      · obtain ⟨k,hk,hh⟩ := (bit_of_kids i hi j).mp hbit
        have hki := kid_lt i hi hk
        rcases hh with rfl | hbitk
        · exact Or.inr ⟨k,hk,(IH k hki (lt_trans hki hi) y hy).mpr (Or.inl he)⟩
        · have hrv : Refines (part k) y := by
            -- A bit present in child is below that child, by the separate mask bound lemma.
            exact (IH k hki (lt_trans hki hi) y hy).mpr
              (Or.inr ⟨j,bit_below k (lt_trans hki hi) hbitk,hbitk,he⟩)
          exact Or.inr ⟨k,hk,hrv⟩

private theorem strictUp_image (i : Nat) (hi : i < 643) :
    (factorizations 16777216).filter (fun y => part i ≠ y ∧ Refines (part i) y) =
      (upperIdx i).image part := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_image, upperIdx, Finset.mem_range]
  constructor
  · rintro ⟨hy,hne,hr⟩
    rcases (upper_correct i hi y hy).mp hr with he | ⟨j,hji,hb,he⟩
    · exact (hne he.symm).elim
    · exact ⟨j,⟨hji,hb⟩,he.symm⟩
  · rintro ⟨j,⟨hji,hb⟩,rfl⟩
    have hj : j < 643 := lt_trans hji hi
    refine ⟨part_mem j hj, ?_, (upper_correct i hi _ (part_mem j hj)).mpr
      (Or.inr ⟨j,hji,hb,rfl⟩)⟩
    intro he
    exact (Nat.ne_of_lt hji) (unique_parts hi hj he).symm

private theorem list_sum_upper (i : Nat) :
    (∑ j ∈ upperIdx i, val j) =
      ((List.range i).filter (fun j => (bits i).testBit j) |>.map val).sum := by
  let l := (List.range i).filter (fun j => (bits i).testBit j)
  have hn : l.Nodup := List.Nodup.filter _ List.nodup_range
  have hfin : l.toFinset = upperIdx i := by
    ext j; simp [l, upperIdx, List.mem_range]
  rw [← hfin, List.sum_toFinset _ hn]

private theorem certificate_mu {mu : Multiset ℕ → ℤ}
    (hm : FollowsMoebius 16777216 mu) (i : Nat) (hi : i < 643) : mu (part i) = val i := by
  induction i using Nat.strong_induction_on with
  | h i IH =>
    have hval := (rowFacts i hi).2.2.2.2.2.2.1
    by_cases hlen : (row i).p.length = 1
    · obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
      have hprod := (rowFacts i hi).1
      have heq : x = 16777216 := by simpa [hx] using hprod
      have htop : part i = {16777216} := by simp [part,hx,heq]
      rw [htop]
      have hm1 := hm.1
      change mu ({16777216} : Multiset ℕ) = 1 at hm1
      rw [hm1]
      simpa [hlen] using hval.symm
    · have hne : part i ≠ {16777216} := by
        intro he
        apply hlen
        simpa [part] using congrArg Multiset.card he
      have hre := hm.2 (part i) (part_mem i hi) hne
      have hs : (∑ y ∈ (factorizations 16777216).filter
          (fun y => part i ≠ y ∧ Refines (part i) y), mu y) =
          ∑ j ∈ upperIdx i, mu (part j) := by
        rw [strictUp_image i hi, Finset.sum_image]
        intro a ha b hb he
        have ha' : a < i := (Finset.mem_filter.mp ha).1 |> Finset.mem_range.mp
        have hb' : b < i := (Finset.mem_filter.mp hb).1 |> Finset.mem_range.mp
        exact unique_parts (lt_trans ha' hi) (lt_trans hb' hi) he
      rw [hre, hs]
      have hc : (∑ j ∈ upperIdx i, mu (part j)) = ∑ j ∈ upperIdx i, val j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        exact IH j hj' (lt_trans hj' hi)
      rw [hc, list_sum_upper]
      simpa [hlen] using hval.symm

end N67Sign

theorem OMA.disproof : ¬ (OMA.R_oeis_a369713_R2.H1) := by
  intro h
  obtain ⟨mu,hm⟩ := A369713R2Aux.exists_follows 16777216
  have hn : 1 < (16777216 : ℕ) := by decide
  have hv := N67Sign.certificate_mu hm 642 (by decide)
  have hμ : mu (N67Sign.part 642) = 2 := by
    -- The last certified row has value 2.
    exact hv.trans (by decide)
  have hcard : (N67Sign.part 642).card = 12 := by decide
  have hh := h 16777216 hn mu hm (N67Sign.part 642) (N67Sign.part_mem 642 (by decide))
  rw [hcard,hμ] at hh
  norm_num at hh
