import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Nodup
import Init.Data.List.Range
import Init.Data.List.Perm
import Init.Data.List.Find
import Init.Data.List.Nat.Range

namespace WiderRankAPCount

def before (a s x : Nat) : Nat := if a≤x then (x-a)/s+1 else 0

theorem before_spec {a s x j : Nat} (hs : 0<s) :
    j<before a s x ↔ a+s*j≤x := by
  unfold before
  by_cases h : a≤x
  · rw [if_pos h,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs,Nat.mul_comm j s]
    omega
  · rw [if_neg h]
    omega

def apWindow (a s l h : Nat) : List Nat :=
  List.range' (a+s*before a s l) (before a s h-before a s l) s

theorem apWindow_length (a s l h : Nat) :
    (apWindow a s l h).length=before a s h-before a s l :=
  List.length_range'

theorem apWindow_mem {a s l h p : Nat} (hs : 0<s) (hl : l<p) (hh : p≤h)
    (hP : ∃ j,p=a+s*j) : p∈apWindow a s l h := by
  obtain ⟨j,hj⟩:=hP
  have hleft : before a s l≤j := by
    apply Nat.le_of_not_gt
    intro lt
    have hle := (before_spec hs).mp lt
    omega
  have hright : j<before a s h := by
    apply (before_spec hs).mpr
    omega
  let t:=j-before a s l
  have ht : t<before a s h-before a s l := by dsimp [t];omega
  apply List.mem_range'.mpr
  refine ⟨t,ht,?_⟩
  have he : before a s l+t=j := by dsimp [t];omega
  calc
    p=a+s*j := hj
    _=a+s*(before a s l+t) := by rw [he]
    _=a+s*before a s l+s*t := by rw [Nat.mul_add,Nat.add_assoc]

/-- A verified arithmetic progression supplies an exact upper count of a duplicate-free subset. -/
theorem apWindow_count {ps : List Nat} (hnd : ps.Nodup) {a s l h : Nat}
    (hs : 0<s)
    (hP : ∀ p∈ps,l<p ∧ p≤h ∧ ∃ j,p=a+s*j) :
    ps.length≤before a s h-before a s l := by
  rw [← apWindow_length]
  apply hnd.length_le_of_subset
  intro p hp
  obtain ⟨hl,hh,hJ⟩:=hP p hp
  exact apWindow_mem hs hl hh hJ

#print axioms before_spec
#print axioms apWindow_mem
#print axioms apWindow_count
end WiderRankAPCount

namespace WiderFastWheelPrefix

open WiderRankAPCount

def keep (ps : List Nat) (x : Nat) : Bool := ps.all (fun p => x%p != 0)

def slow (ps : List Nat) (a s lo hi : Nat) : Nat :=
  (apWindow a s lo hi).countP (keep ps)

def forbidden (p a s : Nat) : Option Nat :=
  (List.range p).find? (fun r => (a+s*r)%p == 0)

def fast : List Nat → Nat → Nat → Nat → Nat → Nat
  | [], a,s,lo,hi => before a s hi - before a s lo
  | p::ps, a,s,lo,hi =>
    if p=0 then slow (p::ps) a s lo hi
    else if s%p=0 then
      if a%p=0 then 0 else fast ps a s lo hi
    else if p.gcd s = 1 then
      match forbidden p a s with
      | none => slow (p::ps) a s lo hi
      | some r => fast ps a s lo hi - fast ps (a+s*r) (s*p) lo hi
    else slow (p::ps) a s lo hi

theorem window_iff {a s lo hi x : Nat} (hs : 0 < s) :
    x ∈ apWindow a s lo hi ↔ lo < x ∧ x ≤ hi ∧ ∃ j, x=a+s*j := by
  constructor
  · intro h
    obtain ⟨i,hi',he⟩:=List.mem_range'.mp h
    let j := before a s lo+i
    have hj : x=a+s*j := by
      dsimp [j]
      rw [Nat.mul_add, ← Nat.add_assoc]
      exact he
    have hlo : lo < x := by
      by_contra hn
      have hle : x≤lo := by omega
      rw [hj] at hle
      have c := (before_spec hs).mpr hle
      dsimp [j] at c
      omega
    have hhi : j < before a s hi := by dsimp [j]; omega
    exact ⟨hlo, hj.symm ▸ (before_spec hs).mp hhi, j, hj⟩
  · rintro ⟨hl,hH,hj⟩
    exact apWindow_mem hs hl hH hj

theorem window_nodup (a s lo hi : Nat) (hs : 0 < s) :
    (apWindow a s lo hi).Nodup := List.nodup_range' s hs

private theorem root_class {p a s r j : Nat} (hg : p.gcd s=1)
    (hr : (a+s*r)%p=0) : (a+s*j)%p=0 ↔ j ≡ r [MOD p] := by
  have rr : a+s*r ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hr)
  constructor
  · intro hj
    have jj : a+s*j ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hj)
    exact Nat.ModEq.cancel_left_of_coprime hg (Nat.ModEq.add_left_cancel' a (jj.trans rr.symm))
  · intro h
    have q : a+s*j ≡ a+s*r [MOD p] := (Nat.ModEq.refl a).add (h.mul_left s)
    exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp (q.trans rr))

private theorem class_lift {p a s r k : Nat} :
    a+s*(r+p*k) = (a+s*r)+(s*p)*k := by
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem class_filter_perm {p a s lo hi r : Nat} (hp : 0 < p) (hs : 0 < s)
    (hg : p.gcd s = 1) (hrl : r < p) (hr : (a+s*r)%p=0) :
    List.Perm ((apWindow a s lo hi).filter (fun x => x%p == 0))
      (apWindow (a+s*r) (s*p) lo hi) := by
  have hs' := Nat.mul_pos hs hp
  apply (List.perm_ext_iff_of_nodup ((window_nodup a s lo hi hs).filter _)
    (window_nodup _ _ lo hi hs')).mpr
  intro x
  simp only [List.mem_filter, beq_iff_eq, window_iff hs, window_iff hs']
  constructor
  · rintro ⟨⟨hl,hh,j,hj⟩,hxp⟩
    have c := (root_class (a:=a) (s:=s) (r:=r) (j:=j) hg hr).mp (hj ▸ hxp)
    change j%p = r%p at c
    have c' : j%p = r := c.trans (Nat.mod_eq_of_lt hrl)
    have e : j = r + p * (j/p) := by simpa only [c'] using (Nat.mod_add_div j p).symm
    refine ⟨hl,hh,j/p,?_⟩
    calc
      x = a+s*j := hj
      _ = a+s*(r+p*(j/p)) := congrArg (fun t => a+s*t) e
      _ = (a+s*r)+(s*p)*(j/p) := class_lift
  · rintro ⟨hl,hh,k,hx⟩
    have e : x=a+s*(r+p*k) := hx.trans class_lift.symm
    have cc : r+p*k ≡ r [MOD p] := by
      simpa only [Nat.add_zero] using
        (Nat.ModEq.refl r).add (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right p k))
    have he := (root_class (a:=a) (s:=s) (r:=r) (j:=r+p*k) hg hr).mpr cc
    exact ⟨⟨hl,hh,r+p*k,e⟩,e.symm ▸ he⟩

private theorem split_count {ps : List Nat} {p a s lo hi r : Nat} (hp : 0 < p)
    (hs : 0 < s) (hg : p.gcd s=1) (hrl : r<p) (hr : (a+s*r)%p=0) :
    slow ps a s lo hi - slow ps (a+s*r) (s*p) lo hi =
      slow (p::ps) a s lo hi := by
  have h := List.countP_eq_countP_filter_add (apWindow a s lo hi) (keep ps)
    (fun x => x%p == 0)
  have H₁ := (class_filter_perm (a:=a) (lo:=lo) (hi:=hi) hp hs hg hrl hr).countP_eq (keep ps)
  have H₂ : (((apWindow a s lo hi).filter (fun x => !(x%p == 0))).countP (keep ps)) =
      (apWindow a s lo hi).countP (keep (p::ps)) := by
    rw [List.countP_filter]
    apply List.countP_congr
    intro x hx
    simp [keep, Bool.and_comm]
  unfold slow
  rw [H₁,H₂] at h
  omega

theorem fast_eq_slow (ps : List Nat) (a s lo hi : Nat) (hs : 0 < s) :
    fast ps a s lo hi = slow ps a s lo hi := by
  induction ps generalizing a s with
  | nil =>
    change before a s hi - before a s lo = (apWindow a s lo hi).countP (fun _ => true)
    rw [List.countP_true,apWindow_length]
  | cons p ps ih =>
    rw [fast]
    by_cases hp : p=0
    · rw [if_pos hp]
    rw [if_neg hp]
    by_cases hz : s%p=0
    · rw [if_pos hz]
      have hmod (x : Nat) (hx : x ∈ apWindow a s lo hi) : x%p=a%p := by
        obtain ⟨_,_,j,hj⟩ := (window_iff hs).mp hx
        rw [hj,Nat.add_mod,Nat.mul_mod,hz]
        simp
      by_cases hA : a%p=0
      · rw [if_pos hA]
        have hC : (apWindow a s lo hi).countP (keep (p::ps)) =
            (apWindow a s lo hi).countP (fun _ => false) := by
          apply List.countP_congr
          intro x hx
          simp [keep,hmod x hx,hA]
        simpa [slow] using hC.symm
      · rw [if_neg hA,ih a s hs]
        unfold slow
        apply List.countP_congr
        intro x hx
        simp [keep,hmod x hx,hA]
    · rw [if_neg hz]
      by_cases hg : p.gcd s=1
      · rw [if_pos hg]
        cases H : forbidden p a s with
        | none => rfl
        | some r =>
          have hfind : (List.range p).find? (fun j => (a+s*j)%p==0)=some r := H
          have hbool : ((a+s*r)%p==0) = true :=
            List.find?_some (p:=fun j : Nat => (a+s*j)%p==0) hfind
          have hr : (a+s*r)%p=0 := beq_iff_eq.mp hbool
          have hrl := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hp' := Nat.pos_of_ne_zero hp
          change fast ps a s lo hi - fast ps (a+s*r) (s*p) lo hi = slow (p::ps) a s lo hi
          rw [ih a s hs,ih (a+s*r) (s*p) (Nat.mul_pos hs hp')]
          exact split_count hp' hs hg hrl hr
      · rw [if_neg hg]

def wheelFactors (W : Nat) : List Nat :=
  [2,3,5,7,11,13].filter (fun p => W%p==0)

def count (a s W lo hi : Nat) : Nat :=
  if s=0 then slow (wheelFactors W) a s lo hi else fast (wheelFactors W) a s lo hi

def pool (a s W lo hi : Nat) : List Nat :=
  (apWindow a s lo hi).filter (keep (wheelFactors W))

theorem pool_length (a s W lo hi : Nat) :
    (pool a s W lo hi).length = count a s W lo hi := by
  unfold pool count
  by_cases he : s=0
  · rw [if_pos he]
    exact (List.countP_eq_length_filter (p:=keep (wheelFactors W))).symm
  · rw [if_neg he, fast_eq_slow _ _ _ _ _ (Nat.pos_of_ne_zero he)]
    exact (List.countP_eq_length_filter (p:=keep (wheelFactors W))).symm

theorem pool_mem {a s W lo hi p : Nat} (hs : 0 < s)
    (hW : p.Coprime W) (hl : lo < p) (hh : p ≤ hi) (hAP : ∃ j,p=a+s*j) :
    p ∈ pool a s W lo hi := by
  apply List.mem_filter.mpr
  refine ⟨apWindow_mem hs hl hh hAP, List.all_eq_true.mpr ?_⟩
  intro q hq
  have hqm := List.mem_filter.mp hq
  have hd := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hqm.2)
  have hc := Nat.Coprime.coprime_dvd_right hd hW
  apply bne_iff_ne.mpr
  intro he
  have h1 : q=1 := Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_refl q)
  have hcand : q ∈ ([2,3,5,7,11,13] : List Nat) := hqm.1
  simp [h1] at hcand

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
theorem sampleExact :
    count 1 340 30030 1001 128128 = 179 ∧
    count 169 340 30030 1001 128128 = 179 ∧
    count 1 428 2310 1001 64064 = 60 ∧
    count 1 210 210 1001 16016 = 72 ∧
    count 209 210 210 1001 16016 = 72 ∧
    count 4 9 30 4 120 = 5 := by decide +kernel

#print axioms sampleExact

#print axioms window_iff
#print axioms root_class
#print axioms class_filter_perm
#print axioms split_count
#print axioms fast_eq_slow
#print axioms pool_length
#print axioms pool_mem

end WiderFastWheelPrefix
