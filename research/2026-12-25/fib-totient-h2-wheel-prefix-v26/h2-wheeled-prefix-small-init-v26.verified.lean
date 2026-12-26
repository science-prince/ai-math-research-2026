import Init.Data.Nat.Lcm
import Init.Data.Nat.Coprime
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Data.List.Range
import Init.Data.List.Lemmas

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

namespace WiderWheeledAP

def period (s W : Nat) : Nat := W / s.gcd W

theorem period_pos {s W : Nat} (hW : 0 < W) : 0 < period s W :=
  Nat.div_pos (Nat.gcd_le_right s hW) (Nat.gcd_pos_of_pos_right s hW)

theorem step_dvd (s W : Nat) : W ∣ s * period s W := by
  unfold period
  rw [← Nat.mul_div_assoc s (Nat.gcd_dvd_right s W), ← Nat.lcm_eq_mul_div]
  exact Nat.dvd_lcm_right s W

def residues (a s W : Nat) : List Nat :=
  (List.range (period s W)).filter (fun j => (a+s*j).gcd W == 1)

def window (a s W low high : Nat) : List Nat :=
  (residues a s W).flatMap (fun j =>
    WiderRankAPCount.apWindow (a+s*j) (s*period s W) low high)

def count (a s W low high : Nat) : Nat :=
  ((residues a s W).map (fun j =>
    WiderRankAPCount.before (a+s*j) (s*period s W) high -
    WiderRankAPCount.before (a+s*j) (s*period s W) low)).sum

theorem window_length (a s W low high : Nat) :
    (window a s W low high).length = count a s W low high := by
  simp only [window,count,List.length_flatMap,WiderRankAPCount.apWindow_length]

theorem mem_window {a s W lo hi p : Nat} (hs : 0 < s) (hW : 0 < W)
    (hel : p.Coprime W) (hl : lo < p) (hh : p ≤ hi)
    (hAP : ∃ j, p=a+s*j) :
    p ∈ window a s W lo hi := by
  rcases hAP with ⟨j,hj⟩
  let T := period s W
  let i := j % T
  let k := j / T
  have hT : 0 < T := period_pos (s:=s) hW
  have hy : p = (a+s*i)+(s*T)*k := by
    calc
      _ = a+s*j := hj
      _ = a+s*(i+T*k) := congrArg (fun n=>a+s*n) (Nat.mod_add_div j T).symm
      _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  have hd : W ∣ (s*T)*k := Nat.dvd_trans (step_dvd s W) (Nat.dvd_mul_right (s*T) k)
  have hg : p.gcd W = (a+s*i).gcd W := by
    rw [hy]
    exact Nat.gcd_add_right_left_of_dvd _ hd
  have hi : i ∈ residues a s W := List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.mod_lt _ hT),beq_iff_eq.mpr (hg.symm.trans hel)⟩
  exact List.mem_flatMap.mpr
    ⟨i,hi,WiderRankAPCount.apWindow_mem (Nat.mul_pos hs hT) hl hh ⟨k,hy⟩⟩

theorem sample_r103_w30 :
    count 1 206 30 1001 32032 + count 205 206 30 1001 32032 = 161 := by decide +kernel

#print axioms period_pos
#print axioms step_dvd
#print axioms window_length
#print axioms mem_window
#print axioms sample_r103_w30

end WiderWheeledAP
