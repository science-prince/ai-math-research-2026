import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Lemmas

namespace WiderRankTailCore

def eulerNumer (ps : List Nat) : Nat := (ps.map (fun p=>p-1)).prod
def mass (w : Nat→Nat) (ps : List Nat) : Nat := (ps.map w).sum

theorem weightedEuler (w : Nat→Nat) (Q : Nat) (ps : List Nat)
    (h : ∀ p∈ps,0<p ∧ Q≤w p*p) :
    Q*ps.prod ≤ Q*eulerNumer ps + mass w ps * ps.prod := by
  induction ps with
  | nil => simp [eulerNumer,mass]
  | cons p s ih =>
    have hp := h p List.mem_cons_self
    have g := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    let P:=s.prod
    let T:=eulerNumer s
    let W:=mass w s
    change Q*(p*P) ≤ Q*((p-1)*T)+(w p+W)*(p*P)
    have left : (p-1)*(Q*P) ≤ (p-1)*(Q*T+W*P) := Nat.mul_le_mul_left _ g
    have rem : Q*P ≤ w p*(p*P) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hp.2
    have right : (p-1)*(W*P) ≤ W*(p*P) := by
      rw [← Nat.mul_assoc,Nat.mul_comm (p-1) W,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    calc
      Q*(p*P) = (p-1)*(Q*P)+Q*P := by
        have ep : (p-1).succ=p := by omega
        rw [← Nat.succ_mul,ep]
        ac_rfl
      _ ≤ (p-1)*(Q*T+W*P)+Q*P := Nat.add_le_add_right left _
      _ = Q*((p-1)*T)+(p-1)*(W*P)+Q*P := by rw [Nat.mul_add];ac_rfl
      _ ≤ Q*((p-1)*T)+W*(p*P)+w p*(p*P) :=
        Nat.add_le_add (Nat.add_le_add_left right _) rem
      _ = Q*((p-1)*T)+(w p+W)*(p*P) := by rw [Nat.add_mul];ac_rfl

def lowCount (ps : List Nat) (m : Nat) : Nat :=
  (ps.filter (fun p=>decide (p≤m))).length

def charge (p : Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (m,w)::t => (if p≤m then w else 0) + charge p t

def bill (ps : List Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (m,w)::t => w*lowCount ps m + bill ps t

def lowerBill (C : Nat→Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (m,w)::t => w*C m + lowerBill C t

theorem sum_add (ps : List Nat) (f g : Nat→Nat) :
    mass (fun p=>f p+g p) ps = mass f ps + mass g ps := by
  induction ps with
  | nil => rfl
  | cons a s ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    rw [ih]
    ac_rfl

theorem mass_constant (ps : List Nat) (b : Nat) :
    mass (fun _=>b) ps = b*ps.length := by
  induction ps with
  | nil => simp [mass]
  | cons a s ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *
    rw [ih,Nat.mul_succ,Nat.add_comm]

theorem mass_threshold (ps : List Nat) (m w : Nat) :
    mass (fun p=>if p≤m then w else 0) ps = w*lowCount ps m := by
  induction ps with
  | nil => simp [mass,lowCount]
  | cons a s ih =>
    by_cases ha : a≤m
    · simp [mass,lowCount,ha,Nat.mul_succ] at *
      rw [ih,Nat.add_comm]
    · simpa [mass,lowCount,ha] using ih

theorem mass_charge (bs : List (Nat×Nat)) (ps : List Nat) :
    mass (fun p=>charge p bs) ps = bill ps bs := by
  induction bs with
  | nil => simpa [charge,bill] using (mass_constant ps 0)
  | cons a t ih =>
    obtain ⟨m,w⟩:=a
    change mass (fun p=>(if p≤m then w else 0)+charge p t) ps =
      w*lowCount ps m+bill ps t
    rw [sum_add,mass_threshold,ih]

theorem bill_le {bs : List (Nat×Nat)} (C : Nat→Nat) (ps : List Nat)
    (h : ∀ m∈bs.map Prod.fst,lowCount ps m≤C m) :
    bill ps bs ≤ lowerBill C bs := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    obtain ⟨m,w⟩:=a
    have hm := h m (List.mem_map.mpr ⟨(m,w),List.mem_cons_self,rfl⟩)
    have ht : ∀ k∈t.map Prod.fst,lowCount ps k≤C k := by
      intro k hk
      exact h k (List.mem_cons_of_mem _ hk)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hm) (ih ht)

def dyadicBins (b : Nat) : Nat → List (Nat×Nat)
  | 0 => []
  | k+1 => (b+b,2^k) :: dyadicBins (b+b) k

def dyadicWeight (b k p : Nat) : Nat := 1+charge p (dyadicBins b k)

/-- All bins contribute at a boundary point no larger than the first cutoff. -/
theorem dyadicWeight_full (k b p : Nat) (hp : p≤b) : dyadicWeight b k p=2^k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have hb : p≤b+b := Nat.le_trans hp (Nat.le_add_right _ _)
    have H := ih (b+b) hb
    have e : dyadicWeight b (k+1) p = 2^k+dyadicWeight (b+b) k p := by
      simp only [dyadicWeight,dyadicBins,charge,if_pos hb]
      ac_rfl
    rw [e,H,Nat.pow_succ,Nat.mul_two]

/-- Positive p in the tail carries an integer charge of at least Q/p, without any division. -/
theorem dyadicWeight_covers (k b p : Nat) (hp : b≤p) :
    b*2^k ≤ dyadicWeight b k p*p := by
  induction k generalizing b with
  | zero => simpa [dyadicWeight,dyadicBins,charge] using hp
  | succ k ih =>
    by_cases h : p≤b+b
    · have he : dyadicWeight b (k+1) p = 2^(k+1) := by
        have H := dyadicWeight_full k (b+b) p h
        have e : dyadicWeight b (k+1) p = 2^k+dyadicWeight (b+b) k p := by
          simp only [dyadicWeight,dyadicBins,charge,if_pos h]
          ac_rfl
        rw [e,H,Nat.pow_succ,Nat.mul_two]
      rw [he,Nat.mul_comm b]
      exact Nat.mul_le_mul_left _ hp
    · have he : dyadicWeight b (k+1) p = dyadicWeight (b+b) k p := by
        simp [dyadicWeight,dyadicBins,charge,h]
      have hb : b*2^(k+1)=(b+b)*2^k := by rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,Nat.mul_add]
      rw [he,hb]
      exact ih (b+b) (Nat.le_of_lt (Nat.lt_of_not_ge h))

theorem dyadicEuler (k b c : Nat) (ps : List Nat) (C : Nat→Nat)
    (hp : ∀ p∈ps,0<p ∧ b≤p)
    (hc : ps.length≤c)
    (hB : ∀ m∈(dyadicBins b k).map Prod.fst,lowCount ps m≤C m) :
    (b*2^k)*ps.prod ≤ (b*2^k)*eulerNumer ps +
      (c+lowerBill C (dyadicBins b k))*ps.prod := by
  have S := weightedEuler (dyadicWeight b k) (b*2^k) ps
    (fun p hpm => ⟨(hp p hpm).1,dyadicWeight_covers k b p (hp p hpm).2⟩)
  have hwt : mass (dyadicWeight b k) ps ≤ c+lowerBill C (dyadicBins b k) := by
    unfold dyadicWeight
    rw [sum_add,mass_constant,mass_charge,Nat.one_mul]
    exact Nat.add_le_add hc (bill_le C ps hB)
  exact Nat.le_trans S (Nat.add_le_add_left (Nat.mul_le_mul_right _ hwt) _)

#print axioms weightedEuler
#print axioms mass_threshold
#print axioms mass_charge
#print axioms bill_le
#print axioms dyadicWeight_full
#print axioms dyadicWeight_covers
#print axioms dyadicEuler
end WiderRankTailCore



namespace WiderRankTailCore

def ceilCharge (M j : Nat) : Nat := (M+j-1)/j

theorem ceilCharge_sound (M j : Nat) (hj : 0<j) : M≤ceilCharge M j*j := by
  have hmod := Nat.mod_lt (M+j-1) hj
  have hadd := Nat.mod_add_div (M+j-1) j
  unfold ceilCharge
  rw [Nat.mul_comm ((M+j-1)/j)]
  omega

theorem exactPaperTables :
    ((List.range 43).map (fun i => ceilCharge 1000000 (i+1))).sum = 4350018 ∧
    ceilCharge 1000000 44 = 22728 ∧
    2*((List.range 118).map (fun i => ceilCharge 1000000 (i+1))).sum = 10704372 ∧
    ceilCharge 1000000 119 = 8404 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem exactK3Margin (q : Nat) (hq : 257≤q) :
    1618033*(90*4350018+21*q*22728) < 18033*(90*1000000*(2*q-1)) := by omega

theorem exactK6Margin (q : Nat) (hq : 572≤q) :
    1618033*(100*10704372+42*q*8404) < 18033*(100*1000000*(2*q-1)) := by omega

#print axioms ceilCharge_sound
#print axioms exactPaperTables
#print axioms exactK3Margin
#print axioms exactK6Margin
end WiderRankTailCore
