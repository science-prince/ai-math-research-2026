import Init
import Init.Data.List.Sort.Lemmas

namespace CubicDeterminantConstants

/-- The minimum sum of any increasing list, with lower endpoint b. -/
theorem increasing_weight (degs : List Nat) (b : Nat)
    (hi : degs.Pairwise (· < ·)) (hb : ∀ x∈degs, b≤x) :
    2*degs.sum+degs.length ≥ 2*(b*degs.length)+degs.length*degs.length := by
  induction degs generalizing b with
  | nil => simp
  | cons a degs ih =>
    have ha := hb a List.mem_cons_self
    have htail : ∀ x∈degs, b+1≤x := by
      intro x hx
      have z := List.rel_of_pairwise_cons hi hx
      omega
    have step := ih (b+1) hi.tail htail
    simp only [List.sum_cons,List.length_cons]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at step ⊢
    omega

theorem distinct_orders_weight (degs : List Nat) (hn : degs.Nodup) :
    2*degs.sum+degs.length ≥ degs.length*degs.length := by
  let leB := fun a b : Nat => decide (a≤b)
  let sorted := degs.mergeSort leB
  have perm : sorted.Perm degs := List.mergeSort_perm degs leB
  have hn' := perm.symm.nodup hn
  have ht : ∀ a b c : Nat, leB a b → leB b c → leB a c := by
    intro a b c hab hbc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have htot : ∀ a b : Nat, leB a b || leB b a := by
    intro a b
    rcases Nat.le_total a b with h|h <;> simp [leB,h]
  have hs : sorted.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort ht htot degs).imp (fun h => of_decide_eq_true h)
  have hlt : sorted.Pairwise (· < ·) := by
    exact List.Pairwise.imp₂ (fun a b h e => Nat.lt_of_le_of_ne h e)
      hs (List.nodup_iff_pairwise_ne.mp hn')
  have h := increasing_weight sorted 0 hlt (fun x _ => Nat.zero_le x)
  simpa [perm.sum_nat,perm.length_eq] using h


end CubicDeterminantConstants

namespace CubicBivariateTaylor

open CubicDeterminantConstants Lean.Grind

/-- First degrees on the indicated second-degree layer. -/
def layer (c : Nat) : List (Nat×Nat) → List Nat
  | [] => []
  | (a,b)::ds => if b=c then a::layer c ds else layer c ds

theorem mem_layer (c d : Nat) (ds : List (Nat×Nat)) :
    d∈layer c ds ↔ (d,c)∈ds := by
  induction ds with
  | nil => simp [layer]
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    by_cases e : b=c
    · subst b
      simp [layer,ih]
    · simp [layer,e,ih,Ne.symm e]

theorem layer_nodup (c : Nat) (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    (layer c ds).Nodup := by
  induction ds with
  | nil => exact List.nodup_nil
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨nf,nt⟩ := List.nodup_cons.mp hn
    have hd := ih nt
    by_cases e : b=c
    · subst b
      simp only [layer,if_true]
      exact List.nodup_cons.mpr ⟨fun h=>nf ((mem_layer c a ds).mp h),hd⟩
    · simpa only [layer,e,if_false] using hd

theorem layer_budgets (ds : List (Nat×Nat)) :
    (layer 0 ds).length+(layer 1 ds).length≤ds.length ∧
    (layer 0 ds).sum+(layer 1 ds).sum≤(ds.map Prod.fst).sum ∧
    2*ds.length≤(ds.map Prod.snd).sum+2*(layer 0 ds).length+(layer 1 ds).length := by
  induction ds with
  | nil => decide
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    by_cases h0 : b=0
    · subst b
      simp only [layer,if_true,Nat.zero_ne_one,if_false,List.length_cons,
        List.map_cons,List.sum_cons,Nat.zero_add]
      omega
    · by_cases h1 : b=1
      · subst b
        simp only [layer,if_true,Nat.one_ne_zero,if_false,List.length_cons,
          List.map_cons,List.sum_cons]
        omega
      · simp only [layer,h0,h1,if_false,List.length_cons,List.map_cons,List.sum_cons]
        omega


end CubicBivariateTaylor

namespace Cubic590Weight
open CubicBivariateTaylor CubicDeterminantConstants Lean.Grind

theorem scaled_two_layer_identity (D u n h0 h1 : Int) :
    2*(2*D^2*(h0^2+h1^2)+4*D*u*n*(h1+2*(n-h0-h1))-
      (D^2+2*D*u-u^2)*n^2) =
    (2*D*h0-(D+u)*n)^2+(2*D*h1-(D-u)*n)^2+
      4*D*(3*u-D)*n*(n-h0-h1) := by
  grind only

theorem scaled_two_layer_weight (D u n h0 h1 d0 d1 d e : Int)
    (Dp : 0≤D) (up : 0≤u) (su : D≤3*u) (hn : 0≤n)
    (hs : h0+h1≤n) (hd : d0+d1≤d) (he : h1+2*(n-h0-h1)≤e)
    (h0d : h0^2≤2*d0+h0) (h1d : h1^2≤2*d1+h1) :
    (D^2+2*D*u-u^2)*n^2≤4*D^2*d+4*D*u*n*e+2*D^2*n := by
  have e0 := scaled_two_layer_identity D u n h0 h1
  have sq1 := Int.sq_nonneg (2*D*h0-(D+u)*n)
  have sq2 := Int.sq_nonneg (2*D*h1-(D-u)*n)
  have rem : 0≤4*D*(3*u-D)*n*(n-h0-h1) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) Dp)
      (by omega)) hn) (by omega)
  have bl : (D^2+2*D*u-u^2)*n^2≤
      2*D^2*(h0^2+h1^2)+4*D*u*n*(h1+2*(n-h0-h1)) := by omega
  have w0 : h0^2+h1^2≤2*d+n := by omega
  have w1 := Int.mul_le_mul_of_nonneg_left w0
    (Int.mul_nonneg (by decide : (0:Int)≤2) (Int.sq_nonneg D))
  have w2 := Int.mul_le_mul_of_nonneg_left he
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int)≤4) Dp) up) hn)
  have e1 : 2*D^2*(2*d+n)=4*D^2*d+2*D^2*n := by grind only
  rw [e1] at w1
  omega

theorem distinct_pairs_gap590 (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    719*ds.length^2 ≤
      1600*(ds.map Prod.fst).sum+880*ds.length*(ds.map Prod.snd).sum+800*ds.length := by
  obtain ⟨hs,hd,he⟩ := layer_budgets ds
  let n := ds.length
  let r0 := (layer 0 ds).length
  let r1 := (layer 1 ds).length
  let d := (ds.map Prod.fst).sum
  let e := (ds.map Prod.snd).sum
  let d0 := (layer 0 ds).sum
  let d1 := (layer 1 ds).sum
  have h0 := distinct_orders_weight (layer 0 ds) (layer_nodup 0 ds hn)
  have h1 := distinct_orders_weight (layer 1 ds) (layer_nodup 1 ds hn)
  change r0+r1≤n at hs
  change d0+d1≤d at hd
  change 2*n≤e+2*r0+r1 at he
  change 2*d0+r0≥r0*r0 at h0
  change 2*d1+r1≥r1*r1 at h1
  have z := scaled_two_layer_weight (20:Int) (11:Int) n r0 r1 d0 d1 d e
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by rw [Int.pow_succ,Int.pow_one,←Int.natCast_mul]; omega)
    (by rw [Int.pow_succ,Int.pow_one,←Int.natCast_mul]; omega)
  change 719*(n:Int)^2≤1600*(d:Int)+880*(n:Int)*(e:Int)+800*(n:Int) at z
  change 719*n^2≤1600*d+880*n*e+800*n
  rw [←Int.ofNat_le]
  simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((719:Nat):Int)=719 by rfl,
    show ((1600:Nat):Int)=1600 by rfl,show ((880:Nat):Int)=880 by rfl,
    show ((800:Nat):Int)=800 by rfl] using z


def gap (n : Nat) : Nat := 719*n^2-800*n
def weight (n d c : Nat) : Nat := 1600*d+880*n*c
theorem distinct_pairs_not_below (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    gap ds.length ≤ weight ds.length (ds.map Prod.fst).sum (ds.map Prod.snd).sum := by
  have h := distinct_pairs_gap590 ds hn
  unfold gap weight
  omega

theorem exact_gap_after_prefactor (K P : Nat) (hK : 0<K)
    (hP : 2*P=(K-1)*(5*K)) :
    1600*P+2795*(5*K)*K = gap (5*K) := by
  unfold gap
  have p1 : 1600*P=800*((K-1)*(5*K)) := by omega
  have kp : (K-1)*(5*K)+(5*K)=K*(5*K) := by
    calc
    _ = ((K-1)+1)*(5*K) := by rw [Nat.add_mul,Nat.one_mul]
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤K)]
  have calc1 : 1600*P+2795*(5*K)*K+800*(5*K)=719*(5*K)^2 := by
    rw [p1]
    calc
    _ = 800*((K-1)*(5*K)+(5*K))+2795*(5*K)*K := by
      rw [Nat.mul_add]; omega
    _ = _ := by rw [kp]; grind only
  omega

#print axioms scaled_two_layer_identity
#print axioms scaled_two_layer_weight
#print axioms distinct_pairs_gap590
#print axioms distinct_pairs_not_below
#print axioms exact_gap_after_prefactor
end Cubic590Weight
