import Lean

namespace W18Seam

def tot (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => tot f n + f n

theorem tot_shift (f : Nat → Int) (K m : Nat) :
    tot (fun k => f (k+m)) K+tot f m = tot f (K+m) := by
  induction K with
  | zero => simp [tot]
  | succ K ih =>
    rw [show K+1+m=K+m+1 by omega]
    simp only [tot]
    omega

theorem tot_bounds (f : Nat → Int) (K : Nat) (B : Int)
    (h : ∀ i, 0≤f i ∧ f i≤B) : 0≤tot f K ∧ tot f K≤(K : Int)*B := by
  induction K with
  | zero => simp [tot]
  | succ n ih =>
    have h' := h n
    simp only [tot,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem shifted_tot_upper (f : Nat → Int) (K m : Nat) (B : Int)
    (h : ∀ i, 0≤f i ∧ f i≤B) :
    tot (fun k => f (k+m)) K ≤ tot f K+(m:Int)*B := by
  have hl := tot_shift f K m
  have hr := tot_shift f m K
  rw [Nat.add_comm m K] at hr
  have hlf := (tot_bounds f m B h).1
  have hrf := (tot_bounds (fun k => f (k+K)) m B (fun _ => h _)).2
  omega

def W (z : Nat → Int) (k m : Nat) : Int := tot (fun i => z (k+i)) m

theorem W_split (z : Nat → Int) (k m : Nat) : W z k (m+m)=W z k m+W z (k+m) m := by
  unfold W
  have h := tot_shift (fun i => z (k+i)) m m
  rw [← h, Int.add_comm]
  congr 2
  funext i
  congr 1
  omega

def quad (z : Nat → Int) (m K : Nat) : Int := tot (fun k => W z k m*W z k m) K

def seam (z : Nat → Int) (m K : Nat) : Int :=
  tot (fun k => (W z k m-W z (k+m) m)*(W z k m-W z (k+m) m)) K

theorem seam_balance (z : Nat → Int) (m K : Nat) :
    seam z m K + quad z (m+m) K =
      2*quad z m K+2*tot (fun k => W z (k+m) m*W z (k+m) m) K := by
  induction K with
  | zero => simp [seam,quad,tot]
  | succ K ih =>
    unfold seam quad at ih ⊢
    simp only [tot,Int.mul_add]
    have h := W_split z K m
    have e : (W z K m-W z (K+m) m)*(W z K m-W z (K+m) m)+
        W z K (m+m)*W z K (m+m) =
      2*(W z K m*W z K m)+2*(W z (K+m) m*W z (K+m) m) := by grind
    omega

theorem W_bounds (z : Nat → Int) (k m : Nat) (hz : ∀ i, 0≤z i ∧ z i≤1) :
    0≤W z k m ∧ W z k m≤m := by
  have h := tot_bounds (fun i => z (k+i)) m 1 (fun _ => hz _)
  simpa [W] using h

theorem W_square_bounds (z : Nat → Int) (k m : Nat) (hz : ∀ i, 0≤z i ∧ z i≤1) :
    0≤W z k m*W z k m ∧ W z k m*W z k m≤(m:Int)*m := by
  obtain ⟨ha,hb⟩ := W_bounds z k m hz
  exact ⟨Int.mul_nonneg ha ha,
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hb ha)
      (Int.mul_le_mul_of_nonneg_left hb (by omega))⟩

def singleLoss (m : Nat) : Int := 2*((m:Int)*((m:Int)*m))

theorem seam_bound (z : Nat → Int) (m K : Nat) (hz : ∀ i, 0≤z i ∧ z i≤1) :
    seam z m K+quad z (m+m) K≤4*quad z m K+singleLoss m := by
  have h := seam_balance z m K
  have u := shifted_tot_upper (fun k => W z k m*W z k m) K m ((m:Int)*m)
    (fun k => W_square_bounds z k m hz)
  change tot (fun k => W z (k+m) m*W z (k+m) m) K ≤
    quad z m K + (m:Int)*((m:Int)*m) at u
  unfold singleLoss
  omega

def width (m : Nat) : Nat → Nat
  | 0 => m
  | j+1 => width m j+width m j

def aggregate (z : Nat → Int) (m K : Nat) : Nat → Int
  | 0 => 0
  | j+1 => 4*aggregate z m K j+seam z (width m j) K

def lossSum (m : Nat) : Nat → Int
  | 0 => 0
  | j+1 => 4*lossSum m j+singleLoss (width m j)

theorem dyadic_seam_telescope (z : Nat → Int) (m K J : Nat) (hz : ∀ i, 0≤z i ∧ z i≤1) :
    aggregate z m K J+quad z (width m J) K ≤ 4^J*quad z m K+lossSum m J := by
  induction J with
  | zero => simp [aggregate,width,lossSum]
  | succ J ih =>
    simp only [aggregate,width,lossSum,Int.pow_succ]
    have h := seam_bound z (width m J) K hz
    rw [show 4^J*4*quad z m K = 4*(4^J*quad z m K) by ac_rfl]
    omega

#print axioms tot_shift
#print axioms tot_bounds
#print axioms shifted_tot_upper
#print axioms W_split
#print axioms seam_balance
#print axioms W_square_bounds
#print axioms seam_bound
#print axioms dyadic_seam_telescope

end W18Seam
