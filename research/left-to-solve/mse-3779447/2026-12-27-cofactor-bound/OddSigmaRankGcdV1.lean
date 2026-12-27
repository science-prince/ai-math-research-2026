import Lean

/-!
Two arithmetical reductions for MSE 3779447:
* an incoming prime-factor graph cannot have a rank decreasing on every edge;
* a putative prime-power input has a coprime right-hand side and inner repunit.
The actual finite graph edges and the Mathlib sigma interpretation are not checked here.
-/
namespace OddSigmaRankGCDV1

theorem no_bounded_incoming {α : Type} (S : α → Prop) (rank : α → Nat) (H : Nat)
    (hH : ∀ p, S p → rank p ≤ H)
    (hIn : ∀ p, S p → ∃ q, S q ∧ rank p < rank q) (p : α) (hp : S p) : False := by
  have h : ∀ k : Nat, ∀ a, S a → H-rank a ≤ k → False := by
    intro k
    induction k with
    | zero =>
      intro a ha hh
      have h1 := hH a ha
      obtain ⟨q,hq,hlt⟩ := hIn a ha
      have h2 := hH q hq
      omega
    | succ k ih =>
      intro a ha hh
      obtain ⟨q,hq,hlt⟩ := hIn a ha
      have h1 := hH a ha
      have h2 := hH q hq
      exact ih q hq (by omega)
  exact h H p hp (by omega)

def height {α : Type} (rank : α → Nat) : List α → Nat
  | [] => 0
  | p::S => max (rank p) (height rank S)

theorem rank_le_height {α : Type} (rank : α → Nat) (S : List α) (p : α) (hp : p ∈ S) :
    rank p ≤ height rank S := by
  induction S with
  | nil => simp at hp
  | cons q S ih =>
    change rank p ≤ max (rank q) (height rank S)
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem prime_like_dvd_product (p : Nat) (f : Nat → Nat) (S : List Nat)
    (hOne : ¬ p ∣ 1) (hPrime : ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b)
    (hp : p ∣ (S.map f).prod) : ∃ q ∈ S, p ∣ f q := by
  induction S with
  | nil => exact (hOne hp).elim
  | cons a S ih =>
    change p ∣ f a*(S.map f).prod at hp
    rcases hPrime _ _ hp with h | h
    · exact ⟨a,List.mem_cons_self,h⟩
    · obtain ⟨q,hq,hd⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ hq,hd⟩

theorem ranked_product_cover_impossible (S : List Nat) (f rank : Nat → Nat)
    (hOne : ∀ p ∈ S, ¬ p ∣ 1)
    (hPrime : ∀ p ∈ S, ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b)
    (hCover : ∀ p ∈ S, p ∣ (S.map f).prod)
    (hRank : ∀ p ∈ S, ∀ q ∈ S, p ∣ f q → rank p < rank q)
    (p : Nat) (hp : p ∈ S) : False := by
  exact no_bounded_incoming (fun a => a ∈ S) rank (height rank S)
    (fun q hq => rank_le_height rank S q hq)
    (fun q hq => by
      obtain ⟨r,hr,hd⟩ := prime_like_dvd_product q f S (hOne q hq) (hPrime q hq) (hCover q hq)
      exact ⟨r,hr,hRank q hq r hr hd⟩) p hp

def geom (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1+p*geom p n

theorem geom_append (p m n : Nat) : geom p (m+n) = geom p m + p^m*geom p n := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    have h : m+1+n = (m+n)+1 := by omega
    change geom p (m+1+n) = geom p (m+1) + p^(m+1)*geom p n
    rw [h, geom, ih, geom, Nat.pow_succ']
    grind

theorem geom_double_identity (p a : Nat) :
    geom p (2*a+1) + p^a = (1+p^a)*geom p (a+1) := by
  have h : 2*a+1 = (a+1)+a := by omega
  rw [h,geom_append,Nat.pow_succ']
  change (1+p*geom p a) + p*p^a*geom p a+p^a = (1+p^a)*(1+p*geom p a)
  grind

theorem geom_base_gcd (p a : Nat) : Nat.gcd p (geom p (a+1)) = 1 := by
  change Nat.gcd p (1+p*geom p a) = 1
  rw [Nat.gcd_add_mul_left_right,Nat.gcd_one_right]

theorem geom_short_long_gcd (p a : Nat) : Nat.gcd (geom p (2*a+1)) (geom p (a+1)) = 1 := by
  let d := Nat.gcd (geom p (2*a+1)) (geom p (a+1))
  have hL : d ∣ geom p (2*a+1) := Nat.gcd_dvd_left _ _
  have hS : d ∣ geom p (a+1) := Nat.gcd_dvd_right _ _
  have hM : d ∣ (1+p^a)*geom p (a+1) := Nat.dvd_mul_left_of_dvd hS _
  have hp : d ∣ p^a := (Nat.dvd_add_iff_right hL).mpr (by rw [geom_double_identity]; exact hM)
  have hg : Nat.gcd (p^a) (geom p (a+1)) = 1 :=
    Nat.gcd_pow_left_of_gcd_eq_one (geom_base_gcd p a)
  have hd := Nat.dvd_gcd hp hS
  rw [hg] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem geom_mod_two (p n : Nat) (hp : p % 2 = 1) : geom p n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm : (p*geom p n)%2 = n%2 := by
      rw [Nat.mul_mod,hp,ih]
      omega
    change (1+p*geom p n)%2 = (n+1)%2
    rw [Nat.add_mod 1 (p*geom p n) 2,hm]
    omega

theorem geom_rhs_gcd (p a : Nat) (hp : p % 2 = 1) :
    Nat.gcd (geom p (2*a+1)) (2*p^a*geom p (a+1)) = 1 := by
  let N := geom p (2*a+1)
  have hN : N % 2 = 1 := by
    unfold N
    rw [geom_mod_two p (2*a+1) hp]
    omega
  have h2 : N.gcd 2 = 1 := by
    let d := N.gcd 2
    have hPos : 0 < d := Nat.gcd_pos_of_pos_right _ (by decide)
    have hLe : d ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right N 2)
    by_cases hh : d = 1
    · exact hh
    · have he : d = 2 := by omega
      have hd : d ∣ N := Nat.gcd_dvd_left N 2
      rw [he] at hd
      have h0 := Nat.mod_eq_zero_of_dvd hd
      omega
  have hpN : N.gcd p = 1 := by
    rw [Nat.gcd_comm]
    exact geom_base_gcd p (2*a)
  have hpPow : N.gcd (p^a) = 1 := Nat.gcd_pow_right_of_gcd_eq_one hpN
  have hsN : N.gcd (geom p (a+1)) = 1 := geom_short_long_gcd p a
  change N.gcd (2*p^a*geom p (a+1)) = 1
  rw [Nat.mul_assoc, Nat.gcd_mul_right_right_of_gcd_eq_one h2,
      Nat.gcd_mul_right_right_of_gcd_eq_one hpPow,hsN]

end OddSigmaRankGCDV1

#print axioms OddSigmaRankGCDV1.no_bounded_incoming
#print axioms OddSigmaRankGCDV1.rank_le_height
#print axioms OddSigmaRankGCDV1.prime_like_dvd_product
#print axioms OddSigmaRankGCDV1.ranked_product_cover_impossible
#print axioms OddSigmaRankGCDV1.geom_append
#print axioms OddSigmaRankGCDV1.geom_double_identity
#print axioms OddSigmaRankGCDV1.geom_base_gcd
#print axioms OddSigmaRankGCDV1.geom_short_long_gcd
#print axioms OddSigmaRankGCDV1.geom_mod_two
#print axioms OddSigmaRankGCDV1.geom_rhs_gcd
