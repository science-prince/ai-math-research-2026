import Lean

namespace Stripe19

theorem square_mod3 (r : Nat) : (r*r)%3 = 0 ∨ (r*r)%3 = 1 := by
  rw [Nat.mul_mod]
  have h : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
  rcases h with h | h | h <;> simp [h]

theorem square_mod4 (r : Nat) : (r*r)%4 = r%2 := by
  rw [Nat.mul_mod]
  have h : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
  rcases h with h | h | h | h <;> (rw [h]; omega)

theorem odd_square_mod8 (r : Nat) (h : r%2=1) : (r*r)%8=1 := by
  rw [Nat.mul_mod]
  have hr : r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7 := by omega
  rcases hr with hr | hr | hr | hr <;> simp [hr]

theorem step_div3_div4 (a b c d : Nat)
    (h1 : b*b=a*a+d) (h2 : c*c=b*b+d) : d%3=0 ∧ d%4=0 := by
  constructor
  · have ha := square_mod3 a
    have hb := square_mod3 b
    have hc := square_mod3 c
    omega
  · have ha := square_mod4 a
    have hb := square_mod4 b
    have hc := square_mod4 c
    omega

theorem scale_square (k r : Nat) : (k*r)*(k*r)= (k*k)*(r*r) := by
  ac_rfl

theorem even_square (r : Nat) (hr : r%2=0) : r*r=4*((r/2)*(r/2)) := by
  calc
    r*r = (2*(r/2))*(2*(r/2)) := by
      exact congrArg (fun n : Nat => n*n) (show r=2*(r/2) by omega)
    _ = _ := scale_square 2 (r/2)

theorem square_ap_step24 (a b c d : Nat)
    (h1 : b*b=a*a+d) (h2 : c*c=b*b+d) : d%24=0 := by
  obtain ⟨h3,h4⟩ := step_div3_div4 a b c d h1 h2
  have ha := square_mod4 a
  have hb := square_mod4 b
  have hc := square_mod4 c
  have h8 : d%8=0 := by
    by_cases hodd : a%2=1
    · have hbo : b%2=1 := by omega
      have ha8 := odd_square_mod8 a hodd
      have hb8 := odd_square_mod8 b hbo
      omega
    · have ha0 : a%2=0 := by omega
      have hb0 : b%2=0 := by omega
      have hc0 : c%2=0 := by omega
      have hh1 : 4*((b/2)*(b/2))=4*((a/2)*(a/2))+d := by
        simpa only [even_square a ha0, even_square b hb0] using h1
      have hh2 : 4*((c/2)*(c/2))=4*((b/2)*(b/2))+d := by
        simpa only [even_square b hb0, even_square c hc0] using h2
      have hu : (b/2)*(b/2)=(a/2)*(a/2)+d/4 := by omega
      have hv : (c/2)*(c/2)=(b/2)*(b/2)+d/4 := by omega
      have hsub := (step_div3_div4 (a/2) (b/2) (c/2) (d/4) hu hv).2
      omega
  omega

def ScaledAP (k d : Nat) : Prop :=
  ∃ a b c : Nat, k*(b*b)=k*(a*a)+d ∧ k*(c*c)=k*(b*b)+d

theorem scaled4_step96 {d : Nat} (h : ScaledAP 4 d) : d%96=0 := by
  rcases h with ⟨a,b,c,h1,h2⟩
  have hd : d%4=0 := by omega
  have hu : b*b=a*a+d/4 := by omega
  have hv : c*c=b*b+d/4 := by omega
  have hs := square_ap_step24 a b c (d/4) hu hv
  omega

theorem scaled9_step216 {d : Nat} (h : ScaledAP 9 d) : d%216=0 := by
  rcases h with ⟨a,b,c,h1,h2⟩
  have hd : d%9=0 := by omega
  have hu : b*b=a*a+d/9 := by omega
  have hv : c*c=b*b+d/9 := by omega
  have hs := square_ap_step24 a b c (d/9) hu hv
  omega

theorem common_step864 {d : Nat}
    (h4 : ScaledAP 4 d) (h9 : ScaledAP 9 d) : 864 ∣ d := by
  have h96 := scaled4_step96 h4
  have h216 := scaled9_step216 h9
  omega

theorem roots_step864 (d a b c x y z : Nat)
    (h1 : (2*b)*(2*b)=(2*a)*(2*a)+d)
    (h2 : (2*c)*(2*c)=(2*b)*(2*b)+d)
    (h3 : (3*y)*(3*y)=(3*x)*(3*x)+d)
    (h4 : (3*z)*(3*z)=(3*y)*(3*y)+d) : 864 ∣ d := by
  apply common_step864
  · rw [scale_square 2 b,scale_square 2 a] at h1
    rw [scale_square 2 c,scale_square 2 b] at h2
    exact ⟨a,b,c,h1,h2⟩
  · rw [scale_square 3 y,scale_square 3 x] at h3
    rw [scale_square 3 z,scale_square 3 y] at h4
    exact ⟨x,y,z,h3,h4⟩

theorem crt_separation (a a' b b' : Int)
    (ha : a%4=a'%4) (hb : b%3=b'%3)
    (h : (a+b)%12=(a'+b')%12) :
    a%3=a'%3 ∧ b%4=b'%4 := by omega

theorem four_cell_gap (a₀ a₁ b₀ b₁ : Int) (ha : a₀<a₁) (hb : b₀<b₁)
    (h : ¬ List.Nodup [a₀+b₀,a₀+b₁,a₁+b₀,a₁+b₁]) :
    a₁-a₀=b₁-b₀ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_false_eq_true, and_true, List.nodup_nil] at h
  omega

theorem six_cell_gap (a₀ a₁ a₂ b₀ b₁ : Int) (ha : a₀<a₁) (ha' : a₁<a₂)
    (hb : b₀<b₁)
    (h : ¬ List.Nodup [a₀+b₀,a₀+b₁,a₁+b₀,a₁+b₁,a₂+b₀,a₂+b₁]) :
    b₁-b₀ = a₁-a₀ ∨ b₁-b₀ = a₂-a₁ ∨ b₁-b₀ = a₂-a₀ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_false_eq_true, and_true, List.nodup_nil] at h
  omega

theorem common_gap_ap (x y u v : Int) (h : y-x=v-u) :
    (x+u) + (y-x) = y+u ∧ (y+u)+(y-x)=y+v := by omega

theorem touching_gaps_ap4 (x y z u v d : Int)
    (h1 : y=x+d) (h2 : z=y+d) (h3 : v=u+d) :
    (x+u)+d=y+u ∧ (y+u)+d=z+u ∧ (z+u)+d=z+v := by omega

theorem split44_budget (K n₁₁ n₁₂ n₂₁ n₂₂ : Nat)
    (hk : K ≤ 19) (hs : K = n₁₁+n₁₂+n₂₁+n₂₂)
    (h1 : 9 ≤ n₁₁) (h2 : 4 ≤ n₁₂) (h3 : 4 ≤ n₂₁) (h4 : 1 ≤ n₂₂) :
    9 ≤ n₁₁ ∧ n₁₁ ≤ 10 := by omega

theorem split43_sharp (K n₁₁ n₁₂ n₂₁ n₂₂ : Nat)
    (hk : K ≤ 19) (hs : K = n₁₁+n₁₂+n₂₁+n₂₂)
    (h1 : 8 ≤ n₁₁) (h2 : 6 ≤ n₁₂) (h3 : 3 ≤ n₂₁) (h4 : 2 ≤ n₂₂) :
    K=19 ∧ n₁₁=8 ∧ n₁₂=6 ∧ n₂₁=3 ∧ n₂₂=2 := by omega

theorem split33_sharp (K n₁₁ n₁₂ n₂₁ n₂₂ : Nat)
    (hk : K ≤ 19) (hs : K = n₁₁+n₁₂+n₂₁+n₂₂)
    (h1 : 6 ≤ n₁₁) (h2 : 5 ≤ n₁₂) (h3 : 5 ≤ n₂₁) (h4 : 3 ≤ n₂₂) :
    K=19 ∧ n₁₁=6 ∧ n₁₂=5 ∧ n₂₁=5 ∧ n₂₂=3 := by omega

theorem magic_offsets (c d e : Int) :
    c+d + (c-d-e) + (c+e)=3*c ∧
    c+e-d + c + (c+d-e)=3*c ∧
    c-e + (c+d+e) + (c-d)=3*c ∧
    c+d + (c+e-d) + (c-e)=3*c ∧
    c-d-e + c + (c+d+e)=3*c ∧
    c+e + (c+d-e) + (c-d)=3*c ∧
    c+d + c + (c-d)=3*c ∧
    c+e + c + (c-e)=3*c := by omega


def HasGap (d : Int) (L : List Int) : Prop :=
  ∃ x y : Int, x∈L ∧ y∈L ∧ y-x=d

def ScaledSquareBlock (k : Nat) (L M : List Int) : Prop :=
  ∀ x∈L, ∀ y∈M, ∃ r : Nat, x+y=Int.ofNat (k*(r*r))

theorem gap_pair (x y : Int) : HasGap (y-x) [x,y] := by
  exact ⟨x,y,by simp,by simp,rfl⟩

theorem gap_triple (x y z d : Int)
    (h : d=y-x ∨ d=z-y ∨ d=z-x) : HasGap d [x,y,z] := by
  rcases h with h|h|h
  · exact ⟨x,y,by simp,by simp,h.symm⟩
  · exact ⟨y,z,by simp,by simp,h.symm⟩
  · exact ⟨x,z,by simp,by simp,h.symm⟩

theorem scaled_ap_of_shared_gap {d k : Nat} {L M : List Int}
    (hl : HasGap (Int.ofNat d) L) (hm : HasGap (Int.ofNat d) M)
    (hs : ScaledSquareBlock k L M) : ScaledAP k d := by
  rcases hl with ⟨x,y,hx,hy,hxy⟩
  rcases hm with ⟨u,v,hu,hv,huv⟩
  rcases hs x hx u hu with ⟨a,ha⟩
  rcases hs y hy u hu with ⟨b,hb⟩
  rcases hs y hy v hv with ⟨c,hc⟩
  have h1 : Int.ofNat (k*(b*b))=Int.ofNat (k*(a*a)+d) := calc
    _ = y+u := hb.symm
    _ = (x+u)+Int.ofNat d := by omega
    _ = _ := by rw [ha]; exact (Int.natCast_add _ _).symm
  have h2 : Int.ofNat (k*(c*c))=Int.ofNat (k*(b*b)+d) := calc
    _ = y+v := hc.symm
    _ = (y+u)+Int.ofNat d := by omega
    _ = _ := by rw [hb]; exact (Int.natCast_add _ _).symm
  exact ⟨a,b,c,Int.ofNat_inj.mp h1,Int.ofNat_inj.mp h2⟩

def SomeScaledBlock (k : Nat) (A P B Q : List Int) : Prop :=
  ScaledSquareBlock k A B ∨ ScaledSquareBlock k A Q ∨
  ScaledSquareBlock k P B ∨ ScaledSquareBlock k P Q

theorem scaled_ap_of_four_shared_gaps {k d : Nat} {A P B Q : List Int}
    (ha : HasGap (Int.ofNat d) A) (hp : HasGap (Int.ofNat d) P)
    (hb : HasGap (Int.ofNat d) B) (hq : HasGap (Int.ofNat d) Q)
    (hs : SomeScaledBlock k A P B Q) : ScaledAP k d := by
  rcases hs with h|h|h|h
  · exact scaled_ap_of_shared_gap ha hb h
  · exact scaled_ap_of_shared_gap ha hq h
  · exact scaled_ap_of_shared_gap hp hb h
  · exact scaled_ap_of_shared_gap hp hq h

theorem split33_collisions_force_864 (a₀ a₁ a₂ p₀ p₁ b₀ b₁ b₂ q₀ q₁ : Int)
    (ha : a₀<a₁) (ha' : a₁<a₂) (hp : p₀<p₁)
    (hb : b₀<b₁) (hb' : b₁<b₂) (hq : q₀<q₁)
    (h22 : ¬ List.Nodup [p₀+q₀,p₀+q₁,p₁+q₀,p₁+q₁])
    (h32 : ¬ List.Nodup [a₀+q₀,a₀+q₁,a₁+q₀,a₁+q₁,a₂+q₀,a₂+q₁])
    (h23 : ¬ List.Nodup [b₀+p₀,b₀+p₁,b₁+p₀,b₁+p₁,b₂+p₀,b₂+p₁])
    (h4 : SomeScaledBlock 4 [a₀,a₁,a₂] [p₀,p₁] [b₀,b₁,b₂] [q₀,q₁])
    (h9 : SomeScaledBlock 9 [a₀,a₁,a₂] [p₀,p₁] [b₀,b₁,b₂] [q₀,q₁]) :
    0 < (p₁-p₀).toNat ∧ 864 ∣ (p₁-p₀).toNat := by
  have he : p₁-p₀=q₁-q₀ := four_cell_gap p₀ p₁ q₀ q₁ hp hq h22
  have hda := six_cell_gap a₀ a₁ a₂ q₀ q₁ ha ha' hq h32
  have hdb := six_cell_gap b₀ b₁ b₂ p₀ p₁ hb hb' hp h23
  let D := (p₁-p₀).toNat
  have hDP : (Int.ofNat D)=p₁-p₀ := by
    exact Int.toNat_of_nonneg (by omega : 0 ≤ p₁-p₀)
  have hDQ : (Int.ofNat D)=q₁-q₀ := hDP.trans he
  have ga : HasGap (Int.ofNat D) [a₀,a₁,a₂] := by
    rw [hDQ]
    exact gap_triple a₀ a₁ a₂ (q₁-q₀) hda
  have gp : HasGap (Int.ofNat D) [p₀,p₁] := by rw [hDP]; exact gap_pair p₀ p₁
  have gb : HasGap (Int.ofNat D) [b₀,b₁,b₂] := by
    rw [hDP]
    exact gap_triple b₀ b₁ b₂ (p₁-p₀) hdb
  have gq : HasGap (Int.ofNat D) [q₀,q₁] := by rw [hDQ]; exact gap_pair q₀ q₁
  exact ⟨by omega, common_step864 (scaled_ap_of_four_shared_gaps ga gp gb gq h4)
    (scaled_ap_of_four_shared_gaps ga gp gb gq h9)⟩

theorem no_square_leg_square_gap (a b c d : Nat)
    (habt : b*b=a*a+d) (hcb : c*c=a*a+b*b) :
    b*b=d+a*a ∧ c*c=b*b+a*a := by omega

theorem common_step864_arithmetic_sharp : ScaledAP 4 864 ∧ ScaledAP 9 864 := by
  exact ⟨⟨3,15,21,by decide,by decide⟩,⟨2,10,14,by decide,by decide⟩⟩

#print axioms step_div3_div4
#print axioms square_ap_step24
#print axioms scaled4_step96
#print axioms scaled9_step216
#print axioms common_step864
#print axioms roots_step864
#print axioms crt_separation
#print axioms four_cell_gap
#print axioms six_cell_gap
#print axioms common_gap_ap
#print axioms touching_gaps_ap4
#print axioms split44_budget
#print axioms split43_sharp
#print axioms split33_sharp
#print axioms magic_offsets
#print axioms scaled_ap_of_shared_gap
#print axioms scaled_ap_of_four_shared_gaps
#print axioms split33_collisions_force_864
#print axioms no_square_leg_square_gap
#print axioms common_step864_arithmetic_sharp

end Stripe19
