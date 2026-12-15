/-
  A geometric obstruction for integral perfect cuboids.
  The main declarations are Shape32.shortest, Shape32.triangle,
  and Shape32.bandEquivalence. No nonexistence claim.
  Self-contained, Lean 4.33.1 / Init.
-/
import Init

namespace Shape32
set_option maxHeartbeats 2000000
variable {B h r C K S : Nat}

theorem bySq {x y : Nat} (e : x^2 < y^2) : x<y := by
  apply Nat.lt_of_not_ge
  intro h
  have := Nat.pow_le_pow_left h 2
  omega

theorem scale1 (hp : 0<h) (rp : 0<r)
    (q : B*K*r<2*h^7) (w : B^2*C^2*r^3<4*h^13)
    (a : h^2 < 64*C*K) : B^4<524288*h^23 := by
  have t:=Nat.pow_lt_pow_left a (by decide : 2≠0)
  have p1:=Nat.pow_lt_pow_left q (by decide : 2≠0)
  have x:=Nat.mul_le_mul (Nat.le_of_lt p1) (Nat.le_of_lt w)
  rw [show (B*K*r)^2*(B^2*C^2*r^3)=B^4*(C^2*K^2)*r^5 by grind,
    show (2*h^7)^2*(4*h^13)=16*h^27 by grind] at x
  have r5:=Nat.pow_pos rp (n:=5)
  have m:=Nat.mul_le_mul_left (B^4*(C^2*K^2)) (show 1≤r^5 by omega)
  rw [Nat.mul_one] at m
  have g:=Nat.mul_le_mul_left (B^4) (Nat.le_of_lt t)
  rw [show (h^2)^2=h^4 by grind,show B^4*(64*C*K)^2=4096*(B^4*(C^2*K^2)) by grind] at g
  have y : B^4*h^4 < (524288*h^23)*h^4 := by
    rw [show (524288*h^23)*h^4=524288*h^27 by grind]
    have z := Nat.pow_pos hp (n:=27)
    omega
  exact Nat.lt_of_mul_lt_mul_right y

theorem scale2 (hp : 0<h) (cp : 0<C)
    (w : B^2*C^2*r^3<4*h^13) (a : h^2 < 256*C*r^4) : B^4<524288*h^23 := by
  have t:=Nat.pow_lt_pow_left a (by decide : 3≠0)
  have q:=Nat.pow_lt_pow_left w (by decide : 4≠0)
  rw [show (B^2*C^2*r^3)^4=B^8*C^8*r^12 by grind,show (4*h^13)^4=256*h^52 by grind] at q
  have c8:=Nat.pow_le_pow_right cp (show 3≤8 by decide)
  have x:=Nat.mul_le_mul_right (r^12) (Nat.mul_le_mul_left (B^8) c8)
  have y:=Nat.mul_le_mul_left (B^8) (Nat.le_of_lt t)
  rw [show (h^2)^3=h^6 by grind,show B^8*(256*C*r^4)^3=16777216*(B^8*C^3*r^12) by grind] at y
  have e : (B^4)^2*h^6 < (524288*h^23)^2*h^6 := by
    rw [show (B^4)^2=B^8 by grind,show (524288*h^23)^2*h^6=274877906944*h^52 by grind]
    have z := Nat.pow_pos hp (n:=52)
    omega
  exact bySq (Nat.lt_of_mul_lt_mul_right e)

theorem scale3 (kp : 0<K) (q : B*K*r<2*h^7)
    (a : h^2 < 64*K*r^2) (u : r^2≤K) : B^4<524288*h^23 := by
  have h8 : h<8*K := by
    apply bySq
    have v:=Nat.mul_le_mul_left (64*K) u
    rw [show (8*K)^2=64*K*K by grind];omega
  have t:=Nat.pow_lt_pow_left a (by decide : 2≠0)
  have b:=Nat.mul_le_mul (Nat.le_of_lt t) (Nat.le_of_lt h8)
  rw [show (h^2)^2*h=h^5 by grind,
    show (64*K*r^2)^2*(8*K)=32768*(K^3*r^4) by grind] at b
  have d:=Nat.mul_le_mul_right (r^4) (Nat.pow_le_pow_right kp (show 3≤4 by decide))
  have f:=Nat.mul_le_mul_left (B^4) (show h^5 ≤ 32768*(K^4*r^4) by omega)
  have w:=Nat.pow_lt_pow_left q (by decide : 4≠0)
  rw [show (B*K*r)^4=B^4*(K^4*r^4) by grind,show (2*h^7)^4=16*h^28 by grind] at w
  have y : B^4*h^5 < (524288*h^23)*h^5 := by
    rw [show (524288*h^23)*h^5=524288*h^28 by grind]
    rw [show B^4*(32768*(K^4*r^4))=32768*(B^4*(K^4*r^4)) by grind] at f
    omega
  exact Nat.lt_of_mul_lt_mul_right y

theorem scales (hp : 0<h) (rp : 0<r) (cp : 0<C) (kp : 0<K)
    (q : B*K*r<2*h^7) (w : B^2*C^2*r^3<4*h^13)
    (hs : h^2<2*S)
    (a : S≤32*C*K ∨ S≤128*C*r^4 ∨ (S≤32*K*r^2 ∧ r^2≤K)) :
    B^4<524288*h^23 := by
  rw [show 32*C*K=32*(C*K) by grind, show 128*C*r^4=128*(C*r^4) by grind,
    show 32*K*r^2=32*(K*r^2) by grind] at a
  rcases a with e|e|⟨e,t⟩
  · exact scale1 hp rp q w (by rw [Nat.mul_assoc];omega)
  · exact scale2 hp cp w (by rw [Nat.mul_assoc];omega)
  · exact scale3 kp q (by rw [Nat.mul_assoc];omega) t

#print axioms scales
end Shape32

namespace Shape32
set_option maxHeartbeats 2000000
variable {S r K C s L E : Nat}

theorem rigidity (sp : 0<S) (rp : 0<r) (kp : 0<K) (rS : r^2≤S)
    (rK : r^4≤K)
    (eq : K^2+64*K*r^4+60*S^2*r^4=K*S^2+16*K*S*r^2+224*S*r^6+64*r^8) :
    S≤32*K*r^2 := by
  apply Nat.le_of_not_gt
  intro big
  rw [show 32*K*r^2=32*(K*r^2) by grind] at big
  have p := Nat.pow_pos rp (n:=4)
  have lo:=Nat.mul_le_mul_left K (show 1≤r^2 by exact Nat.pow_pos rp)
  rw [Nat.mul_one] at lo
  have u : K+64*r^4 < 16*S*r^2 := by
    have a:=Nat.mul_le_mul_left S (show 1≤r^2 by exact Nat.pow_pos rp)
    rw [Nat.mul_one] at a
    rw [Nat.mul_assoc];omega
  have v := Nat.mul_lt_mul_of_pos_left u kp
  rw [show K*(K+64*r^4)=K^2+64*K*r^4 by grind,show K*(16*S*r^2)=16*K*S*r^2 by grind] at v
  have w : K*S^2 < (60*r^4)*S^2 := by
    rw [show (60*r^4)*S^2=60*S^2*r^4 by grind]
    omega
  have kl:=Nat.lt_of_mul_lt_mul_right w
  have f := Nat.mul_lt_mul_of_pos_left big sp
  rw [show S*(32*(K*r^2))=32*(K*S*r^2) by grind,←Nat.pow_two] at f
  have t:=Nat.mul_le_mul_right (r^6) rS
  rw [show r^2*r^6=r^8 by grind] at t
  rw [show 60*S^2*r^4=60*(r^4*S^2) by grind, show 16*K*S*r^2=16*(K*S*r^2) by grind,
    show 224*S*r^6=224*(S*r^6) by grind] at eq
  by_cases e : 18*r^4≤K
  · have a:=Nat.mul_le_mul_right (S*r^2) e
    rw [show 18*r^4*(S*r^2)=18*(S*r^6) by grind,←Nat.mul_assoc K S] at a
    have b:=Nat.mul_le_mul_right (S^2) (show K+1≤60*r^4 by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 60] at b
    omega
  · have a:=Nat.mul_le_mul_right (S*r^2) rK
    rw [show r^4*(S*r^2)=S*r^6 by grind,←Nat.mul_assoc K S] at a
    have b:=Nat.mul_le_mul_right (S^2) (show K+10≤60*r^4 by omega)
    rw [Nat.add_mul,Nat.mul_assoc 60] at b
    omega

theorem resonance (sp : 0<S) (rp : 0<r) (kp : 0<K) (rS : r^2≤S)
    (sq : K+s^2*L=S^2)
    (kq : K*s+8*C*r^2=2*S*C)
    (bound : C*s*L<2*K*S)
    (eq : C*s*L+8*K*r^2=30*S*r^4+8*r^6) :
    S≤32*K*r^2 ∧ r^2≤K := by
  have lo : r^4≤K := by
    have a:=Nat.mul_le_mul_left K rS
    rw [Nat.mul_assoc 2 K] at bound
    rw [Nat.mul_assoc 8 K, Nat.mul_assoc 30 S] at eq
    have b : S*r^4 < S*K := by rw [Nat.mul_comm S K];omega
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left b)
  refine ⟨rigidity sp rp kp rS lo ?_, Nat.le_trans (Nat.pow_le_pow_right rp (by decide : 2≤4)) lo⟩
  have a:=congrArg (fun v => v*s*L) kq
  have b:=congrArg (fun v => K*v) sq
  have c:=congrArg (fun v => 2*S*v) eq
  have d:=congrArg (fun v => 8*r^2*v) eq
  grind

#print axioms resonance
end Shape32

namespace Shape32
set_option maxHeartbeats 2200000
variable {S r K C s L E : Nat}

theorem resid (sq : K+s^2*L=S^2) (lq : L^2=4*S*r^2+r^4)
    (kq : K*s+E=2*S*C) (eq : E*s=K*L+C^2) :
    E*((s^2+L)*L) + C*(30*S*r^4+8*r^6) =
    8*C*r^2*((s^2+L)*L) + C*(C*s*L+8*K*r^2) := by
  have e : E*(s^2+L)= C*(2*S*L+C*s) := by
    have b := congrArg (fun v => v*s) eq
    have a := congrArg (fun v => v*L) kq
    grind
  have a:=congrArg (fun v => 8*C*r^2*v) sq
  have b:=congrArg (fun v => 8*C*r^2*v) lq
  have c:=congrArg (fun v => 2*C*S*v) lq
  have d:=congrArg (fun v => v*L) e
  grind

theorem obstruction (sp : 0<S) (rp : 0<r) (kp : 0<K) (cp : 0<C)
    (rS : r^2≤S) (sq : K+s^2*L=S^2) (lq : L^2=4*S*r^2+r^4)
    (kq : K*s+E=2*S*C) (eq : E*s=K*L+C^2)
    (bound : C*s*L<2*K*S) :
    S≤32*C*K ∨ S≤128*C*r^4 ∨ (S≤32*K*r^2 ∧ r^2≤K) := by
  have t:=resid sq lq kq eq
  let A:=(s^2+L)*L
  have p : S≤L^2 := by
    have x:=Nat.mul_le_mul_left (4*S) (show 1≤r^2 by exact Nat.pow_pos rp)
    rw [Nat.mul_one] at x;omega
  by_cases big : L^2 ≤ K
  · have x:=Nat.mul_le_mul_right K (show 1≤C by omega)
    rw [Nat.one_mul] at x
    exact Or.inl (by rw [Nat.mul_assoc];omega)
  have low : S^2≤A := by unfold A;rw [Nat.add_mul,←Nat.pow_two L];omega
  change E*A+C*(30*S*r^4+8*r^6)=8*C*r^2*A+C*(C*s*L+8*K*r^2) at t
  by_cases gt : 8*C*r^2 < E
  · have l:=Nat.mul_le_mul_right A (show 8*C*r^2+1≤E by omega)
    rw [Nat.add_mul,Nat.one_mul] at l
    have b : C*s*L+8*K*r^2≤10*K*S := by
      have w:=Nat.mul_le_mul_left K rS
      rw [Nat.mul_assoc 8,Nat.mul_assoc 10]
      rw [Nat.mul_assoc 2] at bound;omega
    have y:=Nat.mul_le_mul_left C b
    rw [show C*(10*K*S)=10*C*K*S by grind] at y
    have z : S*S≤10*C*K*S := by rw [←Nat.pow_two];omega
    have g := Nat.le_of_mul_le_mul_right z sp
    exact Or.inl (by rw [Nat.mul_assoc] at g ⊢;omega)
  by_cases lt : E < 8*C*r^2
  · have l:=Nat.mul_le_mul_right A (show E+1≤8*C*r^2 by omega)
    rw [Nat.add_mul,Nat.one_mul] at l
    have b : 30*S*r^4+8*r^6≤38*S*r^4 := by
      have w:=Nat.mul_le_mul_right (r^4) rS
      rw [show r^2*r^4=r^6 by grind] at w
      rw [Nat.mul_assoc 30,Nat.mul_assoc 38];omega
    have y:=Nat.mul_le_mul_left C b
    rw [show C*(38*S*r^4)=38*C*r^4*S by grind] at y
    have z : S*S≤38*C*r^4*S := by rw [←Nat.pow_two];omega
    have g := Nat.le_of_mul_le_mul_right z sp
    exact Or.inr (Or.inl (by rw [Nat.mul_assoc] at g ⊢;omega))
  have e : E=8*C*r^2 := by omega
  rw [e] at t kq
  have r0:=Nat.mul_left_cancel cp (Nat.add_left_cancel t)
  exact .inr (.inr (resonance sp rp kp rS sq kq bound r0.symm))

#print axioms obstruction
end Shape32

namespace Shape32
set_option maxHeartbeats 1800000
variable {B V K D C S s L : Nat}

theorem forcedC (bp : 0<B) (vp : 0<V) (dp : 0<D) (db : D<B)
    (eq : K*B^2+V^2*D=2*B*V^2) :
    V^2 < K*B ∧ K*B < 2*V^2 ∧
    ∃ C : Nat, 0<C ∧ C*B=V*D ∧ K*D+C^2=2*V*C := by
  have y:=Nat.mul_lt_mul_of_pos_left db (Nat.pow_pos vp (n:=2))
  have z:=Nat.mul_pos (Nat.pow_pos vp (n:=2)) dp
  rw [show 2*B*V^2=2*(V^2*B) by grind] at eq
  have l : V^2<K*B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    rw [show K*B*B=K*B^2 by grind];omega
  have r : K*B < 2*V^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    rw [show K*B*B=K*B^2 by grind,Nat.mul_assoc 2];omega
  refine ⟨l,r,?_⟩
  let T:=2*B-D
  have t : T+D=2*B := by unfold T;omega
  have q : K*B^2=V^2*T := by
    have d:=congrArg (fun x=>V^2*x) t
    rw [Nat.mul_add,show V^2*(2*B)=2*(V^2*B) by grind] at d;omega
  have a : B ∣ V*T := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    exact ⟨K*T,by rw [Nat.mul_pow,←Nat.mul_assoc (B^2), Nat.mul_comm (B^2), q, Nat.mul_assoc,←Nat.pow_two]⟩
  have g : B ∣ V*D := by
    have d : B ∣ V*(2*B) := by exact ⟨2*V,by grind⟩
    have u:= Nat.dvd_sub d a
    rw [←Nat.mul_sub,show 2*B-T=D by omega] at u
    exact u
  obtain ⟨c,hc⟩:=g
  rw [Nat.mul_comm B c] at hc
  have cp : 0<c := Nat.pos_of_dvd_of_pos ⟨B,hc⟩ (Nat.mul_pos vp dp)
  refine ⟨c,cp,hc.symm,?_⟩
  apply Nat.mul_right_cancel (Nat.pow_pos bp (n:=2))
  have a1:=congrArg (fun n=>n*D) eq
  have a2:=congrArg (fun n=>n^2) hc
  have a3:=congrArg (fun n=>2*V*B*n) hc
  grind

theorem forcedE (sp : 0<s) (eq : K*(s^2+L)+C^2=2*(S*s)*C) :
    ∃ E : Nat, K*s+E=2*S*C ∧ E*s=K*L+C^2 := by
  have e:=(show (K*s)*s+(K*L+C^2)=(2*S*C)*s by grind)
  have le:=Nat.le_of_mul_le_mul_right (show (K*s)*s≤(2*S*C)*s by omega) sp
  obtain ⟨E,hE⟩:=Nat.exists_eq_add_of_le le
  refine ⟨E,hE.symm,?_⟩
  rw [hE,Nat.add_mul] at e
  omega

theorem csBound (Sp : 0<S) (sp : 0<s) (kp : 0<K)
    (sq : K+s^2*L=S^2) (ls : L<s^2)
    (cb : C*B=S*s*(s^2+L)) (kb : (S*s)^2<K*B) :
    C*s*L<2*K*S := by
  have cp : 0<C := by
    have a:=Nat.mul_pos (Nat.mul_pos Sp sp) (show 0<s^2+L by have:=Nat.pow_pos sp (n:=2);omega)
    exact Nat.pos_of_dvd_of_pos ⟨B,cb.symm⟩ a
  have a:= Nat.mul_lt_mul_of_pos_left kb cp
  rw [show C*(S*s)^2=(C*S)*(S*s) * s by grind,
     show C*(K*B)=K*(C*B) by grind,cb] at a
  have a1 : C*S*s < K*(s^2+L) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=S*s)
    rw [show S*s*(C*S*s)=C*S*(S*s)*s by grind,show S*s*(K*(s^2+L))=K*(S*s*(s^2+L)) by grind]
    exact a
  have a2:=Nat.mul_lt_mul_of_pos_left (show s^2+L<2*s^2 by omega) kp
  have a3 : C*S < 2*K*s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=s)
    rw [show 2*K*s*s=K*(2*s^2) by grind];omega
  have u:= Nat.mul_le_mul_right (s*L) (Nat.le_of_lt a3)
  have v:= Nat.mul_lt_mul_of_pos_left (show s^2*L<S^2 by omega) (show 0<2*K by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=S)
  rw [show C*s*L*S=C*S*(s*L) by grind,show 2*K*S*S=2*K*S^2 by grind]
  rw [show 2*K*s*(s*L)=2*K*(s^2*L) by grind] at u
  omega

#print axioms forcedC
#print axioms forcedE
#print axioms csBound
end Shape32

namespace Shape32
set_option maxHeartbeats 1800000
variable {B V K D C S s L h r : Nat}

theorem moments (Sp : 0<S) (sp : 0<s) (lp : 0<L)
    (sl : s^2*L<S^2) (ls : L<s^2)
    (cb : C*B=S*s*(s^2+L)) (kb : K*B<2*(S*s)^2) :
    B*K*L < 2*S^4 ∧ B^2*C^2*L^3 < 4*S^8 := by
  constructor
  · have a:=Nat.mul_lt_mul_of_pos_right kb lp
    have b:=Nat.mul_lt_mul_of_pos_left sl (Nat.mul_pos (by decide : 0<2) (Nat.pow_pos Sp (n:=2)))
    rw [show K*B*L=B*K*L by grind,show 2*(S*s)^2*L=2*S^2*(s^2*L) by grind] at a
    rw [show 2*S^2*S^2=2*S^4 by grind] at b
    omega
  · have a:=Nat.mul_lt_mul_of_pos_left (show s^2+L<2*s^2 by omega) (Nat.mul_pos Sp sp)
    rw [←cb] at a
    have b := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left a (by decide : 2≠0)) (Nat.pow_pos lp (n:=3))
    have c:=Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left sl (by decide : 3≠0))
      (Nat.mul_pos (by decide : 0<4) (Nat.pow_pos Sp (n:=2)))
    rw [show (C*B)^2*L^3=B^2*C^2*L^3 by grind,show (S*s*(2*s^2))^2*L^3=4*S^2*(s^2*L)^3 by grind] at b
    rw [show 4*S^2*(S^2)^3=4*S^8 by grind] at c
    omega

theorem normalize (sh : S≤h^2) (rl : r*h≤L)
    (q : B*K*L<2*S^4) (w : B^2*C^2*L^3<4*S^8) :
    B*K*r < 2*h^7 ∧ B^2*C^2*r^3 < 4*h^13 := by
  constructor
  · have e:=Nat.pow_le_pow_left sh 4
    have f:=Nat.mul_le_mul_left (B*K) rl
    apply Nat.lt_of_mul_lt_mul_right (a:=h)
    rw [Nat.mul_assoc (B*K),show 2*h^7*h=2*(h^2)^4 by grind];omega
  · have e:=Nat.pow_le_pow_left sh 8
    have f:=Nat.mul_le_mul_left (B^2*C^2) (Nat.pow_le_pow_left rl 3)
    apply Nat.lt_of_mul_lt_mul_right (a:=h^3)
    rw [show B^2*C^2*r^3*h^3=B^2*C^2*(r*h)^3 by grind,
      show 4*h^13*h^3=4*(h^2)^8 by grind];omega

theorem growth (Sp : 0<S) (sp : 0<s) (hp : 0<h) (rp : 0<r) (lp : 0<L)
    (sq : K+s^2*L=S^2) (lq : L^2=4*S*r^2+r^4) (ls : L<s^2)
    (rS : r^2≤S) (sh : S≤h^2) (rl : r*h≤L) (hs : h^2<2*S)
    (db : s^2+L<B)
    (eq : K*B^2+(S*s)^2*(s^2+L)=2*B*(S*s)^2) : B^4<524288*h^23 := by
  have vp:=Nat.mul_pos Sp sp
  obtain ⟨lo,up,C,cp,cb,cd⟩:=forcedC (by omega) vp (by omega) db eq
  have kp : 0<K := by
    by_cases z : K=0
    · rw [z,Nat.zero_mul] at lo;omega
    omega
  obtain ⟨E,ke,es⟩:=forcedE sp cd
  have a:=obstruction Sp rp kp cp rS sq lq ke es (csBound Sp sp kp sq ls cb lo)
  obtain ⟨q,w⟩:=moments Sp sp lp (by omega) ls cb up
  obtain ⟨q1,w1⟩:=normalize sh rl q w
  exact scales hp rp cp kp q1 w1 hs a

#print axioms growth
end Shape32

namespace Shape32
set_option maxHeartbeats 2200000
variable {B y z Y g h s L r S K : Nat}

theorem faceAux (q : B=g*(g+2*Y)) : B^2+g^4=2*B*g^2+4*g^2*Y^2 := by
  rw [q];grind

theorem identity (py : y^2+z^2=Y^2) (gs : B=g*(g+2*Y)) (hs : B=h*(h+2*z))
    (ss : B=s*(s+2*y)) (leq : g^2+L=h^2) :
    (g*h)^2*B^2+(g*h*s)^2*(s^2+L) =
        s^2*L*B^2+2*B*(g*h*s)^2 := by
  have a:=congrArg (fun t=>t*(h*s)^2) (faceAux gs)
  have b:=congrArg (fun t=>t*(g*s)^2) (faceAux hs)
  have c:=congrArg (fun t=>t*(g*h)^2) (faceAux ss)
  have d:=congrArg (fun t=>4*t*(g*h*s)^2) py
  have e:=congrArg (fun t=>s^2*t*B^2) leq
  have f:=congrArg (fun t=>(g*h*s)^2*t) leq
  clear gs hs ss py leq
  grind

theorem kGap (sp : 0<s) (Sp : 0<S) (ld : s^2+L<B)
    (eq : S^2*B^2+(S*s)^2*(s^2+L)=s^2*L*B^2+2*B*(S*s)^2) :
    ∃ K, 0<K ∧ K+s^2*L=S^2 ∧ K*B^2+(S*s)^2*(s^2+L)=2*B*(S*s)^2 := by
  have a:=Nat.mul_lt_mul_of_pos_left ld (Nat.pow_pos (Nat.mul_pos Sp sp) (n:=2))
  rw [show 2*B*(S*s)^2=2*((S*s)^2*B) by grind] at eq
  have b : s^2*L<S^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B^2)
    omega
  obtain ⟨K,hk⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt b)
  refine ⟨K,by omega,by omega,?_⟩
  rw [hk,Nat.add_mul] at eq
  rw [show 2*B*(S*s)^2=2*((S*s)^2*B) by grind];omega

theorem data (gp : 0<g) (rp : 0<r) (gh : g+r=h)
    (hs : h≤s) (leq : g^2+L=h^2) (sl : s^2*L<(g*h)^2) :
    L^2=4*(g*h)*r^2+r^4 ∧ L<s^2 ∧ r^2≤g*h ∧
    g*h≤h^2 ∧ r*h≤L ∧ h^2<2*(g*h) := by
  have gl : L<g^2 := by
    have hh:=Nat.pow_le_pow_left hs 2
    have t:=Nat.mul_le_mul_right L hh
    apply Nat.lt_of_mul_lt_mul_left (a:=h^2)
    rw [Nat.mul_pow,Nat.mul_comm (g^2)] at sl;omega
  have h1 := Nat.mul_le_mul_left g (show g≤h by omega)
  have h2 := Nat.mul_le_mul_right h (show g≤h by omega)
  have h3 := Nat.pow_le_pow_left hs 2
  rw [←Nat.pow_two] at h1 h2
  have u : L=r*(g+h) := by grind
  have v:= Nat.mul_le_mul_left r (show h≤g+h by omega)
  have w:= Nat.mul_le_mul_left r (show r≤h by omega)
  rw [←Nat.pow_two] at w
  exact ⟨by rw [u,←gh];grind,by omega,by omega,h2,by omega,by omega⟩

theorem gapPower (gp : 0<g) (gh : g<h) (hs : h≤s) (sb : 2*s^2<B)
    (py : y^2+z^2=Y^2) (gs : B=g*(g+2*Y)) (hh : B=h*(h+2*z))
    (ss : B=s*(s+2*y)) : B^4 < 524288*h^23 := by
  have a := Nat.pow_lt_pow_left gh (by decide : 2≠0)
  obtain ⟨L,eL⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt a)
  have lp : 0<L := by omega
  obtain ⟨r,er⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt gh)
  have rp : 0<r := by omega
  have hp : 0<h := by omega
  have sp : 0<s := by omega
  have Sp := Nat.mul_pos gp hp
  have db : s^2+L<B := by have:=Nat.pow_le_pow_left hs 2;omega
  obtain ⟨K,kp,sq,w⟩:=kGap sp Sp db (identity py gs hh ss eL.symm)
  obtain ⟨lq,ls,rS,sh,rl,hs⟩:=data gp rp er.symm hs eL.symm (by omega)
  exact growth Sp sp hp rp lp sq lq ls rS sh rl hs db w

#print axioms gapPower
end Shape32

namespace Shape32
set_option maxHeartbeats 2000000
variable {b c z y x g h s Y R U V a : Nat}

theorem gap (bp : 0<b) (eq : b^2+y^2=x^2) :
    ∃ g : Nat, 0<g ∧ g≤b ∧ b^2=g*(g+2*y) := by
  have p:=Nat.pow_pos bp (n:=2)
  have lt:=bySq (show y^2<x^2 by omega)
  obtain ⟨g,hg⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have ge : b^2=g*(g+2*y) := by rw [hg] at eq;grind
  have gb : g≤b := by
    apply Nat.le_of_not_gt
    intro h
    have z:=Nat.pow_lt_pow_left h (by decide : 2≠0)
    have q:=Nat.mul_le_mul_left g (show g≤g+2*y by omega)
    rw [←Nat.pow_two,←ge] at q
    omega
  exact ⟨g,by omega,gb,ge⟩

theorem gapLT (gp : 0<g) (eq : b^2=g*(g+2*z)) (eq' : b^2=h*(h+2*y))
    (lt : y<z) : g<h := by
  apply Nat.lt_of_not_ge
  intro h1
  have c:=Nat.mul_lt_mul_of_pos_left (show h+2*y<g+2*z by omega) gp
  have d:=Nat.mul_le_mul_right (h+2*y) h1
  omega

theorem gapLE (gp : 0<g) (eq : b^2=g*(g+2*z)) (eq' : b^2=h*(h+2*y))
    (lt : y≤z) : g≤h := by
  apply Nat.le_of_not_gt
  intro h1
  have c:=Nat.mul_lt_mul_of_pos_left (show h+2*y<g+2*z by omega) gp
  have d:=Nat.mul_le_mul_right (h+2*y) (Nat.le_of_lt h1)
  omega

theorem fromGap (zp : 0<z) (hp : 0<h)
    (hh : b^2=h*(h+2*z)) (q : (b^2)^4 < 524288*h^23) :
    16*z^23 < b^38 := by
  have t : 2*h*z < b^2 := by
    rw [hh,Nat.mul_add,show h*(2*z)=2*h*z by grind]
    have := Nat.mul_pos hp hp
    omega
  have a:=Nat.mul_lt_mul_of_pos_left q (Nat.mul_pos (by decide : 0<16) (Nat.pow_pos zp (n:=23)))
  have u:=Nat.pow_lt_pow_left t (by decide : 23≠0)
  rw [show 16*z^23*(524288*h^23)=(2*h*z)^23 by rw [Nat.mul_pow,Nat.mul_pow];grind] at a
  apply Nat.lt_of_mul_lt_mul_right (a:=(b^2)^4)
  rw [show b^38*(b^2)^4=(b^2)^23 by rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul]]
  exact Nat.lt_trans a u

/-- In any perfect cuboid, with edges ordered b ≤ y ≤ z,
the shortest edge b satisfies b^38 > 16 z^23. No primitivity,
factorization hypothesis or computation is needed. -/
theorem shortest (bp : 0<b) (byy : b≤y) (yz : y≤z)
    (bY : b^2+y^2=U^2) (bZ : b^2+z^2=V^2) (py : y^2+z^2=Y^2)
    (box : b^2+y^2+z^2=R^2) :
    16*z^23 < b^38 := by
  have bR : b^2+Y^2=R^2 := by rw [←py,←Nat.add_assoc,box]
  have zy:=bySq (show z^2<Y^2 by have:=Nat.pow_pos (show 0<y by omega) (n:=2);omega)
  obtain ⟨g,gp,_,gg⟩:=gap bp bR
  obtain ⟨h,hp,_,hh⟩:=gap bp bZ
  obtain ⟨s,sp,sb,ss⟩:=gap bp bY
  have gh:=gapLT gp gg hh zy
  have hs:=gapLE hp hh ss yz
  have q : 2*s^2<b^2 := by
    have a:=Nat.mul_lt_mul_of_pos_left (show 2*s<s+2*y by omega) sp
    rw [show s*(2*s)=2*s^2 by grind,←ss] at a
    exact a
  exact fromGap (by omega) hp hh (gapPower gp gh hs q py gg hh ss)

#print axioms shortest
end Shape32

namespace Shape32
set_option maxHeartbeats 1300000
variable {b c x y z X R : Nat}

def Aspect (b X c : Nat) :=
  ∃ m M : Nat, 0<m ∧ m≤X ∧ m≤b ∧ X≤M ∧ b≤M ∧ c≤M ∧ 16*M^23<m^38

theorem envelope (bp : 0<b) (xp : 0<X) (bc : b≤c)
    (bx : X^2+b^2=x^2) (cx : X^2+c^2=y^2) (bz : b^2+c^2=z^2)
    (box : X^2+b^2+c^2=R^2) :
    Aspect b X c := by
  by_cases h : X≤b
  · exact ⟨X,c,xp,Nat.le_refl _,h,Nat.le_trans h bc,bc,Nat.le_refl _,
      shortest xp h bc bx cx bz box⟩
  have bx' : b^2+X^2=x^2 := by rw [Nat.add_comm,bx]
  by_cases g : X≤c
  · have abc : b^2+X^2+c^2=R^2 := by rw [Nat.add_comm (b^2),box]
    exact ⟨b,c,bp,by omega,Nat.le_refl _,g,bc,Nat.le_refl _,
      shortest bp (by omega) g bx' bz cx abc⟩
  have abc : b^2+c^2+X^2=R^2 := by rw [Nat.add_comm _ (X^2),←Nat.add_assoc,box]
  have cx' : c^2+X^2=y^2 := by rw [Nat.add_comm,cx]
  exact ⟨b,X,bp,by omega,Nat.le_refl _,Nat.le_refl _,by omega,by omega,
    shortest bp bc (by omega) bz bx' cx' abc⟩

theorem ratios (env : Aspect b X c) :
    4398046511104*X^23 < (2*b)^38 ∧ 524288*(2*c)^23 < (2*b)^38 ∧
    (2*c)^23 < 524288*X^38 := by
  obtain ⟨m,M,_,mx,mb,xM,_,cM,q⟩:=env
  have a:=Nat.pow_le_pow_left mx 38
  have d:=Nat.pow_le_pow_left mb 38
  have e:=Nat.pow_le_pow_left xM 23
  have f:=Nat.pow_le_pow_left cM 23
  rw [Nat.mul_pow,Nat.mul_pow,show (2:Nat)^23=8388608 by decide,
    show (2:Nat)^38=274877906944 by decide]
  omega

#print axioms envelope
#print axioms ratios
end Shape32

namespace Shape32
set_option maxHeartbeats 2000000
variable {b c X R z d f m M t : Nat}

theorem minGap (mp : 0<m) (mb : m≤b) (mx : m≤X)
    (e : X^2=d*(d+2*b)) (eq : X=d+t) : 7*m<12*t := by
  have id : 2*b*d=2*t*d+t^2 := by rw [eq] at e;grind
  apply Nat.lt_of_not_ge
  intro bad
  have a : 5*m≤12*d := by omega
  have d2:=Nat.mul_le_mul (show 10*m≤24*b-24*t by omega) a
  have f1:=Nat.pow_le_pow_left bad 2
  rw [Nat.sub_mul,show 24*b*(12*d)=144*(2*b*d) by grind,
    show 24*t*(12*d)=144*(2*t*d) by grind,show 10*m*(5*m)=50*m^2 by grind] at d2
  rw [show (12*t)^2=144*t^2 by grind,show (7*m)^2=49*m^2 by grind] at f1
  have := Nat.pow_pos mp (n:=2)
  omega

theorem maxPlus (Mp : 0<M) (bM : b≤M) (cM : c≤M) (xM : X≤M)
    (tri : b^2+c^2=z^2) (hyp : X^2+z^2=R^2) :
    20*(z+R)<63*M := by
  have a:=Nat.pow_le_pow_left bM 2
  have b':=Nat.pow_le_pow_left cM 2
  have c':=Nat.pow_le_pow_left xM 2
  have h:=Nat.pow_pos Mp (n:=2)
  have p : 12*z<17*M := by
    apply bySq;rw [Nat.mul_pow,Nat.mul_pow];omega
  have q : 15*R<26*M := by
    apply bySq;rw [Nat.mul_pow,Nat.mul_pow];omega
  omega

theorem lastCap (mx : m≤X) (fm : 20*X^2<63*f*M)
    (ineq : 16*M^23<m^38) : 5^23*X^8 < (14*f)^23 := by
  have p:=Nat.pow_lt_pow_left fm (by decide : 23≠0)
  have q:=Nat.lt_of_lt_of_le ineq (Nat.pow_le_pow_left mx 38)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,←Nat.pow_mul] at p
  have u := Nat.mul_le_mul_left (63^23*f^23) (Nat.le_of_lt q)
  have c : 5^23*63^23 < 16*20^23*14^23 := by decide
  have a := Nat.mul_le_mul_right (f^23*X^38) (Nat.le_of_lt c)
  have w : 16*20^23*X^38*(5^23*X^8)<16*20^23*X^38*((14*f)^23) := by
    calc
      _ = (16*5^23)*(20^23*X^(2*23)) := by grind
      _ < (16*5^23)*(63^23*f^23*M^23) :=
         Nat.mul_lt_mul_of_pos_left p (by decide)
      _ = 5^23*((63^23*f^23)*(16*M^23)) := by grind
      _ ≤ 5^23*((63^23*f^23)*X^38) := Nat.mul_le_mul_left _ u
      _ = 5^23*63^23*(f^23*X^38) := by grind
      _ ≤ 16*20^23*14^23*(f^23*X^38) := a
      _ = _ := by rw [Nat.mul_pow];grind
  exact Nat.lt_of_mul_lt_mul_left w

theorem firstCap (xM : X≤M) (lt : 7*m<12*t)
    (ineq : 16*M^23<m^38) : 5^38*X^23<(8*t)^38 := by
  have p:=Nat.pow_lt_pow_left lt (by decide : 38≠0)
  have q:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left xM 23)) ineq
  rw [Nat.mul_pow,Nat.mul_pow] at p
  have c : 5^38*12^38 ≤ 16*7^38*8^38 := by decide
  have w : 12^38*(5^38*X^23) < 12^38*((8*t)^38) := by
    calc
      _ = 5^38*12^38 * X^23 := by grind
      _ ≤ 16*7^38*8^38 * X^23 := Nat.mul_le_mul_right _ c
      _ = 8^38*(7^38*(16*X^23)) := by grind
      _ < 8^38*(7^38*m^38) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left q (by decide)) (by decide)
      _ ≤ 8^38*(12^38*t^38) := Nat.mul_le_mul_left _ (Nat.le_of_lt p)
      _ = _ := by rw [Nat.mul_pow];grind
  exact Nat.lt_of_mul_lt_mul_left w

theorem gapBand (env : Aspect b X c) (dx : d<X)
    (eq : X^2=d*(d+2*b)) (ft : X^2=f*(f+2*z))
    (tri : b^2+c^2=z^2) :
    5^23*X^8 < (14*f)^23 ∧ 5^38*X^23 < (8*(X-d))^38 := by
  obtain ⟨m,M,mp,mx,mb,xM,bM,cM,t⟩:=env
  have v:=minGap mp mb mx eq (show X=d+(X-d) by omega)
  have w : X^2+z^2=(f+z)^2 := by rw [ft];grind
  have p:=maxPlus (by omega) bM cM xM tri w
  have fp : 0<f := Nat.pos_of_dvd_of_pos ⟨f+2*z,ft⟩ (Nat.pow_pos (by omega))
  have l:=Nat.mul_lt_mul_of_pos_left p fp
  rw [show f*(20*(z+(f+z)))=20*(f*(f+2*z)) by grind,←ft,show f*(63*M)=63*f*M by grind] at l
  exact ⟨lastCap mx l t,firstCap xM v t⟩

#print axioms gapBand
end Shape32

namespace Shape32
set_option maxHeartbeats 1600000

def Band (X d f u v : Nat) :=
  5^23*X^8 < (14*f)^23 ∧ 5^38*X^23 < (8*(X-d))^38 ∧
  2^42*X^23 < u^38 ∧ 2^19*v^23 < u^38 ∧ v^23 < 2^19*X^38

theorem gapVal (X d : Nat) (dx : d<X) (dvd : d ∣ X^2) :
    0<X^2/d-d ∧ X^2=d*(d+(X^2/d-d)) := by
  have e:=Nat.mul_div_cancel' dvd
  have lo : d<X^2/d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [←Nat.pow_two,e];exact Nat.pow_lt_pow_left dx (by decide)
  exact ⟨by omega,by rw [show d+(X^2/d-d)=X^2/d by omega,e]⟩

theorem recover (X d e f b c z : Nat) (fp : 0<f) (fe : f<e) (ed : e≤d) (dx : d<X)
    (bq : X^2=d*(d+2*b)) (cq : X^2=e*(e+2*c))
    (zq : X^2=f*(f+2*z)) (tri : b^2+c^2=z^2) :
    Band X d f (2*b) (2*c) := by
  have bp : 0<b := by
    by_cases a : b=0
    · simp [a,←Nat.pow_two] at bq
      have :=Nat.pow_lt_pow_left dx (by decide : 2≠0)
      omega
    omega
  have bc : b≤c := by
    apply Nat.le_of_not_gt
    intro cb
    have a:=Nat.mul_lt_mul_of_pos_left (show e+2*c<d+2*b by omega) (show 0<e by omega)
    have v:=Nat.mul_le_mul_right (d+2*b) ed
    omega
  have x : X^2+b^2=(d+b)^2 := by rw [bq];grind
  have y : X^2+c^2=(e+c)^2 := by rw [cq];grind
  have r : X^2+b^2+c^2=(f+z)^2 := by rw [Nat.add_assoc,tri,zq];grind
  have env:=envelope bp (by omega) bc x y tri r
  obtain ⟨a,t⟩:=gapBand env dx bq zq tri
  exact ⟨a,t,ratios env⟩

/-- Directly in the complementary-divisor variables. Even omitting
primitivity, oddness of X, the e/f ratio, and all prime-power conditions,
and requiring only 2 rather than 4 to divide u,v, the band is compulsory. -/
theorem triangle (X d e f : Nat) (fp : 0<f) (fe : f<e) (ed : e≤d) (dx : d<X)
    (dd : d ∣ X^2) (de : e ∣ X^2) (df : f ∣ X^2) :
    let u := X^2/d-d
    let v := X^2/e-e
    let w := X^2/f-f
    2 ∣ u → 2 ∣ v → u^2+v^2=w^2 → Band X d f u v := by
  dsimp only
  rintro ⟨b,hb⟩ ⟨c,hc⟩ t
  have zd : 2 ∣ X^2/f-f := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [←t,hb,hc,Nat.mul_pow,Nat.mul_pow,←Nat.mul_add]
    exact Nat.dvd_mul_right _ _
  obtain ⟨z,hz⟩:=zd
  rw [hb,hc,hz,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.mul_add] at t
  have tr:=Nat.mul_left_cancel (by decide : 0<(2:Nat)^2) t
  have a:=(gapVal X d dx dd).2
  have h:=(gapVal X e (by omega) de).2
  have w:=(gapVal X f (by omega) df).2
  rw [hb] at a
  rw [hc] at h
  rw [hz] at w
  rw [hb,hc]
  exact recover X d e f b c z fp fe ed dx a h w tr

#print axioms triangle
end Shape32

namespace Shape32

/-- Byte-identical text of H2 in the frozen companion reduction;
no original OMA statement or proof is assumed. -/
def H2 : Prop :=
  ∀ X d e f : Nat, X%2=1 →
    0<f → f<e → e≤d → d<X → e^2<2*f^2 →
    d ∣ X^2 → e ∣ X^2 → f ∣ X^2 →
    let u := X^2/d-d
    let v := X^2/e-e
    let w := X^2/f-f
    4 ∣ u → 4 ∣ v → Nat.gcd (Nat.gcd X (u/2)) (v/2)=1 →
    (∀ Y : Nat, Y=X ∨ Y=u/4 ∨ Y=v/4 →
      ∀ p i Q : Nat, 1<p → (∀ t : Nat, t ∣ p → t=1 ∨ t=p) →
        0<i → Y=p^i*Q → ¬p ∣ Q → (p^i)^10<68*Y^6) →
    u^2+v^2≠w^2

/-- The remaining problem after imposing all five geometric bounds. -/
def H2Band : Prop :=
  ∀ X d e f : Nat, X%2=1 →
    0<f → f<e → e≤d → d<X → e^2<2*f^2 →
    d ∣ X^2 → e ∣ X^2 → f ∣ X^2 →
    let u := X^2/d-d
    let v := X^2/e-e
    let w := X^2/f-f
    4 ∣ u → 4 ∣ v → Nat.gcd (Nat.gcd X (u/2)) (v/2)=1 →
    (∀ Y : Nat, Y=X ∨ Y=u/4 ∨ Y=v/4 →
      ∀ p i Q : Nat, 1<p → (∀ t : Nat, t ∣ p → t=1 ∨ t=p) →
        0<i → Y=p^i*Q → ¬p ∣ Q → (p^i)^10<68*Y^6) →
    Band X d f u v → u^2+v^2≠w^2

/-- Exact scope check: the bounds discard no possible solution to H2.
In particular, H2Band is NOT asserted. -/
theorem bandEquivalence : H2 ↔ H2Band := by
  constructor
  · intro H X d e f odd fp fe ed dx le dd de df
    dsimp only
    intro a b p q _
    exact H X d e f odd fp fe ed dx le dd de df a b p q
  · intro H X d e f odd fp fe ed dx le dd de df
    dsimp only
    intro a b p q t
    have z := triangle X d e f fp fe ed dx dd de df
      (Nat.dvd_trans (by decide : 2 ∣ 4) a) (Nat.dvd_trans (by decide : 2 ∣ 4) b) t
    exact H X d e f odd fp fe ed dx le dd de df a b p q z t

#print axioms bandEquivalence
end Shape32
