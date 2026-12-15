import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false

notation "ℕ" => Nat
def Odd (a : Nat) := ∃ k, a = 2 * k + 1
namespace Nat
def Prime (p : Nat) := 1 < p ∧ ∀ n, n∣p → n=1 ∨ n=p
theorem Prime.pos {p : Nat} (a : p.Prime) : 0<p := by have := a.1; omega
theorem Prime.one_lt {p : Nat} (a : p.Prime) : 1<p := a.1
theorem Prime.dvd_mul {p a b : Nat} (h : Prime p) : p ∣ a*b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro e
    rcases h.2 _ (gcd_dvd_left p a) with u | u
    · exact .inr ((coprime_iff_gcd_eq_one.mpr u).dvd_of_dvd_mul_left e)
    · exact .inl (u ▸ gcd_dvd_right p a)
  · rintro (e|e)
    · exact Nat.dvd_mul_right_of_dvd e b
    · exact Nat.dvd_mul_left_of_dvd e a
theorem Prime.dvd_of_dvd_pow {p m n : Nat} (a : p.Prime) (h : p ∣ m ^ n) : p ∣ m := by
  induction n with
  | zero =>
    rw [Nat.pow_zero] at h
    have := Nat.le_of_dvd (show 0<1 by decide) h
    have := a.one_lt
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    exact (a.dvd_mul.mp h).elim ih id
theorem Prime.eq_one_or_self_of_dvd {p : ℕ} (pp : p.Prime) (m : ℕ) (hm : m ∣ p) :
    m = 1 ∨ m = p := pp.2 m hm
theorem exists_prime_and_dvd {n : ℕ} (hn : n ≠ 1) : ∃ p, Prime p ∧ p ∣ n := by
  have two : Prime 2 := by
    refine ⟨by decide,?_⟩
    intro u d
    have := Nat.le_of_dvd (by decide) d
    have := Nat.pos_of_dvd_of_pos d (by decide)
    omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n; exact ⟨2,two,Nat.dvd_zero _⟩
    by_cases h : n.Prime
    · exact ⟨n,h,Nat.dvd_refl _⟩
    apply Classical.byContradiction; intro no; apply h; refine ⟨by omega,?_⟩
    intro u d
    by_cases u1 : u=1
    · exact .inl u1
    have := Nat.le_of_dvd (show 0<n by omega) d
    by_cases e : n=u
    · exact .inr e.symm
    obtain ⟨p,pp,hp⟩ := ih u (by omega) u1
    exact False.elim (no ⟨p,pp,Nat.dvd_trans hp d⟩)
end Nat
namespace Rank11


theorem minimal {F : Nat → Prop} (m : Nat) (fm : F m) :
    ∃ r : Nat, r≤m ∧ F r ∧ ∀ k, F k → r≤k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∀ k, F k → m≤k
    · exact ⟨m,Nat.le_refl _,fm,h⟩
    · apply Classical.byContradiction
      intro no
      apply h
      intro k fk
      by_cases rel : m≤k
      · exact rel
      obtain ⟨r,e,f,g⟩ := ih k (by omega) fk
      exact (no ⟨r,by omega,f,g⟩).elim


theorem eqSub {a b p : Nat} (h : b≤a) : a%p=b%p ↔ p∣a-b := by
  rw [←Int.natCast_dvd_natCast,Int.natCast_sub h,Int.dvd_iff_emod_eq_zero,
    ←Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.natCast_emod,←Int.natCast_emod,
    Int.natCast_inj]

theorem modCancel {a b x p : Nat} (hp : p.Prime) (nx : ¬p∣x)
    (eq : a*x%p=b*x%p) : a%p=b%p := by
  have one {i j : Nat} (h : j≤i) (e : i*x%p=j*x%p) : i%p=j%p := by
    rw [eqSub (Nat.mul_le_mul_right _ h),←Nat.sub_mul] at e
    exact (eqSub h).mpr ((hp.dvd_mul.mp e).resolve_right nx)
  by_cases h : b≤a
  · exact one h eq
  · exact (one (by omega) eq.symm).symm

theorem fermat36 {p x : Nat} (hp : p.Prime) (nx : ¬p∣x) :
    x^(p-1)%p=1 := by
  let f := fun i : Nat => i*x%p
  let L := List.range' 1 (p-1)
  have rg (a) : a∈L ↔ 1≤a ∧ a<p := by
    rw [List.mem_range']
    constructor
    · rintro ⟨i,hi,hi'⟩
      omega
    · intro ea
      exact ⟨a-1,by omega,by omega⟩
  have small {i} (hi : i∈L) : ¬p∣i := by
    intro d
    have := (rg i).mp hi
    have := Nat.le_of_dvd (by omega) d
    omega
  have sub : L.map f ⊆ L := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have nz : i*x%p≠0 := fun u => (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero u)).elim (small hi) nx
    exact (rg _).mpr ⟨Nat.pos_of_ne_zero nz,Nat.mod_lt _ hp.pos⟩
  have nd : L.Nodup := List.nodup_range'
  have nd2 : (L.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb n e
    have t : a%p=b%p := modCancel hp nx e
    rw [Nat.mod_eq_of_lt ((rg a).mp ha).2,Nat.mod_eq_of_lt ((rg b).mp hb).2] at t
    exact n t
  have per : (L.map f).Perm L := by
    apply (List.perm_ext_iff_of_nodup nd2 nd).mpr
    intro a
    refine ⟨fun h => sub h,?_⟩
    intro ha
    apply Classical.byContradiction
    intro hb
    have n := List.nodup_cons.mpr ⟨hb,nd2⟩
    have u := n.length_le_of_subset (show a::L.map f ⊆ L by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact ha
      · exact sub h)
    rw [List.length_cons,List.length_map] at u
    omega
  have prod {s t : List Nat} (u : s.Perm t) : s.prod=t.prod := by
    induction u with
    | nil => rfl
    | cons _ _ ih => rw [List.prod_cons,List.prod_cons,ih]
    | swap => rw [List.prod_cons,List.prod_cons,List.prod_cons,List.prod_cons,Nat.mul_left_comm]
    | trans _ _ ih jh => exact ih.trans jh
  have mapProd (l : List Nat) : (l.map f).prod%p = x^l.length*l.prod%p := by
    induction l with
    | nil => rw [List.map_nil,List.prod_nil,List.length_nil,Nat.pow_zero,Nat.mul_one]
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,List.prod_cons,Nat.pow_succ]
      change (a*x%p)*_%p=_
      rw [Nat.mod_mul_mod,Nat.mul_mod,ih,Nat.mul_mod_mod,Nat.mod_mul_mod]
      congr 1
      grind only
  have clean (l : List Nat) (d : l ⊆ L) : ¬p∣l.prod := by
    induction l with
    | nil =>
      rw [List.prod_nil]
      intro h
      have := Nat.le_of_dvd (by decide) h
      have := hp.one_lt
      omega
    | cons a l ih =>
      intro h
      rw [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with da|dl
      · exact small (d (List.mem_cons.mpr (.inl rfl))) da
      · exact ih (fun _ hh => d (List.mem_cons.mpr (.inr hh))) dl
  have u := mapProd L
  rw [prod per,show L.length=p-1 from List.length_range'] at u
  have t := modCancel hp (clean L (fun _ v => v))
    (show x^(p-1)*L.prod%p=1*L.prod%p by rw [Nat.one_mul,u])
  rw [Nat.mod_eq_of_lt hp.one_lt] at t
  exact t


theorem fermatSub {p x : Nat} (hp : p.Prime) (nx : ¬p∣x) (xp : 1≤x) :
    p∣x^(p-1)-1 := by
  apply (eqSub (Nat.pow_pos xp)).mp
  rw [fermat36 hp nx,Nat.mod_eq_of_lt hp.one_lt]



theorem periodPrime {a x k : Nat} (ha : a.Prime) (hk : k.Prime) (xp : 1≤x)
    (new : ¬ a∣x-1) (old : a∣x^k-1) : k ∣ a-1 := by
  have nx : ¬a∣x := by
    intro d
    have u := Nat.pow_dvd_pow x (show 1≤k by have := hk.one_lt;omega)
    rw [Nat.pow_one] at u
    have := Nat.le_of_dvd (by decide)
      ((Nat.dvd_sub_iff_right (Nat.pow_pos xp) (Nat.dvd_trans d u)).mp old)
    have := ha.one_lt
    omega
  obtain ⟨i,_,⟨ip,di⟩,first⟩ := minimal (F:=fun j => 0<j ∧ a∣x^j-1) k ⟨hk.pos,old⟩
  have period (n : Nat) (dn : a∣x^n-1) : i∣n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases z : n=0
      · rw [z];exact Nat.dvd_zero _
      have lb := first n ⟨by omega,dn⟩
      have yr : 1≤x^(n-i) := Nat.pow_pos xp
      have g := Nat.dvd_mul_right_of_dvd di (x^(n-i))
      rw [Nat.sub_mul,←Nat.pow_add,Nat.add_sub_of_le lb,Nat.one_mul] at g
      have yx : x^(n-i)≤x^n := Nat.pow_le_pow_right xp (Nat.sub_le ..)
      have f := Nat.dvd_sub dn g
      rw [show x^n-1-(x^n-x^(n-i))=x^(n-i)-1 by omega] at f
      have j := Nat.dvd_add (Nat.dvd_refl i) (ih (n-i) (by omega) f)
      rwa [Nat.add_sub_of_le lb] at j
  rcases hk.eq_one_or_self_of_dvd i (period k old) with ei|ei
  · rw [ei,Nat.pow_one] at di
    exact (new di).elim
  · rw [←ei]; exact period _ (fermatSub ha nx xp)



theorem extract {r n : Nat} (hr : 1<r) (hn : 0<n) :
    ∃ e d : Nat, n=r^e*d ∧ ¬r∣d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : r∣n
    · obtain ⟨m,rfl⟩ := v
      have hm : 0<m := by
        by_cases u : m=0
        · rw [u,Nat.mul_zero] at hn
          omega
        omega
      obtain ⟨e,d,h,g⟩ := ih m
        (by have := Nat.mul_lt_mul_of_pos_right hr hm; rw [Nat.one_mul] at this;exact this) hm
      exact ⟨e+1,d,by rw [h,Nat.pow_succ,Nat.mul_comm (r^e) r,Nat.mul_assoc],g⟩
    · exact ⟨0,n,by rw [Nat.pow_zero,Nat.one_mul],v⟩

theorem cop {a q : Nat} (hq : q.Prime) (z : ¬q∣a) : a.Coprime q := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right a q) with h|h
  · exact h
  · exact (z (h ▸ Nat.gcd_dvd_left a q)).elim


theorem ppunit {p q : Nat} (hp : p.Prime) (hq : q.Prime) (h : p≠q) : ¬p∣q :=
  fun d => (hq.eq_one_or_self_of_dvd p d).elim (by have := hp.one_lt; omega) h

theorem trial (p b : Nat) (lp : 1<p) (up : p<b*b)
    (test : ∀ i : Fin b, i.val∣p → i.val=1 ∨ i.val=p) : p.Prime := by
  refine ⟨lp,?_⟩
  intro u d
  by_cases sm : u<b
  · exact test ⟨u,sm⟩ d
  obtain ⟨v,ev⟩ := d
  have lv : v<b := by
    by_cases g : b≤v
    · have := Nat.mul_le_mul (show b≤u by omega) g
      omega
    omega
  rcases test ⟨v,lv⟩ (by rw [ev];exact Nat.dvd_mul_left _ _) with z|z
  · change v=1 at z
    rw [z,Nat.mul_one] at ev
    exact .inr ev.symm
  · change v=p at z
    rw [z] at ev
    exact .inl (Nat.eq_of_mul_eq_mul_right (show 0<p by omega) (by rw [Nat.one_mul];exact ev.symm))
theorem p2 : Nat.Prime 2 := trial _ 2 (by decide) (by decide) (by decide)
theorem p3 : Nat.Prime 3 := trial _ 2 (by decide) (by decide) (by decide)
theorem p5 : Nat.Prime 5 := trial _ 3 (by decide) (by decide) (by decide)
theorem p7 : Nat.Prime 7 := trial _ 3 (by decide) (by decide) (by decide)
theorem p11 : Nat.Prime 11 := trial _ 4 (by decide) (by decide) (by decide)
theorem p13 : Nat.Prime 13 := trial _ 4 (by decide) (by decide) (by decide)
theorem p17 : Nat.Prime 17 := trial _ 5 (by decide) (by decide) (by decide)
theorem p19 : Nat.Prime 19 := trial _ 5 (by decide) (by decide) (by decide)
theorem p31 : Nat.Prime 31 := trial _ 6 (by decide) (by decide) (by decide)
theorem p61 : Nat.Prime 61 := trial _ 8 (by decide) (by decide) (by decide)
theorem p1093 : Nat.Prime 1093 := trial _ 34 (by decide) (by decide) (by decide)

/- Elementary σ data supplied later by sigma 1 in Mathlib. -/
def S (p i : Nat) : Nat := (p^(i+1)-1)/(p-1)

structure Laws (F : Nat → Nat) : Prop where
  one : F 1 = 1
  pos : ∀ {n}, 0<n → 0<F n
  mul : ∀ {x y}, Nat.Coprime x y → F (x*y) = F x * F y
  geom : ∀ {p i}, Nat.Prime p → F (p^i) * (p-1) = p^(i+1)-1

variable {F : Nat → Nat}

theorem Laws.eval (f : Laws F) {p i} (hp : Nat.Prime p) : F (p^i)=S p i := by
  rw [S,←f.geom hp,Nat.mul_div_cancel]
  have := hp.one_lt
  omega

theorem Laws.step (f : Laws F) {p : Nat} (hp : p.Prime) (i : Nat) : F (p^(i+1)) = p*F (p^i)+1 := by
  have a := f.geom (i:=i+1) hp
  have b := f.geom (i:=i) hp
  have := hp.one_lt
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0<p-1)
  rw [a,Nat.add_mul,Nat.mul_assoc,b,Nat.one_mul,Nat.pow_succ p (i+1)]
  have u := Nat.pow_pos hp.pos (n:=i+1)
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm p (p^(i+1))]
  have h := Nat.mul_le_mul_right p u
  rw [Nat.one_mul] at h
  omega

theorem Laws.odd (f : Laws F) {x} (hx : 0<x) (odd : ¬2∣x) :
    ¬2∣F (x^2) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases o : x=1
    · rw [o,Nat.one_pow,f.one];decide
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd o
    obtain ⟨k,y,e,ny⟩ := extract hp.one_lt hx
    have n : ¬2∣p := fun g => odd (Nat.dvd_trans g d)
    have kpos : 0<k := by
      by_cases z : k=0
      · rw [e,z,Nat.pow_zero,Nat.one_mul] at d
        exact (ny d).elim
      omega
    have yp : 0<y := Nat.pos_of_dvd_of_pos (by rw [e]; exact Nat.dvd_mul_left _ _) hx
    have yl : y<x := by
      have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hp.one_lt
        (Nat.le_self_pow (by omega : k≠0) p)) yp
      rw [Nat.one_mul] at this
      exact e.symm ▸ this
    have iy := ih y yl yp (fun d => odd (e ▸ Nat.dvd_mul_left_of_dvd d (p^k)))
    rw [e,Nat.mul_pow,f.mul (((cop hp ny).symm.pow_left k).pow 2 2),←Nat.pow_mul]
    intro g
    have z := (p2.dvd_mul.mp g).resolve_right iy
    have b (j : Nat) : F (p^(j*2))%2=1 := by
      induction j with
      | zero => rw [Nat.zero_mul,Nat.pow_zero,f.one]
      | succ j ih =>
        have u : p%2=1 := by omega
        rw [Nat.succ_mul,f.step hp,f.step hp,Nat.add_mod,Nat.mul_mod,u,Nat.add_mod (p*F _),
            Nat.mul_mod p,u,ih]
    exact (by have := b k;omega)

end Rank11

namespace Rank11

variable {F : Nat → Nat}

theorem peel (f : Laws F) {p n : Nat} (hp : p.Prime) (hn : 0<n) :
    ∃ k y : Nat, 0<y ∧ ¬p∣y ∧ n=p^k*y ∧ F n=F (p^k)*F y ∧
      F (n^2)=F (p^(k*2))*F (y^2) := by
  obtain ⟨k,y,h,ny⟩ := extract hp.one_lt hn
  have co := (cop hp ny).symm.pow_left k
  rw [h] at hn ⊢
  exact ⟨k,y,Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left _ _) hn,ny,rfl,f.mul co,
    by rw [Nat.mul_pow,f.mul (co.pow 2 2),←Nat.pow_mul]⟩

/-- Upper bound w/L on 1−B/A; only arithmetic over naturals is used. -/
def Fee (L w A B : Nat) : Prop := L*A ≤ L*B + w*A

theorem Fee.change {L w A B U v : Nat} (h : Fee L w A B) (lp : 0<L)
    (weight : U*w ≤ L*v) : Fee U v A B := by
  unfold Fee at *
  have t := Nat.mul_le_mul_left U h
  rw [Nat.mul_add,Nat.mul_left_comm U L A,Nat.mul_left_comm U L B,←Nat.mul_assoc U w] at t
  apply Nat.le_of_mul_le_mul_left _ lp
  rw [Nat.mul_add,←Nat.mul_assoc L v]
  exact Nat.le_trans t (Nat.add_le_add_left (Nat.mul_le_mul_right _ weight) _)

theorem Fee.join {A B C D L u v : Nat} (x : Fee L u A B)
    (y : Fee L v C D) (ba : B≤A) : Fee L (u+v) (A*C) (B*D) := by
  unfold Fee at *
  have x1 := Nat.mul_le_mul_right C x
  have y1 := Nat.mul_le_mul_right B y
  have e := Nat.mul_le_mul_left (v*C) ba
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc L,Nat.mul_assoc u] at x1
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc L,Nat.mul_comm C B,Nat.mul_comm D B] at y1
  rw [Nat.add_mul,Nat.mul_comm A C,←Nat.mul_assoc v C,Nat.mul_comm C A]
  omega

theorem Laws.local (f : Laws F) {p k : Nat} (hp : p.Prime) :
    p^k * F (p^k) ≤ F (p^(k*2)) ∧
    Fee (p^(k+1)) 1 (F (p^(k*2))) (p^k * F (p^k)) := by
  have u := hp.one_lt
  have v : 0<p-1 := by omega
  have a := f.geom (i:=k*2) hp
  have b := f.geom (i:=k) hp
  have lo := Nat.pow_pos hp.pos (n:=k)
  have le := Nat.pow_pos hp.pos (n:=k+1)
  have e : F (p^(k*2)) * (p-1) = p^k*F (p^k)*(p-1)+(p^k-1) := by
    rw [a,Nat.mul_assoc,b,Nat.mul_sub,Nat.mul_one,←Nat.pow_add,
       show k+k.succ=k*2+1 by omega]
    have := Nat.mul_le_mul_left (p^k) le
    rw [Nat.mul_one,←Nat.pow_add,show k+(k+1)=k*2+1 by omega] at this
    omega
  constructor
  · exact Nat.le_of_mul_le_mul_right (by rw [e];omega) v
  · unfold Fee
    apply Nat.le_of_mul_le_mul_right _ v
    have g : p^(k+1)*(p^k-1)≤F (p^(k*2))*(p-1) := by
      rw [a,Nat.mul_sub,Nat.mul_one,←Nat.pow_add,show k+1+k=k*2+1 by omega]
      omega
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc (p^(k+1)),Nat.one_mul,e,Nat.mul_add]
    omega

def Large (p n : Nat) : Prop := ∀ q, Nat.Prime q → q∣n → p≤q

theorem primeOdd {p : Nat} (hp : p.Prime) (lb : 3≤p) : p%2=1 := by
  have := ppunit p2 hp (by omega)
  omega

theorem tail (f : Laws F) {x p : Nat} (hx : 0<x) (lb : 3≤p) (large : Large p x) :
    x * F x ≤ F (x^2) ∧ Fee (2*p-2) 1 (F (x^2)) (x * F x) := by
  induction x using Nat.strongRecOn generalizing p with
  | ind x ih =>
    by_cases o : x=1
    · rw [o,Nat.one_pow,Nat.one_mul]
      exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
    obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd o
    obtain ⟨r,_,⟨hr,d⟩,least⟩ := minimal (F:=fun i => i.Prime ∧ i∣x) q ⟨pq,dq⟩
    have pr := large _ hr d
    have rl : 3≤r := by omega
    obtain ⟨k,y,yp,ny,e,b,c⟩ := peel f hr hx
    have k1 : 1≤k := by
      by_cases z : k=0
      · rw [e,z,Nat.pow_zero,Nat.one_mul] at d
        exact (ny d).elim
      omega
    have yl : y<x := by
      have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hr.one_lt
        (Nat.le_self_pow (by omega : k≠0) r)) yp
      rw [Nat.one_mul] at h
      omega
    have ly : Large (r+2) y := by
      intro a pa da
      have aa := least a ⟨pa, by rw [e];exact Nat.dvd_mul_left_of_dvd da _⟩
      have ne : a≠r := fun v => ny (v ▸ da)
      have := primeOdd pa (by omega)
      have := primeOdd hr rl
      omega
    obtain ⟨ya,yr⟩ := ih y yl yp (by omega) ly
    obtain ⟨ba,br⟩ := f.local (k:=k) hr
    rw [b,c,e,Nat.mul_mul_mul_comm]
    refine ⟨Nat.mul_le_mul ba ya,?_⟩
    have a0 := Nat.pow_pos hr.pos (n:=k+1)
    have ar := Nat.pow_le_pow_right hr.pos (by omega : 2≤k+1)
    have ar1 : (2*(r+2)-2)*(2*r-2) ≤ r^2*4 := by
      have l : 2*(r+2)-2=2*r+2 := by omega
      obtain ⟨u,hu⟩ : ∃ u, r=u+3 := ⟨r-3,by omega⟩
      rw [l,hu,show 2*(u+3)-2=2*u+4 by omega]
      grind
    let den := (2*(r+2)-2)*(2*r-2)
    have left := br.change (U:=den) (v:=4) a0 (by
      rw [Nat.mul_one]
      exact Nat.le_trans ar1 (Nat.mul_le_mul_right _ ar))
    have right := yr.change (U:=den) (v:=2*r-2) (by omega) (by rw [Nat.mul_one];exact Nat.le_refl _)
    apply (left.join right ba).change
    · exact Nat.mul_pos (by omega) (by omega)
    · change (2*p-2)*(4+(2*r-2)) ≤ (2*(r+2)-2)*(2*r-2)*1
      rw [Nat.mul_one,Nat.mul_comm (2*p-2),show 4+(2*r-2)=2*(r+2)-2 by omega]
      exact Nat.mul_le_mul_left _ (by omega)

def L : Nat := 10000000000
def up (a b : Nat) : Nat := a/b+1

theorem rounded (a b : Nat) (bp : 0<b) : a ≤ b*up a b := by
  have h := Nat.div_add_mod a b
  have := Nat.mod_lt a bp
  rw [up,Nat.mul_add,Nat.mul_one];omega

def price (D : Nat → Bool) (p e : Nat) : Nat :=
  let a := S p (e*2)
  let b := p^e*S p e
  if D a then up (L*(a-b)) a else 0

def localCost (D : Nat → Bool) (p : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => max (localCost D p i) (price D p (i+1))

def horizon (p : Nat) :=
  if p≤3 then 8 else if p≤5 then 5 else if p≤11 then 4 else if p≤19 then 3
  else if p≤55 then 2 else 1

def screen (p : Nat) :=
  (p>3 && p%3==0) || (p>5 && p%5==0) || (p>7 && p%7==0) || (p>11 && p%11==0)

def cost (D : Nat→Bool) (skip p : Nat) : Nat :=
  if p==skip || screen p then 0 else
    max (localCost D p (horizon p)) (up L (p^(horizon p+2)))

def sieve (D : Nat→Bool) (skip p n : Nat) : Nat :=
  ((List.range' p n 2).map (cost D skip)).sum + up L (2*(p+2*n)-2)

def forbidden (a d : Nat) : Bool := Nat.gcd d a == 1
def compatible (a d : Nat) : Bool :=
  let b := d / Nat.gcd d (a^16)
  b≤1 || Nat.gcd b a != 1

theorem inRange (D : Nat→Bool) {p k m : Nat} (kp : 0<k) (km : k≤m) :
    price D p k ≤ localCost D p m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [localCost]
    by_cases t : k=m+1
    · rw [t];exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem noScreen {p : Nat} (hp : p.Prime) : screen p = false := by
  have g {q : Nat} (hq : q.Prime) : (decide (p>q) && (p%q==0))=false := by
    by_cases l : p>q
    · have : p%q≠0 := fun w => ppunit hq hp (by omega) (Nat.dvd_of_mod_eq_zero w)
      simp [this]
    · simp [l]
  unfold screen
  rw [g p3,g p5,g p7,g p11];rfl

theorem feePower (f : Laws F) (D : Nat→Bool) {p k s : Nat}
    (hp : p.Prime) (ds : k=0 ∨ p≠s) (ok : D (F (p^(k*2)))=true) :
    Fee L (cost D s p) (F (p^(k*2))) (p^k * F (p^k)) := by
  by_cases z : k=0
  · rw [z,Nat.zero_mul,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_add_right _ _
  have ps := ds.resolve_left z
  rw [cost,noScreen hp,beq_eq_false_iff_ne.mpr ps, Bool.false_or,if_neg (by decide)]
  obtain ⟨le,fee⟩ := f.local (k:=k) hp
  by_cases small : k≤horizon p
  · have e := Nat.le_trans (inRange D (p:=p) (by omega : 0<k) small)
      (Nat.le_max_left _ (up L (p^(horizon p+2))))
    rw [price,←f.eval hp,←f.eval hp,if_pos ok] at e
    have g := Nat.le_trans (rounded _ _ (f.pos (Nat.pow_pos hp.pos))) (Nat.mul_le_mul_left _ e)
    rw [Nat.mul_comm (F _),Nat.mul_sub] at g
    unfold Fee
    omega
  · apply fee.change (Nat.pow_pos hp.pos)
    rw [Nat.mul_one]
    exact Nat.le_trans (rounded L _ (Nat.pow_pos hp.pos))
      (Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega)) (Nat.le_max_right _ _))

theorem overall (f : Laws F) (D : Nat→Bool) {p x s : Nat} (hx : 0<x)
    (large : Large p x) (lb : 3≤p) (rp : p%2=1) (ds : ¬s∣x)
    (ok : ∀ z, z∣F (x^2) → D z=true) (n : Nat) :
    Fee L (sieve D s p n) (F (x^2)) (x * F x) := by
  induction n generalizing p x with
  | zero =>
    rw [sieve,List.range'_zero,List.map_nil,List.sum_nil,Nat.zero_add,
        Nat.mul_zero,Nat.add_zero]
    apply (tail f hx lb large).2.change (by omega)
    rw [Nat.mul_one]
    exact rounded _ _ (by omega)
  | succ n ih =>
    rw [sieve,List.range'_succ,List.map_cons,List.sum_cons,Nat.add_assoc (cost _ _ _),
      show p+2*(n+1)=p+2+2*n by omega]
    by_cases d : p∣x
    · have hp : p.Prime := by
        obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (by omega : p≠1)
        have := large q pq (Nat.dvd_trans dq d)
        have := Nat.le_of_dvd (by omega) dq
        rwa [show p=q by omega]
      obtain ⟨k,y,py,ny,e,b,c⟩ := peel f hp hx
      have ls : Large (p+2) y := by
        intro a pa da
        have := large a pa (by rw [e];exact Nat.dvd_mul_left_of_dvd da _)
        have := primeOdd pa (by omega)
        have ne : a≠p := fun v => ny (v ▸ da)
        omega
      have zy : ¬s∣y := fun u => ds (by rw [e];exact Nat.dvd_mul_left_of_dvd u _)
      have h := ih py ls (by omega) (by omega) zy (fun z dz =>
        ok z (by rw [c];exact Nat.dvd_mul_left_of_dvd dz _))
      have sp : p≠s := fun v => ds (v ▸ d)
      have g := feePower f D hp (k:=k) (Or.inr sp)
        (ok _ (by rw [c];exact Nat.dvd_mul_right _ _))
      rw [b,c,e,Nat.mul_mul_mul_comm]
      exact g.join h (f.local hp).1
    · have ls : Large (p+2) x := by
        intro a pa da
        have := large a pa da
        have := primeOdd pa (by omega)
        have ne : a≠p := fun v => d (v ▸ da)
        omega
      apply (ih hx ls (by omega) (by omega) ds ok).change (by decide)
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem admissible {a x z : Nat} (h : Nat.Coprime x a) (d : z∣x) :
    forbidden a z=true := by
  exact beq_iff_eq.mpr (Nat.coprime_iff_gcd_eq_one.mp (Nat.Coprime.coprime_dvd_left d h))

theorem divisorOK {a b c i j k z : Nat} (d : z∣a^i*b^j*c^k) :
    compatible (a*b*c) z=true := by
  let y := z / Nat.gcd z ((a*b*c)^16)
  have dy : y∣z := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  by_cases sm : y≤1
  · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true sm))
  have nz : Nat.gcd y (a*b*c)≠1 := by
    intro g
    obtain ⟨q,pq,qy⟩ := Nat.exists_prime_and_dvd (by omega : y≠1)
    have h : q∣a*b*c := by
      rcases pq.dvd_mul.mp (Nat.dvd_trans qy (Nat.dvd_trans dy d)) with u|u
      · rcases pq.dvd_mul.mp u with v|v
        · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (pq.dvd_of_dvd_pow v) _) _
        · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (pq.dvd_of_dvd_pow v) _) _
      · exact Nat.dvd_mul_left_of_dvd (pq.dvd_of_dvd_pow u) _
    have m := Nat.dvd_gcd qy h
    rw [g] at m
    have := Nat.le_of_dvd (by decide) m;have := pq.one_lt;omega
  exact Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr nz))

theorem oddLarge {x : Nat} (h : ¬2∣x) : Large 3 x := by
  intro p hp d
  have := hp.one_lt
  have u : p≠2 := fun v => h (v ▸ d)
  omega

end Rank11

namespace Rank11

variable {F : Nat→Nat}

def G (p : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => p * G p j + 1

theorem evalG (f : Laws F) {p : Nat} (hp : p.Prime) (k : Nat) :
    F (p^k)=G p (k+1) := by
  induction k with
  | zero => rw [Nat.pow_zero,f.one];rfl
  | succ k ih => rw [f.step hp,ih];rfl

theorem gm (p k b : Nat) : G p k%b = G (p%b) k%b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [G,G,Nat.add_mod,Nat.mul_mod,ih]
    conv => rhs;rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem g1 {p q : Nat} (z : q∣p-1) (hp : 0<p) (hq : 1<q) (k : Nat) :
    G p k%q=k%q := by
  have m : p%q=1 := ((eqSub hp).mpr z).trans (Nat.mod_eq_of_lt hq)
  rw [gm,m]
  have e : G 1 k=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [G,ih,Nat.one_mul]
  rw [e]

theorem ord35 {p q k : Nat} (pp : 0<p) (h : q=3 ∨ q=5) (d : q∣p^(k*2+1)-1) :
    q∣p-1 := by
  have hq : q.Prime := h.elim (fun z => z ▸ p3) (fun z => z ▸ p5)
  have z := ((eqSub (Nat.pow_pos pp)).mpr d).trans (Nat.mod_eq_of_lt hq.one_lt)
  have np : ¬q∣p := by
    intro v
    have gz := Nat.pow_dvd_pow p (show 1≤k*2+1 by omega)
    rw [Nat.pow_one] at gz
    have m := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans v gz)
    omega
  have m : p^4%q=1 := by
    have g := fermat36 hq np
    rcases h with rfl|rfl
    · change p^2%3=1 at g
      rw [show (4:Nat)=2*2 by decide,Nat.pow_mul,Nat.pow_mod,g,Nat.one_pow]
    · exact g
  have s : p^2%q=1 := by
    have t := Nat.pow_mod (p^(k*2+1)) 2 q
    rw [z,Nat.one_pow,Nat.mod_eq_of_lt hq.one_lt,←Nat.pow_mul,
      show (k*2+1)*2=4*k+2 by omega,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod _ k,
      m,Nat.one_pow,Nat.mod_eq_of_lt hq.one_lt,Nat.one_mul,Nat.mod_mod] at t
    exact t
  rw [Nat.pow_succ,Nat.mul_comm k 2,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod _ k,
    s,Nat.one_pow,Nat.mod_eq_of_lt hq.one_lt,Nat.one_mul,Nat.mod_mod] at z
  exact (eqSub pp).mp (z.trans (Nat.mod_eq_of_lt hq.one_lt).symm)

theorem geomDvd {p a b : Nat} (pp : 0<p) (h : a∣b) : p^a-1∣p^b-1 := by
  obtain ⟨r,rfl⟩ := h
  induction r with
  | zero => rw [Nat.mul_zero,Nat.pow_zero];exact Nat.dvd_zero _
  | succ r ih =>
    rw [Nat.mul_succ,Nat.pow_add]
    have t := Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih (p^a)) (Nat.dvd_refl (p^a-1))
    have u := Nat.pow_pos pp (n:=a*r)
    have v := Nat.pow_pos pp (n:=a)
    have w := Nat.mul_le_mul_right (p^a) u
    rw [Nat.one_mul] at w
    rw [Nat.sub_mul,Nat.one_mul,show p^(a*r)*p^a-p^a+(p^a-1)=p^(a*r)*p^a-1 by omega] at t
    exact t

theorem linear35 {p q : Nat} (h : q=3 ∨ q=5) (pp : 0<p) (d : q∣p-1) :
    G p q%(q^2)=q := by
  rw [gm]
  rcases h with rfl|rfl
  · have t : ∀ a : Fin 9, a.val%3=1 → G a.val 3%9=3 := by decide
    exact t ⟨p%9,Nat.mod_lt _ (by decide)⟩ (by change p%9%3=1; omega)
  · have t : ∀ a : Fin 25, a.val%5=1 → G a.val 5%25=5 := by decide
    exact t ⟨p%25,Nat.mod_lt _ (by decide)⟩ (by change p%25%5=1; omega)

theorem forced35 (f : Laws F) {p q k : Nat} (hp : p.Prime) (h : q=3 ∨ q=5)
    (d : q∣F (p^(k*2))) : ∃ r : Nat, r.Prime ∧ r∣F (p^(k*2)) ∧ q∣r-1 := by
  have hq : q.Prime := h.elim (fun z => z ▸ p3) (fun z => z ▸ p5)
  have qp := ord35 hp.pos h (k:=k)
    (by rw [←f.geom hp];exact Nat.dvd_mul_right_of_dvd d _)
  have b := Nat.mod_eq_zero_of_dvd d
  rw [evalG f hp,g1 qp hp.pos hq.one_lt] at b
  have w := Nat.dvd_of_mod_eq_zero b
  have dv : G p q∣F (p^(k*2)) := by
    have e := evalG f hp (q-1)
    rw [Nat.sub_add_cancel hq.pos] at e
    rw [←e]
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hp.one_lt)
    rw [f.geom hp,f.geom hp,Nat.sub_add_cancel hq.pos]
    exact geomDvd hp.pos w
  have qd : q∣G p q := Nat.dvd_of_mod_eq_zero
    ((g1 qp hp.pos hq.one_lt q).trans (Nat.mod_self q))
  obtain ⟨a,fa⟩ := qd
  have na : ¬q∣a := by
    intro u
    have z := Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul (Nat.dvd_refl q) u)
    have v := linear35 h hp.pos qp
    rw [fa,Nat.pow_two,z] at v
    have := hq.one_lt;omega
  have g : q<G p q := by
    have u : 2≤p := hp.one_lt
    have o : 0<p*p := Nat.mul_pos hp.pos hp.pos
    rcases h with rfl|rfl
    · change 3 < p*(p*(p*0+1)+1)+1
      have := Nat.mul_le_mul u (show 3≤p*(p*0+1)+1 by simp;omega)
      omega
    · change 5 < p*(p*(p*(p*(p*0+1)+1)+1)+1)+1
      have := Nat.mul_le_mul u (show 3≤p*(p*0+1)+1 by simp;omega)
      have := Nat.mul_le_mul u (show 7≤p*(p*(p*0+1)+1)+1 by omega)
      have := Nat.mul_le_mul u (show 15≤p*(p*(p*(p*0+1)+1)+1)+1 by omega)
      omega
  have one : a≠1 := by intro v;rw [fa,v,Nat.mul_one] at g;omega
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd one
  have dg : r∣G p q := by rw [fa];exact Nat.dvd_mul_left_of_dvd dr _
  have out : ¬r∣p-1 := by
    intro z
    have i := Nat.mod_eq_zero_of_dvd dg
    rw [g1 z hp.pos pr.one_lt] at i
    exact ppunit pr hq (fun e => na (e ▸ dr)) (Nat.dvd_of_mod_eq_zero i)
  have j : r∣p^q-1 := by
    have u := f.geom (i:=q-1) hp
    rw [evalG f hp,Nat.sub_add_cancel hq.pos] at u
    rw [←u]; exact Nat.dvd_mul_right_of_dvd dg _
  exact ⟨r,pr,Nat.dvd_trans dg dv,periodPrime pr hq hp.pos out j⟩

theorem companion35 (f : Laws F) {q x : Nat} (hx : 0<x) (h : q=3 ∨ q=5)
    (d : q∣F (x^2)) : ∃ r : Nat, r.Prime ∧ r∣F (x^2) ∧ q∣r-1 := by
  have hq : q.Prime := h.elim (fun z => z ▸ p3) (fun z => z ▸ p5)
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases o : x=1
    · rw [o,Nat.one_pow,f.one] at d
      have := Nat.le_of_dvd (by decide) d;have := hq.one_lt;omega
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd o
    obtain ⟨k,y,yp,ny,e,_,c⟩ := peel f hp hx
    rw [c] at d ⊢
    rcases hq.dvd_mul.mp d with dx|dy
    · obtain ⟨r,pr,dr,u⟩ := forced35 f hp h dx
      exact ⟨r,pr,Nat.dvd_mul_right_of_dvd dr _,u⟩
    have yl : y<x := by
      have k1 : k≠0 := by
        intro z;rw [e,z,Nat.pow_zero,Nat.one_mul] at dp;exact ny dp
      have hh := Nat.mul_lt_mul_of_pos_right
        (Nat.lt_of_lt_of_le hp.one_lt (Nat.le_self_pow k1 p)) yp
      rw [Nat.one_mul] at hh;omega
    obtain ⟨r,pr,dr,u⟩ := ih y yl yp dy
    exact ⟨r,pr,Nat.dvd_mul_left_of_dvd dr _,u⟩

/-- Empty slots are filled only by primes above 61. -/
structure Pack (n a b c i j k : Nat) : Prop where
  pa : a.Prime
  pb : b.Prime
  pc : c.Prime
  lo : 3≤a
  ab : a<b
  bc : b<c
  iok : a≤61 → 0<i
  jok : b≤61 → 0<j
  kok : c≤61 → 0<k
  eqn : n=a^i*b^j*c^k

def Four (n : Nat) : Prop :=
  ∃ a b c d : Nat, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
    a<b ∧ b<c ∧ c<d ∧ a∣n ∧ b∣n ∧ c∣n ∧ d∣n

theorem later (a : Nat) : ∃ q, Nat.Prime q ∧ a<q := by
  have all (b : Nat) : ∃ m : Nat, 0<m ∧ ∀ r : Nat, 0<r → r≤b → r∣m := by
    induction b with
    | zero => exact ⟨1,by decide,by intro r h e; omega⟩
    | succ b ih =>
      obtain ⟨m,mp,g⟩ := ih
      refine ⟨m*(b+1),Nat.mul_pos mp (by omega),?_⟩
      intro r h e
      by_cases z : r=b+1
      · rw [z];exact Nat.dvd_mul_left _ _
      exact Nat.dvd_mul_right_of_dvd (g r h (by omega)) _
  obtain ⟨m,mp,g⟩ := all a
  obtain ⟨q,pq,d⟩ := Nat.exists_prime_and_dvd (show m+1≠1 by omega)
  refine ⟨q,pq,?_⟩
  by_cases e : q≤a
  · have r := (Nat.dvd_add_iff_right (g q pq.pos e)).mpr d
    have := Nat.le_of_dvd (by decide) r
    have := pq.one_lt;omega
  omega

theorem leastSlot {n p : Nat} (np : 0<n) (large : Large p n) :
    ∃ a i m, Nat.Prime a ∧ p≤a ∧ (a≤61 → 0<i) ∧ 0<m ∧ n=a^i*m ∧
      Large (a+1) m ∧ (1<m → a∣n) := by
  by_cases z : n=1
  · obtain ⟨a,pa,u⟩ := later (p+61)
    refine ⟨a,0,1,pa,by omega,by omega,by decide,by rw [z,Nat.pow_zero,Nat.one_mul],?_,by omega⟩
    intro q h d
    have := Nat.le_of_dvd (by decide) d;have := h.one_lt;omega
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd z
  obtain ⟨a,_,⟨pa,da⟩,least⟩ := minimal (F:=fun i => i.Prime ∧ i∣n) q ⟨pq,dq⟩
  obtain ⟨i,m,e,na⟩ := extract pa.one_lt np
  have mp : 0<m := Nat.pos_of_dvd_of_pos (by rw [e];exact Nat.dvd_mul_left _ _) np
  have ip : 0<i := by
    by_cases ie : i=0
    · rw [e,ie,Nat.pow_zero,Nat.one_mul] at da;exact (na da).elim
    omega
  refine ⟨a,i,m,pa,large _ pa da,fun _ => ip,mp,e,?_,fun _ => da⟩
  intro r pr dr
  have := least r ⟨pr,by rw [e];exact Nat.dvd_mul_left_of_dvd dr _⟩
  have : r≠a := fun z => na (z ▸ dr)
  omega

theorem packing {n : Nat} (np : 0<n) (on : ¬2∣n) :
    Four n ∨ ∃ a b c i j k, Pack n a b c i j k := by
  obtain ⟨a,i,x,pa,lo,oi,xp,e,lx,da⟩ := leastSlot np (oddLarge on)
  obtain ⟨b,j,y,pb,ab,oj,yp,g,ly,db⟩ := leastSlot xp lx
  obtain ⟨c,k,z,pc,bc,ok,zp,h,lz,dc⟩ := leastSlot yp ly
  by_cases t : z=1
  · refine .inr ⟨a,b,c,i,j,k,pa,pb,pc,lo,ab,bc,oi,oj,ok,?_⟩
    rw [e,g,h,t,Nat.mul_one,Nat.mul_assoc]
  obtain ⟨d,pd,dd⟩ := Nat.exists_prime_and_dvd t
  have dx : x∣n := by rw [e];exact Nat.dvd_mul_left _ _
  have dy : y∣n := Nat.dvd_trans (by rw [g];exact Nat.dvd_mul_left _ _) dx
  have dz : z∣n := Nat.dvd_trans (by rw [h];exact Nat.dvd_mul_left _ _) dy
  have ybig := Nat.le_of_dvd yp (show z∣y by rw [h];exact Nat.dvd_mul_left _ _)
  have xbig := Nat.le_of_dvd xp (show y∣x by rw [g];exact Nat.dvd_mul_left _ _)
  exact .inl ⟨a,b,c,d,pa,pb,pc,pd,ab,bc,lz d pd dd,da (by omega),
    Nat.dvd_trans (db (by omega)) dx,Nat.dvd_trans (dc (by omega)) dy,Nat.dvd_trans dd dz⟩

variable {n a b c i j k : Nat}

theorem Pack.which (s : Pack n a b c i j k) {q : Nat} (pq : q.Prime) (dq : q∣n) :
    q=a ∨ q=b ∨ q=c := by
  have u {p t : Nat} (pp : p.Prime) (d : q∣p^t) : q=p :=
    (pp.eq_one_or_self_of_dvd _ (pq.dvd_of_dvd_pow d)).resolve_left (by have := pq.one_lt;omega)
  rw [s.eqn] at dq
  rcases pq.dvd_mul.mp dq with w|w
  · rcases pq.dvd_mul.mp w with r|r
    · exact .inl (u s.pa r)
    · exact .inr (.inl (u s.pb r))
  exact .inr (.inr (u s.pc w))

theorem Pack.avoids (s : Pack n a b c i j k) {q : Nat} (pq : q.Prime)
    (ne : q≠a ∧ q≠b ∧ q≠c) : n.Coprime q :=
  cop pq (fun d => (s.which pq d).elim ne.1 (fun w => w.elim ne.2.1 ne.2.2))

theorem Pack.expansion (f : Laws F) (s : Pack n a b c i j k) :
    F n = F (a^i)*F (b^j)*F (c^k) := by
  have ab := s.ab;have bc := s.bc
  have e := (cop s.pb (ppunit s.pb s.pa (by omega))).pow i j
  have g := (cop s.pc (ppunit s.pc s.pa (by omega))).pow i k
  have h := (cop s.pc (ppunit s.pc s.pb (by omega))).pow j k
  rw [s.eqn,f.mul (g.mul_left h),f.mul e]

def Ratio (x y a b : Nat) : Prop := x*b ≤ y*a

theorem Ratio.trans {x y u v r s : Nat} (h : Ratio x y u v) (g : Ratio u v r s)
    (pp : 0<v) : Ratio x y r s := by
  unfold Ratio at *
  apply Nat.le_of_mul_le_mul_right _ pp
  rw [Nat.mul_right_comm x,Nat.mul_right_comm y,Nat.mul_assoc y v]
  have t := Nat.mul_le_mul_right s h
  rw [Nat.mul_assoc y u] at t
  exact Nat.le_trans t (Nat.mul_le_mul_left _ g)

theorem Ratio.mul {x y u v p q r s : Nat} (h : Ratio x y u v) (g : Ratio p q r s) :
    Ratio (x*p) (y*q) (u*r) (v*s) := by
  unfold Ratio at *
  rw [Nat.mul_mul_mul_comm x, Nat.mul_mul_mul_comm y]
  exact Nat.mul_le_mul h g

theorem upper (f : Laws F) {p e t : Nat} (hp : p.Prime) (h : t≤p) (lt : 1<t) :
    Ratio (F (p^e)) (p^e) t (t-1) := by
  have a : Ratio (F (p^e)) (p^e) p (p-1) := by
    unfold Ratio;rw [f.geom hp,Nat.pow_succ];omega
  apply a.trans _ (by omega)
  unfold Ratio
  have := Nat.mul_le_mul_left p (show 1≤t by omega)
  have := Nat.mul_le_mul_right t (show 1≤p by omega)
  rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul];omega

theorem rising (f : Laws F) {p e d : Nat} (hp : p.Prime) (le : d≤e) :
    Ratio (F (p^d)) (p^d) (F (p^e)) (p^e) := by
  have l := hp.one_lt
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<p-1)
  rw [Nat.mul_right_comm (F _),Nat.mul_assoc (p^d),f.geom hp,f.geom hp,
    Nat.sub_mul,Nat.mul_sub,Nat.one_mul,Nat.mul_one,←Nat.pow_add,←Nat.pow_add,
    show d+1+e=d+(e+1) by omega]
  have := Nat.pow_le_pow_right hp.pos le
  omega

theorem Pack.upper (f : Laws F) (s : Pack n a b c i j k) {A B C : Nat}
    (lo : 1<A ∧ A≤a ∧ 1<B ∧ B≤b ∧ 1<C ∧ C≤c) :
    Ratio (F n) n (A*B*C) ((A-1)*(B-1)*(C-1)) := by
  rcases lo with ⟨oa,aa,ob,bb,oc,cc⟩
  rw [s.expansion f,s.eqn]
  exact ((Rank11.upper f s.pa aa oa).mul (Rank11.upper f s.pb bb ob)).mul
    (Rank11.upper f s.pc cc oc)

theorem crash {A B u v w : Nat} (p : 0<A) (h : Fee L w A B)
    (g : Ratio (2*B) A u v) (test : L*u+2*v*w < 2*v*L) : False := by
  unfold Fee at h
  unfold Ratio at g
  have h1 := Nat.mul_le_mul_left (2*v) h
  have g1 := Nat.mul_le_mul_left L g
  have lo := Nat.mul_lt_mul_of_pos_right test p
  have r : 2*v*(L*B)=L*(2*B*v) := by grind
  have t : 2*v*(w*A)=2*v*w*A := by rw [Nat.mul_assoc (2*v)]
  rw [Nat.mul_add,r,t,←Nat.mul_assoc (2*v) L] at h1
  rw [Nat.add_mul] at lo
  rw [Nat.mul_comm A u,←Nat.mul_assoc L u] at g1
  omega

structure OddHit (F : Nat→Nat) (x n : Nat) : Prop where
  pos : 0<x
  odd : ¬2∣x
  val : n=F (x^2)
  eqn : F n=2*x*F x

variable {x : Nat}

theorem OddHit.positive (f : Laws F) (u : OddHit F x n) : 0<n := by
  rw [u.val]
  exact f.pos (Nat.pow_pos u.pos)

theorem OddHit.sieveTest (f : Laws F) (u : OddHit F x n) (s : Pack n a b c i j k)
    (A B C : Nat) (lo : 1<A ∧ A≤a ∧ 1<B ∧ B≤b ∧ 1<C ∧ C≤c)
    (D : Nat→Bool) (nsteps : Nat) (t : ∀ z, z∣n → D z=true)
    (test : L*(A*B*C)+2*((A-1)*(B-1)*(C-1))*sieve D 2 3 nsteps <
          2*((A-1)*(B-1)*(C-1))*L) : False := by
  have h := s.upper f lo
  rw [u.eqn,Nat.mul_assoc] at h
  rw [u.val] at t
  have g := overall f D u.pos (oddLarge u.odd) (by decide) (by decide) u.odd t nsteps
  rw [←u.val] at g
  exact crash (u.positive f) g h test

theorem OddHit.crude (f : Laws F) (u : OddHit F x n) (s : Pack n a b c i j k)
    (A B C : Nat) (lo : 1<A ∧ A≤a ∧ 1<B ∧ B≤b ∧ 1<C ∧ C≤c)
    {m : Nat} (t : n.Coprime m)
    (test : L*(A*B*C)+2*((A-1)*(B-1)*(C-1))*sieve (forbidden m) 2 3 7 <
          2*((A-1)*(B-1)*(C-1))*L) : False :=
  u.sieveTest f s A B C lo (forbidden m) 7 (fun _ v => admissible t v) test

theorem OddHit.strong (f : Laws F) (u : OddHit F x n) (s : Pack n a b c i j k)
    (steps : Nat)
    (test : L*(a*b*c)+2*((a-1)*(b-1)*(c-1))*sieve (compatible (a*b*c)) 2 3 steps <
          2*((a-1)*(b-1)*(c-1))*L) : False := by
  have e := s.lo;have := s.ab;have := s.bc
  exact u.sieveTest f s a b c (by omega) _ steps
    (fun _ z => divisorOK (by rwa [←s.eqn])) test

theorem Pack.cross (f : Laws F) (u : OddHit F x n) (s : Pack n 3 5 c i j k) :
    c=31 ∨ 61≤c ∧ c≠1093 := by
  have da : 3∣n := by
    rw [s.eqn]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
      (by simpa using Nat.pow_dvd_pow 3 (show 1≤i from s.iok (by decide))) _) _
  have db : 5∣n := by
    rw [s.eqn]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd
      (by simpa using Nat.pow_dvd_pow 5 (show 1≤j from s.jok (by decide))) _) _
  rw [u.val] at da db
  obtain ⟨a,pa,v,e⟩ := companion35 f u.pos (.inl rfl) da
  obtain ⟨b,pb,w,g⟩ := companion35 f u.pos (.inr rfl) db
  rw [←u.val] at v w
  have := s.which pa v
  have := s.which pb w
  have := s.bc
  have := primeOdd s.pc (by omega)
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem data31 : sieve (compatible (3*5*31)) 5 3 1499 = 2391663 := by decide
theorem data13 : sieve (compatible (3*7*13)) 3 3 74 = 33970018 := by decide
theorem data11 : sieve (compatible (3*7*11)) 2 3 74 = 364548531 := by decide
theorem dataB : sieve (compatible (3*11*13)) 2 3 10 = 996760158 := by decide

end Rank11

namespace Rank11

variable {F : Nat → Nat} {n a b c i j k x p e y : Nat}

structure Split (F : Nat→Nat) (x n p e y : Nat) : Prop where
  prime : p.Prime
  yp : 0<y
  free : ¬p∣y
  yo : ¬2∣y
  val : n=F (p^(e*2))*F (y^2)
  eqn : F n=(p^e*F (p^e))*(2*(y*F y))

theorem divide (f : Laws F) (u : OddHit F x n) (hp : p.Prime) :
    ∃ e y : Nat, Split F x n p e y := by
  obtain ⟨m,z,h,g,d,l,w⟩ := peel f hp u.pos
  refine ⟨m,z,hp,h,g,fun v => u.odd (by rw [d];exact Nat.dvd_mul_left_of_dvd v _),
    u.val.trans w,?_⟩
  rw [u.eqn,l,d];grind

theorem Split.over (f : Laws F) (t : Split F x n p e y) (s : Pack n a b c i j k)
    {u v g h : Nat} (vp : 0<v)
    (bound : Ratio (F n) n u v) (cost : Ratio (F (p^(e*2))) (p^e*F (p^e)) g h)
    (steps w : Nat) (eq : sieve (compatible (a*b*c)) p 3 steps=w)
    (test : L*(u*g)+2*(v*h)*w < 2*(v*h)*L) : False := by
  have ok (z : Nat) (dz : z∣F (y^2)) : compatible (a*b*c) z=true := by
    apply divisorOK (i:=i) (j:=j) (k:=k)
    rw [←s.eqn,t.val]
    exact Nat.dvd_mul_left_of_dvd dz _
  have z := overall f _ t.yp (oddLarge t.yo) (by decide) (by decide) t.free ok steps
  rw [eq] at z
  have h1 : Ratio (2*(y*F y)) (F (y^2)) (u*F (p^(e*2))) (v*(p^e*F (p^e))) := by
    unfold Ratio at *
    rw [t.eqn,t.val] at bound
    exact (by
      rw [show 2*(y*F y)*(v*(p^e*F (p^e)))=p^e*F (p^e)*(2*(y*F y))*v by grind,
        show F (y^2)*(u*F (p^(e*2)))=F (p^(e*2))*F (y^2)*u by grind]
      exact bound)
  have h2 : Ratio u v u v := Nat.le_of_eq (Nat.mul_comm u v)
  exact crash (f.pos (Nat.pow_pos t.yp)) z
    (h1.trans (h2.mul cost)
      (Nat.mul_pos vp (Nat.mul_pos (Nat.pow_pos t.prime.pos) (f.pos (Nat.pow_pos t.prime.pos))))) test

theorem Split.under (f : Laws F) (t : Split F x n p 1 y)
    {u v : Nat} (bound : Ratio u v (F n) n)
    (test : 2*v*(p*S p 1)<u*S p 2) : False := by
  have lower := (tail f t.yp (by decide) (oddLarge t.yo)).1
  have e := Nat.mul_lt_mul_of_pos_right test (f.pos (Nat.pow_pos (n:=2) t.yp))
  have g := Nat.mul_le_mul_left (2*v*(p*S p 1)) lower
  unfold Ratio at bound
  rw [t.eqn,t.val,show 1*2=2 by decide,f.eval (i:=2) t.prime,
    f.eval (i:=1) t.prime,Nat.pow_one] at bound
  rw [←Nat.mul_assoc] at bound
  rw [show v*(p*S p 1*(2*(y*F y)))=2*v*(p*S p 1)*(y*F y) by grind] at bound
  omega

theorem notOnce (f : Laws F) (hp : p.Prime) (ne : e≠1) :
    Ratio (F (p^(e*2))) (p^e*F (p^e)) (p^3) (p^3-1) := by
  by_cases z : e=0
  · rw [z,Nat.zero_mul,Nat.pow_zero,Nat.one_mul]
    unfold Ratio;exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have g := (f.local (k:=e) hp).2
  have h := g.change (U:=p^3) (v:=1) (Nat.pow_pos hp.pos)
    (by rw [Nat.mul_one,Nat.mul_one]; exact Nat.pow_le_pow_right hp.pos (by omega))
  unfold Fee at h
  unfold Ratio
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm _ (p^3),Nat.mul_comm _ (p^3)]
  rw [Nat.one_mul] at h
  omega

theorem once (f : Laws F) (hp : p.Prime) :
    Ratio (F (p^(1*2))) (p^1*F (p^1)) (S p 2) (p*S p 1) := by
  rw [f.eval hp,f.eval hp,Nat.pow_one]
  exact Nat.le_of_eq (Nat.mul_comm _ _)

theorem ceiling (f : Laws F) (hp : p.Prime) {m : Nat} (le : e≤m) :
    Ratio (F (p^e)) (p^e) (S p m) (p^m) := by
  rw [←f.eval hp]
  exact rising f hp le

theorem floor (f : Laws F) (hp : p.Prime) {m : Nat} (le : m≤e) :
    Ratio (S p m) (p^m) (F (p^e)) (p^e) := by
  rw [←f.eval hp]
  exact rising f hp le

theorem Pack.cap (f : Laws F) (s : Pack n a b c i j k) 
    {A B C D E H : Nat} (x1 : Ratio (F (a^i)) (a^i) A B)
    (x2 : Ratio (F (b^j)) (b^j) C D) (x3 : Ratio (F (c^k)) (c^k) E H) :
    Ratio (F n) n (A*C*E) (B*D*H) := by
  rw [s.expansion f,s.eqn]
  exact (x1.mul x2).mul x3

theorem Pack.level (f : Laws F) (s : Pack n a b c i j k)
    (A B C : Nat) (le : A≤i ∧ B≤j ∧ C≤k) :
    Ratio (S a A*S b B*S c C) (a^A*b^B*c^C) (F n) n := by
  rw [s.expansion f,s.eqn]
  exact ((floor f s.pa le.1).mul (floor f s.pb le.2.1)).mul (floor f s.pc le.2.2)

theorem critical31 (f : Laws F) (u : OddHit F x n) (s : Pack n 3 5 31 i j k) : False := by
  obtain ⟨e,y,t⟩ := divide f u p5
  by_cases ne : e≠1
  · exact t.over f s (by decide) (s.upper f (A:=3) (B:=5) (C:=31) (by decide))
      (notOnce f p5 ne) _ _ data31 (by decide)
  have ge : e=1 := by omega
  subst e
  have ip := s.iok (by decide)
  have kp := s.kok (by decide)
  have ck : 2≤k := by
    by_cases z : k=1
    · have g := t.val.symm.trans s.eqn
      rw [f.eval p5,show S 5 (1*2)=31 by decide,z,Nat.pow_one,Nat.mul_comm 31] at g
      have fy := Nat.eq_of_mul_eq_mul_right (by decide : 0<31) g
      have d3 : 3∣F (y^2) := by
        rw [fy]
        exact Nat.dvd_mul_right_of_dvd (by simpa using Nat.pow_dvd_pow 3 (show 1≤i from ip)) _
      obtain ⟨r,hr,vr,dr⟩ := companion35 f t.yp (.inl rfl) d3
      rw [fy] at vr
      rcases hr.dvd_mul.mp vr with ra|rb
      · have := p3.eq_one_or_self_of_dvd _ (hr.dvd_of_dvd_pow ra)
        have := hr.one_lt;omega
      · have := p5.eq_one_or_self_of_dvd _ (hr.dvd_of_dvd_pow rb)
        have := hr.one_lt;omega
    omega
  have a := upper f (e:=i) p3 (Nat.le_refl _) (by decide)
  have b := upper f (e:=j) p5 (Nat.le_refl _) (by decide)
  have c := upper f (e:=k) p31 (Nat.le_refl _) (by decide)
  by_cases sm : i≤5
  · exact t.over f s (by decide) (s.cap f (ceiling f p3 sm) b c)
      (once f p5) _ _ data31 (by decide)
  by_cases om : j≤3
  · exact t.over f s (by decide) (s.cap f a (ceiling f p5 om) c)
      (once f p5) _ _ data31 (by decide)
  exact t.under f (s.level f 6 4 2 (by omega)) (by decide)

theorem critical13 (f : Laws F) (u : OddHit F x n) (s : Pack n 3 7 13 i j k) : False := by
  obtain ⟨e,y,t⟩ := divide f u p3
  by_cases ne : e≠1
  · exact t.over f s (by decide) (s.upper f (A:=3) (B:=7) (C:=13) (by decide))
      (notOnce f p3 ne) _ _ data13 (by decide)
  have ge : e=1 := by omega
  subst e
  have jp := s.jok (by decide)
  have kp := s.kok (by decide)
  have b := upper f (e:=j) p7 (Nat.le_refl _) (by decide)
  have c := upper f (e:=k) p13 (Nat.le_refl _) (by decide)
  by_cases sm : i≤2
  · exact t.over f s (by decide) (s.cap f (ceiling f p3 sm) b c)
      (once f p3) _ _ data13 (by decide)
  by_cases jm : 2≤j
  · exact t.under f (s.level f 3 2 1 (by omega)) (by decide)
  by_cases im : i≤3
  · exact t.over f s (by decide) (s.cap f (ceiling f p3 im) (ceiling f p7 (by omega : j≤1)) c)
      (once f p3) _ _ data13 (by decide)
  by_cases km : 2≤k
  · exact t.under f (s.level f 4 1 2 (by omega)) (by decide)
  have g : 3∣F n := by
    rw [t.eqn,Nat.pow_one]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _
  rw [s.expansion f,show k=1 by omega,show j=1 by omega,f.eval p7,f.eval p13] at g
  have z := (p3.dvd_mul.mp ((p3.dvd_mul.mp g).resolve_right (by decide))).resolve_right (by decide)
  have rz := Nat.dvd_mul_right_of_dvd z (3-1)
  rw [f.geom p3] at rz
  have dd : 3∣3^(i+1) := by rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _
  have := Nat.pow_pos (by decide : 0<3) (n:=i+1)
  omega

theorem small (p : Nat) (hp : p.Prime) (u : 3≤p) :
    p%2=1 ∧ p≠9 ∧ p≠15 := by
  have v (w : 3<p) : ¬3∣p := ppunit p3 hp (by omega)
  refine ⟨primeOdd hp u,?_,?_⟩
  · intro e;exact v (by omega) (by omega)
  · intro e;exact v (by omega) (by omega)

theorem noPack (f : Laws F) (u : OddHit F x n) (s : Pack n a b c i j k) : False := by
  have lo := s.lo
  have u1 := s.ab
  have u2 := s.bc
  have l1 := small _ s.pa lo
  have l2 := small _ s.pb (by omega)
  have l3 := small _ s.pc (by omega)
  by_cases ea : a=3
  · subst a
    by_cases eb : b=5
    · subst b
      rcases s.cross f u with ec|large
      · subst c;exact critical31 f u s
      have q := (((((s.avoids p13 (by omega)).mul_right (s.avoids p11 (by omega))).mul_right
        (s.avoids p1093 (by omega))).mul_right (s.avoids p31 (by omega))).mul_right 
        (s.avoids p19 (by omega))).mul_right (s.avoids p7 (by omega))
      exact u.crude f s 3 5 61 (by omega) q (by decide)
    by_cases sb : b=7
    · subst b
      by_cases ec : c=11
      · subst c
        exact u.strong f s 74 (by rw [data11];decide)
      by_cases tc : c=13
      · subst c;exact critical13 f u s
      have q := (s.avoids p13 (by omega)).mul_right (s.avoids p11 (by omega))
      by_cases oc : c=31
      · exact u.crude f s 3 7 31 (by omega) (q.mul_right (s.avoids p19 (by omega))) (by decide)
      have r := q.mul_right (s.avoids p31 (by omega))
      by_cases pc : c=19
      · exact u.crude f s 3 7 19 (by omega) (r.mul_right (s.avoids p1093 (by omega))) (by decide)
      exact u.crude f s 3 7 17 (by omega) (r.mul_right (s.avoids p19 (by omega))) (by decide)
    by_cases ib : b=11
    · subst b
      by_cases tc : c=13
      · subst c;exact u.strong f s 10 (by rw [dataB];decide)
      have q := s.avoids p13 (by omega)
      by_cases oc : c=31
      · exact u.crude f s 3 11 31 (by omega) q (by decide)
      exact u.crude f s 3 11 17 (by omega) (q.mul_right (s.avoids p31 (by omega))) (by decide)
    by_cases tb : b=13
    · subst b
      have q := s.avoids p7 (by omega)
      have r := s.avoids p11 (by omega)
      by_cases oc : c=31
      · exact u.crude f s 3 13 31 (by omega)
          ((q.mul_right (s.avoids p19 (by omega))).mul_right r) (by decide)
      have t := (q.mul_right r).mul_right (s.avoids p31 (by omega))
      by_cases pc : c=19
      · exact u.crude f s 3 13 19 (by omega) t (by decide)
      exact u.crude f s 3 13 17 (by omega) (t.mul_right (s.avoids p19 (by omega))) (by decide)
    exact u.crude f s 3 17 17 (by omega) (s.avoids p13 (by omega)) (by decide)
  exact u.crude f s 5 7 11 (by omega) (Nat.coprime_one_right _) (by decide)

theorem fourPrimeObstruction (f : Laws F) (u : OddHit F x n) : Four n := by
  rcases packing (u.positive f) (by rw [u.val];exact f.odd u.pos u.odd) with g|⟨_,_,_,_,_,_,s⟩
  · exact g
  exact (noPack f u s).elim

theorem obstruction (f : Laws F) {m : Nat} (odd : Odd m)
    (hit : F (F (m^2))=2*m*F m) : Four (F (m^2)) := by
  obtain ⟨i,e⟩ := odd
  exact fourPrimeObstruction f (x:=m) ⟨by omega,by omega,rfl,hit⟩

end Rank11

namespace Rank11

/- Real divisor sums on positive naturals. At n=0, the filtered list has
   only 0, and its sum is also 0. -/
def divs (n : Nat) := (List.range (n+1)).filter (fun a => decide (a∣n))
def sigma (n : Nat) := (divs n).sum

theorem one : sigma 1=1 := by decide
theorem zero : sigma 0=0 := by decide

theorem divMem {n a : Nat} (hn : 0<n) : a∈divs n ↔ a∣n := by
  rw [divs,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h),h⟩⟩

theorem divNd (n : Nat) : (divs n).Nodup := List.Pairwise.filter _ List.nodup_range

theorem sumPerm {l t : List Nat} (u : l.Perm t) : l.sum=t.sum := by
  induction u with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => rw [List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem splitPower {q d : Nat} (hq : q.Prime) (dp : 0<d) (nd : ¬q∣d)
    (e : Nat) :
    (divs (q^(e+1)*d)).Perm (divs d ++ (divs (q^e*d)).map (fun a => a*q)) := by
  have m0 := Nat.mul_pos (Nat.pow_pos (n:=e) hq.pos) dp
  rw [Nat.pow_succ,Nat.mul_right_comm]
  have t0 := Nat.mul_pos m0 hq.pos
  have nd2 : ((divs (q^e*d)).map (fun a => a*q)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (divNd (q^e*d))
    exact fun h e => h (Nat.eq_of_mul_eq_mul_right hq.pos e)
  have ds : ∀ a∈divs d, ∀ b∈(divs (q^e*d)).map (fun a => a*q), a≠b := by
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    rw [eq] at ha
    exact nd (Nat.dvd_trans (Nat.dvd_mul_left _ _) ((divMem dp).mp ha))
  apply (List.perm_ext_iff_of_nodup (divNd _) (List.nodup_append.mpr ⟨divNd _,nd2,ds⟩)).mpr
  intro a
  rw [divMem t0,List.mem_append,divMem dp,List.mem_map]
  constructor
  · intro h
    by_cases u : q∣a
    · obtain ⟨x,rfl⟩ := u
      rw [Nat.mul_comm q x] at h
      exact .inr ⟨x,(divMem m0).mpr ((Nat.mul_dvd_mul_iff_right hq.pos).mp h),Nat.mul_comm _ _⟩
    · have ne := (cop hq u).dvd_of_dvd_mul_right h
      exact .inl (((cop hq u).pow_right e).dvd_of_dvd_mul_left ne)
  · rintro (dd | ⟨x,hx,rfl⟩)
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd dd _) _
    · exact Nat.mul_dvd_mul ((divMem m0).mp hx) (Nat.dvd_refl _)


theorem mapped (q : Nat) (l : List Nat) :
    (l.map (fun x => x*q)).sum=l.sum*q := by
  induction l with
  | nil => rw [List.map_nil,List.sum_nil,Nat.zero_mul]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.add_mul]

theorem primesplit {q d : Nat} (hq : q.Prime) (dp : 0<d) (nd : ¬q∣d)
    (e : Nat) : sigma (q^e*d) = G q (e+1)*sigma d := by
  induction e with
  | zero => rw [Nat.pow_zero,Nat.one_mul,show G q (0+1)=1 by simp [G],Nat.one_mul]
  | succ e ih =>
    have h : sigma (q^(e+1)*d) = sigma d + sigma (q^e*d)*q := by
      unfold sigma
      rw [sumPerm (splitPower hq dp nd e),List.sum_append,mapped]
    rw [h,ih,show G q (e+1+1)=q*G q (e+1)+1 by rfl]
    grind

theorem power {q : Nat} (hq : q.Prime) (e : Nat) :
    sigma (q^e) = G q (e+1) := by
  have nd : ¬q∣1 := fun d => by
    have := Nat.le_of_dvd (by decide) d;have := hq.one_lt;omega
  have h := primesplit hq (by decide : 0<1) nd e
  rwa [Nat.mul_one,one,Nat.mul_one] at h

theorem positive {n : Nat} (hn : 0<n) : 0<sigma n := by
  have dn := (divMem hn).mpr (Nat.dvd_refl n)
  unfold sigma
  generalize divs n=l at *
  induction l with
  | nil => exact (List.not_mem_nil dn).elim
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp dn with rfl|g
    · omega
    have := ih g;omega

theorem multiplicative {x y : Nat} (h : Nat.Coprime x y) :
    sigma (x*y) = sigma x * sigma y := by
  by_cases zy : y=0
  · rw [zy,Nat.mul_zero,zero,Nat.mul_zero]
  have yp : 0<y := by omega
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x=0
    · rw [z,Nat.zero_mul,zero,Nat.zero_mul]
    by_cases o : x=1
    · rw [o,Nat.one_mul,one,Nat.one_mul]
    have xp : 0<x := by omega
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd o
    obtain ⟨i,d,e,nd⟩ := extract hp.one_lt xp
    have pos : 0<d := Nat.pos_of_dvd_of_pos (by rw [e]; exact Nat.dvd_mul_left _ _) xp
    have py : ¬p∣y := by
      intro g
      have t := Nat.dvd_gcd dp g
      rw [Nat.coprime_iff_gcd_eq_one.mp h] at t
      have := Nat.le_of_dvd (by decide) t;have := hp.one_lt;omega
    have n : ¬p∣d*y := fun g => (hp.dvd_mul.mp g).elim nd py
    have id : i≠0 := by intro t;rw [e,t,Nat.pow_zero,Nat.one_mul] at dp;exact nd dp
    have dx := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_lt_of_le hp.one_lt (Nat.le_self_pow id p)) pos
    rw [Nat.one_mul,←e] at dx
    have recd := ih d dx (Nat.Coprime.coprime_dvd_left
      (by rw [e];exact Nat.dvd_mul_left _ _) h)
    rw [e,Nat.mul_assoc,primesplit hp (Nat.mul_pos pos yp) n,primesplit hp pos nd,recd,Nat.mul_assoc]

theorem geometric {q i : Nat} (hq : q.Prime) :
    sigma (q^i) * (q-1) = q^(i+1)-1 := by
  rw [power hq]
  induction i with
  | zero =>
    rw [Nat.pow_one,show G q 1=1 by simp [G],Nat.one_mul]
  | succ i ih =>
    rw [show G q (i+1+1)=q*G q (i+1)+1 by rfl, Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc,ih,Nat.mul_sub,Nat.mul_one,Nat.pow_succ q (i+1),Nat.mul_comm q (q^(i+1))]
    have := Nat.mul_le_mul_right q (Nat.pow_pos hq.pos (n:=i+1))
    rw [Nat.one_mul] at this;have := hq.one_lt;omega

theorem sigmaLaws : Laws sigma := ⟨one,positive,multiplicative,geometric⟩

/-- Concrete divisor-sum obstruction, with no auxiliary function hypotheses.
    This does not decide the positive existence question. -/
theorem sigmaFour {x : Nat} (odd : Odd x) (hit : sigma (sigma (x^2))=2*x*sigma x) :
    ∃ a b c d : Nat, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      a<b ∧ b<c ∧ c<d ∧ a∣sigma (x^2) ∧ b∣sigma (x^2) ∧ c∣sigma (x^2) ∧ d∣sigma (x^2) :=
  obstruction sigmaLaws odd hit

end Rank11
#print axioms Rank11.companion35
#print axioms Rank11.overall
#print axioms Rank11.packing
#print axioms Rank11.data31
#print axioms Rank11.critical31
#print axioms Rank11.critical13
#print axioms Rank11.obstruction
#print axioms Rank11.sigmaLaws
#print axioms Rank11.sigmaFour
