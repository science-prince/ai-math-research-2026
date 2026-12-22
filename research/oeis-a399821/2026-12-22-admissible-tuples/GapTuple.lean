
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Chain
namespace GapTuple
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def walk (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | g :: gs => x :: walk (x + 2 * g) gs

@[simp] theorem head_walk (x : ℕ) (gs : List ℕ) : (walk x gs).head? = some x := by
  cases gs <;> rfl

@[simp] theorem length_walk (x : ℕ) (gs : List ℕ) : (walk x gs).length = gs.length + 1 := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [walk,ih]

theorem chain_walk (d x : ℕ) (gs : List ℕ)
    (h : ∀ g ∈ gs, 0 < g ∧ g ≤ d) :
    (walk x gs).IsChain (fun a b => a < b ∧ b ≤ a + 2*d) := by
  induction gs generalizing x with
  | nil => simp [walk]
  | cons g gs ih =>
    rw [walk,List.isChain_cons,head_walk]
    have hg := h g (by simp)
    refine ⟨?_, ih _ (fun g' hg' => h _ (by simp [hg']))⟩
    intro y hy
    simp at hy
    omega

def Omits (xs : List ℕ) (p : ℕ) : Prop :=
  ∃ r < p, ∀ x ∈ xs, x % p ≠ r

theorem large_omits (xs : List ℕ) (p : ℕ) (hp : xs.length < p) : Omits xs p := by
  let A := xs.toFinset.image (fun i => i % p)
  have hcard : A.card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (Finset.card_image_le.trans (List.toFinset_card_le xs)) hp
  obtain ⟨r, hr, hA⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨r,Finset.mem_range.mp hr,?_⟩
  intro x hx he
  exact hA (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,he⟩)

def boolNF (xs : List ℕ) (ps : List (ℕ×ℕ)) : Bool :=
  ps.all (fun (p,r) => (r < p) && xs.all (fun x => x % p != r))

theorem omitted_from_cert {xs : List ℕ} {ps : List (ℕ×ℕ)} {p r : ℕ}
    (h : boolNF xs ps = true) (hm : (p,r) ∈ ps) : Omits xs p := by
  have hv := List.all_eq_true.mp h (p,r) hm
  change (decide (r < p) && xs.all (fun x => x % p != r)) = true at hv
  rw [Bool.and_eq_true] at hv
  refine ⟨r, of_decide_eq_true hv.1, ?_⟩
  intro x hx he
  have hx' := List.all_eq_true.mp hv.2 x hx
  simp [he] at hx'

def boundedCoverage (m : ℕ) (ps : List (ℕ×ℕ)) : Bool :=
  (List.range (m+1)).all (fun p => !(p.minFac == p) || p == 1 || ps.any (fun q => q.1 == p))

theorem all_omitted {xs : List ℕ} {ps : List (ℕ×ℕ)}
    (hNF : boolNF xs ps = true) (hc : boundedCoverage xs.length ps = true) :
    ∀ p : ℕ, p.Prime → Omits xs p := by
  intro p hp
  by_cases hlarge : xs.length < p
  · exact large_omits _ _ hlarge
  · have h := List.all_eq_true.mp hc p (List.mem_range.mpr (by omega))
    have h' : ps.any (fun q => q.1 == p) = true := by
      simpa [hp.minFac_eq,hp.ne_one] using h
    obtain ⟨⟨q,r⟩,hm,he⟩ := List.any_eq_true.mp h'
    simp at he
    subst q
    exact omitted_from_cert hNF hm

def decode (s : String) := s.toList.map (fun c => c.toNat - 96)

#print axioms chain_walk
#print axioms all_omitted

def marks : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| marks xs

theorem marks_has {x : ℕ} {xs : List ℕ} (h : x ∈ xs) :
    (marks xs).testBit x = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    obtain e | h' := List.mem_cons.mp h
    · subst y
      simp [marks,Nat.testBit_two_pow_self]
    · simp [marks,ih h']


-- Every doubling appends one shifted copy, using only O(log count) operations.
def stripes (p r : ℕ) : ℕ → ℕ
  | 0 => 2 ^ r
  | s+1 =>
      let lo := stripes p r s
      lo ||| (lo <<< (p*2^s))

theorem stripes_has {p r k s : ℕ} (h : k < 2^s) :
    (stripes p r s).testBit (r+p*k) = true := by
  induction s generalizing k with
  | zero =>
    have e : k = 0 := by simp at h; omega
    simp [stripes,e,Nat.testBit_two_pow_self]
  | succ s ih =>
    rw [Nat.pow_succ] at h
    by_cases q : k < 2^s
    · simp [stripes,ih q]
    · have hle : 2^s ≤ k := by omega
      have hsub : k-2^s < 2^s := by omega
      have hmul : p*k = p*(k-2^s)+p*2^s := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have hc : p*2^s ≤ r+p*k := by omega
      have ht : r+p*k-p*2^s = r+p*(k-2^s) := by omega
      simp [stripes,hc,ht,ih hsub]

def stripeLevel (t p : ℕ) : ℕ := (t/p).log2+1

theorem walk_bound {x y : ℕ} {gs : List ℕ} (h : y ∈ walk x gs) :
    y ≤ x + 2 * gs.sum := by
  induction gs generalizing x with
  | nil => simp [walk] at h ⊢; omega
  | cons g gs ih =>
    simp [walk, List.sum_cons] at h ⊢
    obtain h | h := h
    · omega
    · have h' := ih h
      omega

def bitmapCheck (B t : ℕ) (ps : List (ℕ×ℕ)) : Bool :=
  ps.all fun (p,r) => (r < p) && (B &&& stripes p r (stripeLevel t p) == 0)

theorem bitmap_omits {xs : List ℕ} {ps : List (ℕ×ℕ)} {p r B t : ℕ}
    (hx : ∀ x ∈ xs, x ≤ t) (hb : B = marks xs)
    (hc : bitmapCheck B t ps = true) (hm : (p,r) ∈ ps) : Omits xs p := by
  have hv := List.all_eq_true.mp hc (p,r) hm
  change (decide (r<p) && (B &&& stripes p r (stripeLevel t p) == 0)) = true at hv
  rw [Bool.and_eq_true] at hv
  have hz : B &&& stripes p r (stripeLevel t p) = 0 := by simpa using hv.2
  have hr : r < p := of_decide_eq_true hv.1
  refine ⟨r, hr, ?_⟩
  intro x hmem heq
  have hdiv := Nat.div_le_div_right (c:=p) (hx x hmem)
  have hs := stripes_has (p:=p) (r:=r) (k:=x/p) (s:=stripeLevel t p)
    (lt_of_le_of_lt hdiv Nat.lt_log2_self)
  have ht : r+p*(x/p)=x := by rw [← heq, Nat.mod_add_div]
  rw [ht] at hs
  have hh := marks_has hmem
  rw [← hb] at hh
  have hh' := Nat.testBit_land B (stripes p r (stripeLevel t p)) x
  simp [hz,hh,hs] at hh'

theorem bitmap_all {xs : List ℕ} {ps : List (ℕ×ℕ)} {B t : ℕ}
    (hx : ∀ x ∈ xs, x ≤ t) (hb : B = marks xs)
    (hc : bitmapCheck B t ps = true) (hcover : boundedCoverage xs.length ps = true) :
    ∀ p : ℕ, p.Prime → Omits xs p := by
  intro p hp
  by_cases hlarge : xs.length < p
  · exact large_omits _ _ hlarge
  · have h := List.all_eq_true.mp hcover p (List.mem_range.mpr (by omega))
    have h' : ps.any (fun q => q.1 == p) = true := by
      simpa [hp.minFac_eq,hp.ne_one] using h
    obtain ⟨⟨q,r⟩,hm,he⟩ := List.any_eq_true.mp h'
    simp at he
    subst q
    exact bitmap_omits hx hb hc hm
#print axioms walk_bound
#print axioms bitmap_all

def s9 : String := "abfdbfcacbdedcbcdhfacce"
def ps9 : List (ℕ×ℕ) := [(2,1),(3,1),(5,4),(7,3),(11,10),(13,7),(17,12),(19,14),(23,13)]
def a9 := walk 0 (decode s9)
def bits9 : ℕ := 0x40104140040004041104040101105040044040045
theorem a9_card : a9.length = 24 := by decide +kernel
theorem a9_gaps : (decode s9).all (fun g => (0 < g && g ≤ 9)) = true := by decide +kernel
theorem a9_span : 2 * (decode s9).sum = 162 := by decide +kernel
theorem a9_bits : bits9 = marks a9 := by decide +kernel
theorem a9_mod : bitmapCheck bits9 162 ps9 = true := by decide +kernel
theorem a9_cover : boundedCoverage 24 ps9 = true := by decide +kernel
theorem a9_checked_prefix :
    a9.length = 24 ∧ (a9.head? = some 0) ∧
    a9.IsChain (fun a b => a < b ∧ b ≤ a+2*9) ∧
    (∀ p : ℕ, p.Prime → Omits a9 p) := by
  refine ⟨a9_card, head_walk 0 _, chain_walk 9 0 _ ?_, ?_⟩
  · intro g hg
    have h := List.all_eq_true.mp a9_gaps g hg
    rw [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  · refine bitmap_all (B:=bits9) (t:=162) (ps:=ps9) ?_ a9_bits a9_mod ?_
    · intro x hx
      have ha := walk_bound hx
      rw [a9_span] at ha
      exact ha
    · rw [a9_card]
      exact a9_cover
#print axioms a9_checked_prefix


def s10 : String := "cafbgeaedhccdbdedbaciej"
def ps10 : List (ℕ×ℕ) := [(2,1),(3,1),(5,2),(7,2),(11,1),(13,2),(17,1),(19,15),(23,17)]
def a10 := walk 0 (decode s10)
def bits10 : ℕ := 0x4000040100004144040101101041000101005004001100141
theorem a10_card : a10.length = 24 := by decide +kernel
theorem a10_gaps : (decode s10).all (fun g => (0 < g && g ≤ 10)) = true := by decide +kernel
theorem a10_span : 2 * (decode s10).sum = 194 := by decide +kernel
theorem a10_bits : bits10 = marks a10 := by decide +kernel
theorem a10_mod : bitmapCheck bits10 194 ps10 = true := by decide +kernel
theorem a10_cover : boundedCoverage 24 ps10 = true := by decide +kernel
theorem a10_checked_prefix :
    a10.length = 24 ∧ (a10.head? = some 0) ∧
    a10.IsChain (fun a b => a < b ∧ b ≤ a+2*10) ∧
    (∀ p : ℕ, p.Prime → Omits a10 p) := by
  refine ⟨a10_card, head_walk 0 _, chain_walk 10 0 _ ?_, ?_⟩
  · intro g hg
    have h := List.all_eq_true.mp a10_gaps g hg
    rw [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  · refine bitmap_all (B:=bits10) (t:=194) (ps:=ps10) ?_ a10_bits a10_mod ?_
    · intro x hx
      have ha := walk_bound hx
      rw [a10_span] at ha
      exact ha
    · rw [a10_card]
      exact a10_cover
#print axioms a10_checked_prefix


def s11 : String := "ahfjedbgcbfaeiaecgfbcgk"
def ps11 : List (ℕ×ℕ) := [(2,1),(3,1),(5,4),(7,6),(11,1),(13,12),(17,15),(19,9),(23,13)]
def a11 := walk 0 (decode s11)
def bits11 : ℕ := 0x1000004001044004001040140001005001104001101004000040040005
theorem a11_card : a11.length = 24 := by decide +kernel
theorem a11_gaps : (decode s11).all (fun g => (0 < g && g ≤ 11)) = true := by decide +kernel
theorem a11_span : 2 * (decode s11).sum = 228 := by decide +kernel
theorem a11_bits : bits11 = marks a11 := by decide +kernel
theorem a11_mod : bitmapCheck bits11 228 ps11 = true := by decide +kernel
theorem a11_cover : boundedCoverage 24 ps11 = true := by decide +kernel
theorem a11_checked_prefix :
    a11.length = 24 ∧ (a11.head? = some 0) ∧
    a11.IsChain (fun a b => a < b ∧ b ≤ a+2*11) ∧
    (∀ p : ℕ, p.Prime → Omits a11 p) := by
  refine ⟨a11_card, head_walk 0 _, chain_walk 11 0 _ ?_, ?_⟩
  · intro g hg
    have h := List.all_eq_true.mp a11_gaps g hg
    rw [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  · refine bitmap_all (B:=bits11) (t:=228) (ps:=ps11) ?_ a11_bits a11_mod ?_
    · intro x hx
      have ha := walk_bound hx
      rw [a11_span] at ha
      exact ha
    · rw [a11_card]
      exact a11_cover
#print axioms a11_checked_prefix


def s12 : String := "dbgfbcaedkacfefjejcfeca"
def ps12 : List (ℕ×ℕ) := [(2,1),(3,1),(5,4),(7,2),(11,3),(13,4),(17,2),(19,2),(23,20)]
def a12 := walk 0 (decode s12)
def bits12 : ℕ := 0x5040100104000040100001001004004140000101005044004001101
theorem a12_card : a12.length = 24 := by decide +kernel
theorem a12_gaps : (decode s12).all (fun g => (0 < g && g ≤ 12)) = true := by decide +kernel
theorem a12_span : 2 * (decode s12).sum = 218 := by decide +kernel
theorem a12_bits : bits12 = marks a12 := by decide +kernel
theorem a12_mod : bitmapCheck bits12 218 ps12 = true := by decide +kernel
theorem a12_cover : boundedCoverage 24 ps12 = true := by decide +kernel
theorem a12_checked_prefix :
    a12.length = 24 ∧ (a12.head? = some 0) ∧
    a12.IsChain (fun a b => a < b ∧ b ≤ a+2*12) ∧
    (∀ p : ℕ, p.Prime → Omits a12 p) := by
  refine ⟨a12_card, head_walk 0 _, chain_walk 12 0 _ ?_, ?_⟩
  · intro g hg
    have h := List.all_eq_true.mp a12_gaps g hg
    rw [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  · refine bitmap_all (B:=bits12) (t:=218) (ps:=ps12) ?_ a12_bits a12_mod ?_
    · intro x hx
      have ha := walk_bound hx
      rw [a12_span] at ha
      exact ha
    · rw [a12_card]
      exact a12_cover
#print axioms a12_checked_prefix

end GapTuple
