import SyntheticPeriods
import CompactTail

namespace CubicImageMemo
open CubicSyntheticPeriods CubicInitSharedPhase CubicInitPhaseRows CubicInitCachedImage
open CubicForbiddenGroupBit CubicCompactTail

structure CachedImage where
  modulus : Nat
  image : Nat
  high : 1<modulus
  valid : image=cubicImage modulus

def excludes (c : CachedImage) (marks : Nat) : Bool :=
  c.image &&& marks==0

theorem hit (c : CachedImage) (a : Nat) (ha : a<c.modulus) :
    c.image.testBit (subtractMod (a^3) a c.modulus)=true := by
  rw [c.valid,cubicImage,bits_spec]
  exact ⟨a,List.mem_range.mpr ha,rfl⟩

theorem ready_from_disjoint (c : CachedImage) (marks : Nat) (safe : excludes c marks=true) :
    readyCompact c.modulus (.bits marks)=true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true c.high,List.all_eq_true.mpr ?_⟩
  intro a ha
  have hx := hit c a (List.mem_range.mp ha)
  let r := subtractMod (a^3) a c.modulus
  have z := congrArg (fun w : Nat=>w.testBit r) (beq_iff_eq.mp safe)
  change (c.image &&& marks).testBit r=(0:Nat).testBit r at z
  have z0 : (0:Nat).testBit r=false := by simp
  rw [z0,Nat.testBit_and,hx,Bool.true_and] at z
  change (!marks.testBit r)=true
  rw [z]
  decide

def viaMemo (c : CachedImage) (marks : Nat) (safe : excludes c marks=true) : CheckedMark :=
  ⟨c.modulus,.bits marks,ready_from_disjoint c marks safe⟩

def c37 : CachedImage := ⟨37,cubicImage 37,by decide,rfl⟩

theorem actually_empty : excludes c37 (2^26)=true := by decide +kernel
theorem genuine_value_rejected : excludes c37 1=false := by decide +kernel

#print axioms hit
#print axioms ready_from_disjoint
#print axioms actually_empty
#print axioms genuine_value_rejected
end CubicImageMemo
