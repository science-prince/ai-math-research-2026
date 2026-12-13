import OMAStatements.S_mo_138244
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

-- Problem: The distance between two farthest points on the Bolza surface?
-- Upstream: formal-conjectures statements/mo-138244.lean:0 (declaration OMA.S_mo_138244.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace BolzaSurfaceProof

open OMA.S_mo_138244

private lemma mat3Mul_assoc (A B C : Fin 3 → Fin 3 → ℝ) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  funext i j
  simp only [mat3Mul]
  ring

private lemma mat3Vec_mul (A B : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    mat3Vec (mat3Mul A B) v = mat3Vec A (mat3Vec B v) := by
  funext i
  simp only [mat3Vec, mat3Mul]
  ring

private lemma mat3Mul_id_left (A : Fin 3 → Fin 3 → ℝ) :
    mat3Mul mat3Id A = A := by
  funext i j
  fin_cases i <;> simp [mat3Mul, mat3Id]

private lemma mat3Mul_id_right (A : Fin 3 → Fin 3 → ℝ) :
    mat3Mul A mat3Id = A := by
  funext i j
  fin_cases j <;> simp [mat3Mul, mat3Id]

private lemma bolza_ab_id {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2 = 1 := by
  linear_combination -4 * (1 + q) ^ 2 * hs - 8 * (1 + q) * hq

private lemma minkInner_rot45 {q : ℝ} (hq : q ^ 2 = 2) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (rot45 q) u) (mat3Vec (rot45 q) v) = minkInner u v := by
  simp only [minkInner, mat3Vec, rot45]
  linear_combination ((u 0 * v 0 + u 1 * v 1) / 2) * hq

private lemma minkInner_rot45Inv {q : ℝ} (hq : q ^ 2 = 2) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (rot45Inv q) u) (mat3Vec (rot45Inv q) v) = minkInner u v := by
  simp only [minkInner, mat3Vec, rot45Inv]
  linear_combination ((u 0 * v 0 + u 1 * v 1) / 2) * hq

private lemma minkInner_bolzaT {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q)
    (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaT q s) u) (mat3Vec (bolzaT q s) v) = minkInner u v := by
  have hab := bolza_ab_id hq hs
  simp only [minkInner, mat3Vec, bolzaT]
  linear_combination (u 0 * v 0 - u 2 * v 2) * hab

private lemma minkInner_bolzaGen {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q)
    (k : Fin 4) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGen q s k) u) (mat3Vec (bolzaGen q s k) v) = minkInner u v := by
  fin_cases k
  · exact minkInner_bolzaT hq hs u v
  · simp only [bolzaGen, mat3Vec_mul]
    rw [minkInner_rot45 hq, minkInner_bolzaT hq hs, minkInner_rot45Inv hq]
  · simp only [bolzaGen, mat3Vec_mul]
    rw [minkInner_rot45 hq, minkInner_rot45 hq, minkInner_bolzaT hq hs,
        minkInner_rot45Inv hq, minkInner_rot45Inv hq]
  · simp only [bolzaGen, mat3Vec_mul]
    rw [minkInner_rot45 hq, minkInner_rot45 hq, minkInner_rot45 hq, minkInner_bolzaT hq hs,
        minkInner_rot45Inv hq, minkInner_rot45Inv hq, minkInner_rot45Inv hq]

private lemma rot45_mul_inv {q : ℝ} (hq : q ^ 2 = 2) :
    mat3Mul (rot45 q) (rot45Inv q) = mat3Id := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, rot45, rot45Inv, mat3Id] <;>
    linear_combination (1 / 2 : ℝ) * hq

private lemma rot45Inv_mul {q : ℝ} (hq : q ^ 2 = 2) :
    mat3Mul (rot45Inv q) (rot45 q) = mat3Id := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, rot45, rot45Inv, mat3Id] <;>
    linear_combination (1 / 2 : ℝ) * hq

private lemma bolzaT_mul_inv {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaT q s) (bolzaTInv q s) = mat3Id := by
  have hab := bolza_ab_id hq hs
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, bolzaT, bolzaTInv, mat3Id] <;>
    (first | linear_combination hab | ring)

private lemma bolzaTInv_mul {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaTInv q s) (bolzaT q s) = mat3Id := by
  have hab := bolza_ab_id hq hs
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, bolzaT, bolzaTInv, mat3Id] <;>
    (first | linear_combination hab | ring)

private lemma bolzaGen_inverses {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (k : Fin 4) :
    mat3Mul (bolzaGen q s k) (bolzaGenInv q s k) = mat3Id ∧
    mat3Mul (bolzaGenInv q s k) (bolzaGen q s k) = mat3Id := by
  have hR1 := rot45_mul_inv hq
  have hR2 := rot45Inv_mul hq
  have hT1 := bolzaT_mul_inv hq hs
  have hT2 := bolzaTInv_mul hq hs
  fin_cases k <;> constructor <;>
    simp only [bolzaGen, bolzaGenInv]
  · exact hT1
  · exact hT2
  · simp only [mat3Mul_assoc]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (bolzaT q s) (bolzaTInv q s), hT1, mat3Mul_id_left, hR1]
  · simp only [mat3Mul_assoc]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (bolzaTInv q s) (bolzaT q s), hT2, mat3Mul_id_left, hR1]
  · simp only [mat3Mul_assoc]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (bolzaT q s) (bolzaTInv q s), hT1, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45 q) (rot45Inv q), hR1, mat3Mul_id_left, hR1]
  · simp only [mat3Mul_assoc]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (bolzaTInv q s) (bolzaT q s), hT2, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45 q) (rot45Inv q), hR1, mat3Mul_id_left, hR1]
  · simp only [mat3Mul_assoc]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (bolzaT q s) (bolzaTInv q s), hT1, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45 q) (rot45Inv q), hR1, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45 q) (rot45Inv q), hR1, mat3Mul_id_left, hR1]
  · simp only [mat3Mul_assoc]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left,
        ← mat3Mul_assoc (bolzaTInv q s) (bolzaT q s), hT2, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45 q) (rot45Inv q), hR1, mat3Mul_id_left,
        ← mat3Mul_assoc (rot45 q) (rot45Inv q), hR1, mat3Mul_id_left, hR1]

private def diagFlip : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -1
  | 1, 1 => -1
  | 2, 2 => 1
  | _, _ => 0

private def rot90 : Fin 3 → Fin 3 → ℝ
  | 0, 1 => -1
  | 1, 0 => 1
  | 2, 2 => 1
  | _, _ => 0

private def rot90Inv : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 1
  | 1, 0 => -1
  | 2, 2 => 1
  | _, _ => 0

private lemma rot45_sq {q : ℝ} (hq : q ^ 2 = 2) :
    mat3Mul (rot45 q) (rot45 q) = rot90 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, rot45, rot90] <;>
    (first | linear_combination (1 / 2 : ℝ) * hq | linear_combination -(1 / 2 : ℝ) * hq)

private lemma rot45Inv_sq {q : ℝ} (hq : q ^ 2 = 2) :
    mat3Mul (rot45Inv q) (rot45Inv q) = rot90Inv := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, rot45Inv, rot90Inv] <;>
    (first | linear_combination (1 / 2 : ℝ) * hq | linear_combination -(1 / 2 : ℝ) * hq)

private lemma rot45Inv_pow4 {q : ℝ} (hq : q ^ 2 = 2) :
    mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (rot45Inv q))) = diagFlip := by
  rw [← mat3Mul_assoc (rot45Inv q) (rot45Inv q), rot45Inv_sq hq]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, rot90Inv, diagFlip]

private lemma diagFlip_sq : mat3Mul diagFlip diagFlip = mat3Id := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, diagFlip, mat3Id]

private lemma diagFlip_comm_rot45 (q : ℝ) :
    mat3Mul diagFlip (rot45 q) = mat3Mul (rot45 q) diagFlip := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, diagFlip, rot45]

private lemma diagFlip_comm_rot45Inv (q : ℝ) :
    mat3Mul diagFlip (rot45Inv q) = mat3Mul (rot45Inv q) diagFlip := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, diagFlip, rot45Inv]

private lemma diagFlip_bolzaT (q s : ℝ) :
    mat3Mul diagFlip (bolzaT q s) = mat3Mul (bolzaTInv q s) diagFlip := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, diagFlip, bolzaT, bolzaTInv]

private lemma diagFlip_bolzaTInv (q s : ℝ) :
    mat3Mul diagFlip (bolzaTInv q s) = mat3Mul (bolzaT q s) diagFlip := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, diagFlip, bolzaT, bolzaTInv]

private def bolzaW (q s : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -10 * q - 14
  | 0, 1 => 6 * q + 9
  | 0, 2 => 5 * q * s + 8 * s
  | 1, 0 => 2 * q + 3
  | 1, 1 => -2 * q - 2
  | 1, 2 => -q * s - 2 * s
  | 2, 0 => -5 * q * s - 6 * s
  | 2, 1 => 3 * q * s + 4 * s
  | 2, 2 => 12 * q + 17

private def bolzaW2 (q s : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -20 * q - 29
  | 0, 1 => 8 * q + 12
  | 0, 2 => 10 * q * s + 14 * s
  | 1, 0 => 8 * q + 12
  | 1, 1 => -4 * q - 5
  | 1, 2 => -4 * q * s - 6 * s
  | 2, 0 => -10 * q * s - 14 * s
  | 2, 1 => 4 * q * s + 6 * s
  | 2, 2 => 24 * q + 33

private lemma bolzaW_eq {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaT q s) (mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (rot45 q))) =
      bolzaW q s := by
  have hq3 : q ^ 3 = 2 * q := by linear_combination q * hq
  have hq4 : q ^ 4 = 4 := by linear_combination (q ^ 2 + 2) * hq
  funext i j
  fin_cases i <;> fin_cases j <;>
    (simp [mat3Mul, bolzaT, bolzaTInv, rot45, bolzaW];
     try ring_nf;
     try simp only [hs, hq, hq3, hq4];
     try ring_nf;
     try simp only [hq];
     try ring)

private lemma bolzaW_sq {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaW q s) (bolzaW q s) = bolzaW2 q s := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    (simp [mat3Mul, bolzaW, bolzaW2];
     try ring_nf;
     try simp only [hs, hq];
     try ring_nf;
     try simp only [hq];
     try ring)

private lemma bolzaW2_sq {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaW2 q s) (bolzaW2 q s) = mat3Id := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    (simp [mat3Mul, bolzaW2, mat3Id];
     try ring_nf;
     try simp only [hs, hq];
     try ring_nf;
     try simp only [hq];
     try ring)

private lemma surface_relation {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    let a := bolzaGen q s 0
    let b' := bolzaGenInv q s 1
    let c := bolzaGen q s 2
    let d' := bolzaGenInv q s 3
    let aInv := bolzaGenInv q s 0
    let b'Inv := bolzaGen q s 1
    let cInv := bolzaGenInv q s 2
    let d'Inv := bolzaGen q s 3
    mat3Mul a (mat3Mul b' (mat3Mul c (mat3Mul d'
      (mat3Mul aInv (mat3Mul b'Inv (mat3Mul cInv d'Inv)))))) = mat3Id := by
  dsimp only
  have hR1 := rot45_mul_inv hq
  have hR2 := rot45Inv_mul hq
  have hW := bolzaW_eq hq hs
  have hW2 := bolzaW_sq hq hs
  have hW4 := bolzaW2_sq hq hs
  have hJ4 := rot45Inv_pow4 hq
  have hFirst :
      mat3Mul (bolzaGen q s 0) (mat3Mul (bolzaGenInv q s 1)
        (mat3Mul (bolzaGen q s 2) (bolzaGenInv q s 3))) =
      mat3Mul (bolzaW2 q s) diagFlip := by
    simp only [bolzaGen, bolzaGenInv, mat3Mul_assoc]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left]
    rw [← mat3Mul_assoc (rot45Inv q) (rot45 q), hR2, mat3Mul_id_left]
    have hRR : mat3Mul (rot45 q) (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q)
        (mat3Mul (rot45Inv q) (rot45Inv q)))) =
        mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (rot45Inv q)) := by
      rw [← mat3Mul_assoc (rot45 q) (rot45Inv q), hR1, mat3Mul_id_left]
    rw [← hRR]
    rw [show mat3Mul (bolzaT q s) (mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (mat3Mul (rot45 q)
          (mat3Mul (bolzaT q s) (mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (mat3Mul (rot45 q)
          (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (rot45Inv q))))))))))) =
        mat3Mul (mat3Mul (bolzaT q s) (mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (rot45 q))))
          (mat3Mul (mat3Mul (bolzaT q s) (mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (rot45 q))))
            (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (rot45Inv q))))) by
      simp only [mat3Mul_assoc]]
    rw [hW, hJ4, ← mat3Mul_assoc, hW2]
  have hSecond :
      mat3Mul (bolzaGenInv q s 0) (mat3Mul (bolzaGen q s 1)
        (mat3Mul (bolzaGenInv q s 2) (bolzaGen q s 3))) =
      mat3Mul diagFlip (bolzaW2 q s) := by
    have h0 : bolzaGenInv q s 0 = mat3Mul diagFlip (mat3Mul (bolzaGen q s 0) diagFlip) := by
      simp only [bolzaGen, bolzaGenInv]
      rw [← mat3Mul_assoc, diagFlip_bolzaT, mat3Mul_assoc, diagFlip_sq, mat3Mul_id_right]
    have h1 : bolzaGen q s 1 = mat3Mul diagFlip (mat3Mul (bolzaGenInv q s 1) diagFlip) := by
      simp only [bolzaGen, bolzaGenInv, mat3Mul_assoc]
      rw [← mat3Mul_assoc diagFlip (rot45 q), diagFlip_comm_rot45, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (bolzaTInv q s), diagFlip_bolzaTInv, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45Inv q), diagFlip_comm_rot45Inv, mat3Mul_assoc,
          diagFlip_sq, mat3Mul_id_right]
    have h2 : bolzaGenInv q s 2 = mat3Mul diagFlip (mat3Mul (bolzaGen q s 2) diagFlip) := by
      simp only [bolzaGen, bolzaGenInv, mat3Mul_assoc]
      rw [← mat3Mul_assoc diagFlip (rot45 q), diagFlip_comm_rot45, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45 q), diagFlip_comm_rot45, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (bolzaT q s), diagFlip_bolzaT, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45Inv q), diagFlip_comm_rot45Inv, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45Inv q), diagFlip_comm_rot45Inv, mat3Mul_assoc,
          diagFlip_sq, mat3Mul_id_right]
    have h3 : bolzaGen q s 3 = mat3Mul diagFlip (mat3Mul (bolzaGenInv q s 3) diagFlip) := by
      simp only [bolzaGen, bolzaGenInv, mat3Mul_assoc]
      rw [← mat3Mul_assoc diagFlip (rot45 q), diagFlip_comm_rot45, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45 q), diagFlip_comm_rot45, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45 q), diagFlip_comm_rot45, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (bolzaTInv q s), diagFlip_bolzaTInv, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45Inv q), diagFlip_comm_rot45Inv, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45Inv q), diagFlip_comm_rot45Inv, mat3Mul_assoc,
          ← mat3Mul_assoc diagFlip (rot45Inv q), diagFlip_comm_rot45Inv, mat3Mul_assoc,
          diagFlip_sq, mat3Mul_id_right]
    rw [h0, h1, h2, h3]
    simp only [mat3Mul_assoc]
    rw [← mat3Mul_assoc diagFlip diagFlip, diagFlip_sq, mat3Mul_id_left]
    rw [← mat3Mul_assoc diagFlip diagFlip, diagFlip_sq, mat3Mul_id_left]
    rw [← mat3Mul_assoc diagFlip diagFlip, diagFlip_sq, mat3Mul_id_left]
    rw [show mat3Mul diagFlip (mat3Mul (bolzaGen q s 0) (mat3Mul (bolzaGenInv q s 1)
          (mat3Mul (bolzaGen q s 2) (mat3Mul (bolzaGenInv q s 3) diagFlip)))) =
        mat3Mul diagFlip (mat3Mul (mat3Mul (bolzaGen q s 0) (mat3Mul (bolzaGenInv q s 1)
          (mat3Mul (bolzaGen q s 2) (bolzaGenInv q s 3)))) diagFlip) by
      simp only [mat3Mul_assoc]]
    rw [hFirst, mat3Mul_assoc, diagFlip_sq, mat3Mul_id_right]
  rw [show mat3Mul (bolzaGen q s 0) (mat3Mul (bolzaGenInv q s 1) (mat3Mul (bolzaGen q s 2)
        (mat3Mul (bolzaGenInv q s 3) (mat3Mul (bolzaGenInv q s 0) (mat3Mul (bolzaGen q s 1)
        (mat3Mul (bolzaGenInv q s 2) (bolzaGen q s 3))))))) =
      mat3Mul (mat3Mul (bolzaGen q s 0) (mat3Mul (bolzaGenInv q s 1)
        (mat3Mul (bolzaGen q s 2) (bolzaGenInv q s 3))))
      (mat3Mul (bolzaGenInv q s 0) (mat3Mul (bolzaGen q s 1)
        (mat3Mul (bolzaGenInv q s 2) (bolzaGen q s 3)))) by
    simp only [mat3Mul_assoc]]
  rw [hFirst, hSecond, mat3Mul_assoc, ← mat3Mul_assoc diagFlip diagFlip,
      diagFlip_sq, mat3Mul_id_left, hW4]

-- Orbit images of bolzaOrigin under generators and their inverses
private lemma rot45Inv_origin (q : ℝ) :
    mat3Vec (rot45Inv q) bolzaOrigin = bolzaOrigin := by
  funext i; fin_cases i <;> simp [mat3Vec, rot45Inv, bolzaOrigin]

private lemma minkInner_origin (p : Fin 3 → ℝ) :
    -minkInner p bolzaOrigin = p 2 := by
  simp [minkInner, bolzaOrigin]

private lemma gen_origin_mink {q s : ℝ} (hq : q ^ 2 = 2) (p : Fin 3 → ℝ) :
    (-minkInner p (mat3Vec (bolzaGen q s 0) bolzaOrigin) =
      (5 + 4 * q) * p 2 - 2 * (1 + q) * s * p 0) ∧
    (-minkInner p (mat3Vec (bolzaGenInv q s 0) bolzaOrigin) =
      (5 + 4 * q) * p 2 + 2 * (1 + q) * s * p 0) ∧
    (-minkInner p (mat3Vec (bolzaGen q s 1) bolzaOrigin) =
      (5 + 4 * q) * p 2 - q * (1 + q) * s * (p 0 + p 1)) ∧
    (-minkInner p (mat3Vec (bolzaGenInv q s 1) bolzaOrigin) =
      (5 + 4 * q) * p 2 + q * (1 + q) * s * (p 0 + p 1)) ∧
    (-minkInner p (mat3Vec (bolzaGen q s 2) bolzaOrigin) =
      (5 + 4 * q) * p 2 - 2 * (1 + q) * s * p 1) ∧
    (-minkInner p (mat3Vec (bolzaGenInv q s 2) bolzaOrigin) =
      (5 + 4 * q) * p 2 + 2 * (1 + q) * s * p 1) ∧
    (-minkInner p (mat3Vec (bolzaGen q s 3) bolzaOrigin) =
      (5 + 4 * q) * p 2 - q * (1 + q) * s * (-p 0 + p 1)) ∧
    (-minkInner p (mat3Vec (bolzaGenInv q s 3) bolzaOrigin) =
      (5 + 4 * q) * p 2 + q * (1 + q) * s * (-p 0 + p 1)) := by
  have hR2 := rot45_sq hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bolzaGen, mat3Vec, bolzaT, bolzaOrigin, minkInner]; ring
  · simp [bolzaGenInv, mat3Vec, bolzaTInv, bolzaOrigin, minkInner]; ring
  · simp only [bolzaGen, mat3Vec_mul, rot45Inv_origin]
    simp [mat3Vec, rot45, bolzaT, bolzaOrigin, minkInner]; ring
  · simp only [bolzaGenInv, mat3Vec_mul, rot45Inv_origin]
    simp [mat3Vec, rot45, bolzaTInv, bolzaOrigin, minkInner]; ring
  · simp only [bolzaGen, mat3Vec_mul, rot45Inv_origin]
    rw [← mat3Vec_mul (rot45 q) (rot45 q), hR2]
    simp [mat3Vec, rot90, bolzaT, bolzaOrigin, minkInner]; ring
  · simp only [bolzaGenInv, mat3Vec_mul, rot45Inv_origin]
    rw [← mat3Vec_mul (rot45 q) (rot45 q), hR2]
    simp [mat3Vec, rot90, bolzaTInv, bolzaOrigin, minkInner]; ring
  · simp only [bolzaGen, mat3Vec_mul, rot45Inv_origin]
    rw [← mat3Vec_mul (rot45 q) (rot45 q), hR2]
    simp [mat3Vec, rot90, rot45, bolzaT, bolzaOrigin, minkInner]; ring
  · simp only [bolzaGenInv, mat3Vec_mul, rot45Inv_origin]
    rw [← mat3Vec_mul (rot45 q) (rot45 q), hR2]
    simp [mat3Vec, rot90, rot45, bolzaTInv, bolzaOrigin, minkInner]; ring

private lemma inDirichlet_iff {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs0 : 0 < s)
    (p : Fin 3 → ℝ) :
    inDirichlet q s p ↔
      s * |p 0| ≤ 2 * p 2 ∧ s * |p 1| ≤ 2 * p 2 ∧ s * (|p 0| + |p 1|) ≤ 2 * q * p 2 := by
  have h1q : 0 < 1 + q := by linarith
  have h2q : 0 < 2 * (1 + q) := by linarith
  have hq1q : 0 < q * (1 + q) := mul_pos hq0 h1q
  obtain ⟨h0, h0i, h1, h1i, h2, h2i, h3, h3i⟩ := gen_origin_mink hq p
  have hDir : inDirichlet q s p ↔
      (p 2 ≤ (5 + 4 * q) * p 2 - 2 * (1 + q) * s * p 0 ∧
       p 2 ≤ (5 + 4 * q) * p 2 + 2 * (1 + q) * s * p 0) ∧
      (p 2 ≤ (5 + 4 * q) * p 2 - q * (1 + q) * s * (p 0 + p 1) ∧
       p 2 ≤ (5 + 4 * q) * p 2 + q * (1 + q) * s * (p 0 + p 1)) ∧
      (p 2 ≤ (5 + 4 * q) * p 2 - 2 * (1 + q) * s * p 1 ∧
       p 2 ≤ (5 + 4 * q) * p 2 + 2 * (1 + q) * s * p 1) ∧
      (p 2 ≤ (5 + 4 * q) * p 2 - q * (1 + q) * s * (-p 0 + p 1) ∧
       p 2 ≤ (5 + 4 * q) * p 2 + q * (1 + q) * s * (-p 0 + p 1)) := by
    constructor
    · intro h
      have c0 := h 0; have c1 := h 1; have c2 := h 2; have c3 := h 3
      rw [minkInner_origin, h0, h0i] at c0
      rw [minkInner_origin, h1, h1i] at c1
      rw [minkInner_origin, h2, h2i] at c2
      rw [minkInner_origin, h3, h3i] at c3
      exact ⟨c0, c1, c2, c3⟩
    · rintro ⟨c0, c1, c2, c3⟩ k
      match k with
      | 0 => rw [minkInner_origin, h0, h0i]; exact c0
      | 1 => rw [minkInner_origin, h1, h1i]; exact c1
      | 2 => rw [minkInner_origin, h2, h2i]; exact c2
      | 3 => rw [minkInner_origin, h3, h3i]; exact c3
  rw [hDir]
  have h_abs_gen : ∀ x : ℝ,
      (p 2 ≤ (5 + 4 * q) * p 2 - 2 * (1 + q) * s * x ∧
       p 2 ≤ (5 + 4 * q) * p 2 + 2 * (1 + q) * s * x) ↔
      s * |x| ≤ 2 * p 2 := by
    intro x
    have hle : ∀ y : ℝ, (p 2 ≤ (5 + 4 * q) * p 2 - 2 * (1 + q) * y) ↔ y ≤ 2 * p 2 := by
      intro y
      constructor
      · intro hy; nlinarith [h2q]
      · intro hy; nlinarith [h2q]
    constructor
    · rintro ⟨ha, hb⟩
      have hpos : s * x ≤ 2 * p 2 := (hle (s * x)).mp (by linarith)
      have hneg : -(s * x) ≤ 2 * p 2 := (hle (-(s * x))).mp (by linarith)
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; exact hpos
      · rw [abs_of_neg hx]; linarith
    · intro h
      have hx1 : s * x ≤ 2 * p 2 :=
        le_trans (mul_le_mul_of_nonneg_left (le_abs_self x) (le_of_lt hs0)) h
      have hx2 : -(s * x) ≤ 2 * p 2 := by
        have := mul_le_mul_of_nonneg_left (neg_le_abs x) (le_of_lt hs0)
        linarith
      exact ⟨by linarith [(hle (s * x)).mpr hx1], by linarith [(hle (-(s * x))).mpr hx2]⟩
  have h_sum :
      ((p 2 ≤ (5 + 4 * q) * p 2 - q * (1 + q) * s * (p 0 + p 1) ∧
        p 2 ≤ (5 + 4 * q) * p 2 + q * (1 + q) * s * (p 0 + p 1)) ∧
       (p 2 ≤ (5 + 4 * q) * p 2 - q * (1 + q) * s * (-p 0 + p 1) ∧
        p 2 ≤ (5 + 4 * q) * p 2 + q * (1 + q) * s * (-p 0 + p 1))) ↔
      s * (|p 0| + |p 1|) ≤ 2 * q * p 2 := by
    have hq4 : 4 * (1 + q) = q * (1 + q) * (2 * q) := by linear_combination -2 * (1 + q) * hq
    have hle : ∀ y : ℝ, (p 2 ≤ (5 + 4 * q) * p 2 - q * (1 + q) * y) ↔ y ≤ 2 * q * p 2 := by
      intro y
      have hrew : (5 + 4 * q) * p 2 - q * (1 + q) * y - p 2 =
          q * (1 + q) * (2 * q * p 2 - y) := by
        linear_combination p 2 * hq4
      constructor
      · intro hy; nlinarith [hq1q, hrew]
      · intro hy; nlinarith [hq1q, hrew]
    constructor
    · rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
      have hpp : s * (p 0 + p 1) ≤ 2 * q * p 2 := (hle _).mp (by linarith)
      have hnn : -(s * (p 0 + p 1)) ≤ 2 * q * p 2 := (hle _).mp (by linarith)
      have hnp : s * (-p 0 + p 1) ≤ 2 * q * p 2 := (hle _).mp (by linarith)
      have hpn : -(s * (-p 0 + p 1)) ≤ 2 * q * p 2 := (hle _).mp (by linarith)
      rcases le_or_gt 0 (p 0) with h0p | h0p <;> rcases le_or_gt 0 (p 1) with h1p | h1p
      · rw [abs_of_nonneg h0p, abs_of_nonneg h1p]; exact hpp
      · rw [abs_of_nonneg h0p, abs_of_neg h1p]; linarith
      · rw [abs_of_neg h0p, abs_of_nonneg h1p]; linarith
      · rw [abs_of_neg h0p, abs_of_neg h1p]; linarith
    · intro h
      have h0le : p 0 ≤ |p 0| := le_abs_self _
      have h0ge : -p 0 ≤ |p 0| := neg_le_abs _
      have h1le : p 1 ≤ |p 1| := le_abs_self _
      have h1ge : -p 1 ≤ |p 1| := neg_le_abs _
      have hpp : s * (p 0 + p 1) ≤ 2 * q * p 2 := by
        have := mul_le_mul_of_nonneg_left (add_le_add h0le h1le) (le_of_lt hs0); linarith
      have hnn : -(s * (p 0 + p 1)) ≤ 2 * q * p 2 := by
        have := mul_le_mul_of_nonneg_left (add_le_add h0ge h1ge) (le_of_lt hs0); linarith
      have hnp : s * (-p 0 + p 1) ≤ 2 * q * p 2 := by
        have := mul_le_mul_of_nonneg_left (add_le_add h0ge h1le) (le_of_lt hs0); linarith
      have hpn : -(s * (-p 0 + p 1)) ≤ 2 * q * p 2 := by
        have := mul_le_mul_of_nonneg_left (add_le_add h0le h1ge) (le_of_lt hs0); linarith
      refine ⟨⟨by linarith [(hle _).mpr hpp], by linarith [(hle _).mpr hnn]⟩,
              ⟨by linarith [(hle _).mpr hnp], by linarith [(hle _).mpr hpn]⟩⟩
  constructor
  · rintro ⟨c0, c1, c2, c3⟩
    exact ⟨(h_abs_gen (p 0)).mp c0, (h_abs_gen (p 1)).mp c2, h_sum.mp ⟨c1, c3⟩⟩
  · rintro ⟨a0, a1, as⟩
    obtain ⟨c1, c3⟩ := h_sum.mpr as
    exact ⟨(h_abs_gen (p 0)).mpr a0, c1, (h_abs_gen (p 1)).mpr a1, c3⟩

private lemma vertex_onH2_and_dirichlet {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hs0 : 0 < s) (p : Fin 3 → ℝ) (hv : isBolzaVertex q s p) :
    onH2 p ∧ inDirichlet q s p := by
  obtain ⟨hp2, hxy⟩ := hv
  have hsq : p 0 ^ 2 + p 1 ^ 2 = (1 + q) ^ 2 * s ^ 2 + s ^ 2 := by
    rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have e0 : p 0 ^ 2 = ((1 + q) * s) ^ 2 := by rw [← sq_abs (p 0), h0]
      have e1 : p 1 ^ 2 = s ^ 2 := by rw [← sq_abs (p 1), h1]
      linarith [e0, e1]
    · have e0 : p 0 ^ 2 = s ^ 2 := by rw [← sq_abs (p 0), h0]
      have e1 : p 1 ^ 2 = ((1 + q) * s) ^ 2 := by rw [← sq_abs (p 1), h1]
      linarith [e0, e1]
  constructor
  · constructor
    · unfold minkInner
      rw [hp2]
      linear_combination hsq + ((1 + q) ^ 2 + 1) * hs + (2 * q + 2) * hq
    · linarith
  · rw [inDirichlet_iff hq hq0 hs0 p]
    rw [hp2]
    rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
      refine ⟨?_, ?_, ?_⟩
      · have : s * ((1 + q) * s) = 2 * (3 + 2 * q) := by
          linear_combination (1 + q) * hs + 2 * hq
        linarith
      · have : s * s = 2 + 2 * q := by linear_combination hs
        linarith
      · have : s * ((1 + q) * s + s) = 2 * q * (3 + 2 * q) := by
          linear_combination (2 + q) * hs - 2 * hq
        linarith
    · rw [h0, h1]
      refine ⟨?_, ?_, ?_⟩
      · have : s * s = 2 + 2 * q := by linear_combination hs
        linarith
      · have : s * ((1 + q) * s) = 2 * (3 + 2 * q) := by
          linear_combination (1 + q) * hs + 2 * hq
        linarith
      · have : s * (s + (1 + q) * s) = 2 * q * (3 + 2 * q) := by
          linear_combination (2 + q) * hs - 2 * hq
        linarith

private lemma circumradius_sharp {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hs0 : 0 < s) (p : Fin 3 → ℝ)
    (hH2 : onH2 p) (hDir : inDirichlet q s p) :
    -minkInner p bolzaOrigin ≤ 3 + 2 * q ∧
    (-minkInner p bolzaOrigin = 3 + 2 * q ↔ isBolzaVertex q s p) := by
  rw [minkInner_origin]
  obtain ⟨hmink, ht0⟩ := hH2
  rw [inDirichlet_iff hq hq0 hs0 p] at hDir
  obtain ⟨hu_le, hv_le, huv_le⟩ := hDir
  set t := p 2
  set u := s * |p 0|
  set v := s * |p 1|
  have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hs0) (abs_nonneg _)
  have hv0 : 0 ≤ v := mul_nonneg (le_of_lt hs0) (abs_nonneg _)
  have hq_gt1 : 1 < q := by nlinarith
  have h10q : 0 < 10 * q - 14 := by nlinarith
  have huv_sum : u + v ≤ 2 * q * t := by linarith
  have h_id_poly : ∀ a b : ℝ,
      (16 - 8 * q) * t ^ 2 - (a ^ 2 + b ^ 2) =
        ((2 * q * t - a) ^ 2 - b ^ 2) + 2 * (2 * t - a) * (a - 2 * (q - 1) * t) := by
    intro a b
    linear_combination -4 * t ^ 2 * hq
  have h_small_poly : (16 - 8 * q) * t ^ 2 - 2 * (2 * (q - 1) * t) ^ 2 = (8 * q - 8) * t ^ 2 := by
    linear_combination -8 * t ^ 2 * hq
  have h_quad : u ^ 2 + v ^ 2 ≤ (16 - 8 * q) * t ^ 2 := by
    have h_case : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ a → a ≤ 2 * t → a + b ≤ 2 * q * t →
        a ^ 2 + b ^ 2 ≤ (16 - 8 * q) * t ^ 2 := by
      intro a b ha hb hba ha2 hab
      by_cases hge : 2 * (q - 1) * t ≤ a
      · have h1 : 0 ≤ (2 * q * t - a) ^ 2 - b ^ 2 := by
          have : (2 * q * t - a) ^ 2 - b ^ 2 = (2 * q * t - a - b) * (2 * q * t - a + b) := by ring
          rw [this]
          exact mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ 2 * (2 * t - a) * (a - 2 * (q - 1) * t) :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        linarith [h_id_poly a b]
      · have hlt : a < 2 * (q - 1) * t := not_le.mp hge
        have h1 : a ^ 2 + b ^ 2 ≤ 2 * (2 * (q - 1) * t) ^ 2 := by nlinarith
        have h2 : 0 ≤ (8 * q - 8) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
        linarith [h_small_poly]
    rcases le_total v u with hvu | huv
    · exact h_case u v hu0 hv0 hvu hu_le huv_sum
    · linarith [h_case v u hv0 hu0 huv hv_le (by linarith)]
  have h_uv_sq : u ^ 2 + v ^ 2 = (2 + 2 * q) * (t ^ 2 - 1) := by
    have hxy : p 0 ^ 2 + p 1 ^ 2 = t ^ 2 - 1 := by
      unfold minkInner at hmink; linarith
    have hu2 : u ^ 2 = s ^ 2 * p 0 ^ 2 := by
      simp only [u]; rw [mul_pow, sq_abs]
    have hv2 : v ^ 2 = s ^ 2 * p 1 ^ 2 := by
      simp only [v]; rw [mul_pow, sq_abs]
    linear_combination hu2 + hv2 + (p 0 ^ 2 + p 1 ^ 2) * hs + (2 + 2 * q) * hxy
  have h_t_sq : (10 * q - 14) * t ^ 2 ≤ (10 * q - 14) * (3 + 2 * q) ^ 2 := by
    have h_rhs : (10 * q - 14) * (3 + 2 * q) ^ 2 = 2 + 2 * q := by
      linear_combination (40 * q + 64) * hq
    linarith [h_quad, h_uv_sq, h_rhs]
  have ht_le : t ≤ 3 + 2 * q := by nlinarith
  constructor
  · exact ht_le
  · constructor
    · intro ht_eq
      have h_quad_eq : u ^ 2 + v ^ 2 = (16 - 8 * q) * t ^ 2 := by
        rw [h_uv_sq, ht_eq]
        linear_combination (40 * q + 64) * hq
      have h_eq_case : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ a → a ≤ 2 * t → a + b ≤ 2 * q * t →
          a ^ 2 + b ^ 2 = (16 - 8 * q) * t ^ 2 → a = 2 * t ∧ b = 2 * (q - 1) * t := by
        intro a b ha hb hba ha2 hab heq
        by_cases hge : 2 * (q - 1) * t ≤ a
        · have hfac1 : (2 * q * t - a) ^ 2 - b ^ 2 = (2 * q * t - a - b) * (2 * q * t - a + b) := by ring
          have h1 : 0 ≤ (2 * q * t - a) ^ 2 - b ^ 2 := by
            rw [hfac1]; exact mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ 2 * (2 * t - a) * (a - 2 * (q - 1) * t) :=
            mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
          have h1z : (2 * q * t - a) ^ 2 - b ^ 2 = 0 := by linarith [h_id_poly a b]
          have h2z : 2 * (2 * t - a) * (a - 2 * (q - 1) * t) = 0 := by linarith [h_id_poly a b]
          have hsum_pos : 0 < 2 * q * t - a + b := by
            have : 0 < (2 * q - 2) * t := mul_pos (by linarith) ht0
            linarith
          have hb_eq : b = 2 * q * t - a := by
            rw [hfac1] at h1z
            have hzero : 2 * q * t - a - b = 0 := (mul_eq_zero.mp h1z).resolve_right (ne_of_gt hsum_pos)
            linarith
          have ha_gt : 2 * (q - 1) * t < a := by
            have hq2 : q < 2 := by nlinarith
            have : 0 < (2 - q) * t := mul_pos (by linarith) ht0
            linarith
          have ha_eq : a = 2 * t := by
            have hne : a - 2 * (q - 1) * t ≠ 0 := ne_of_gt (sub_pos.mpr ha_gt)
            have hzero : 2 * (2 * t - a) = 0 := (mul_eq_zero.mp h2z).resolve_right hne
            linarith
          exact ⟨ha_eq, by linarith⟩
        · have hlt : a < 2 * (q - 1) * t := not_le.mp hge
          have ha_sq : a ^ 2 < (2 * (q - 1) * t) ^ 2 := by
            have : (2 * (q - 1) * t - a) * (2 * (q - 1) * t + a) > 0 :=
              mul_pos (by linarith) (by linarith)
            linarith
          have hb_sq : b ^ 2 ≤ a ^ 2 := by
            have : (a - b) * (a + b) ≥ 0 := mul_nonneg (by linarith) (by linarith)
            linarith
          have h2 : 0 < (8 * q - 8) * t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos ht0)
          linarith [h_small_poly]
      have hs_eq1 : 2 * (3 + 2 * q) = s * ((1 + q) * s) := by
        linear_combination -(1 + q) * hs - 2 * hq
      have hs_eq2 : 2 * (q - 1) * (3 + 2 * q) = s * s := by
        linear_combination -hs + 4 * hq
      refine ⟨ht_eq, ?_⟩
      rcases le_total v u with hvu | huv
      · obtain ⟨hu_eq, hv_eq⟩ := h_eq_case u v hu0 hv0 hvu hu_le huv_sum h_quad_eq
        left
        rw [ht_eq] at hu_eq hv_eq
        constructor
        · exact mul_left_cancel₀ (ne_of_gt hs0) (hu_eq.trans hs_eq1)
        · exact mul_left_cancel₀ (ne_of_gt hs0) (hv_eq.trans hs_eq2)
      · obtain ⟨hv_eq, hu_eq⟩ :=
          h_eq_case v u hv0 hu0 huv hv_le (by linarith) (by linarith)
        right
        rw [ht_eq] at hu_eq hv_eq
        constructor
        · exact mul_left_cancel₀ (ne_of_gt hs0) (hu_eq.trans hs_eq2)
        · exact mul_left_cancel₀ (ne_of_gt hs0) (hv_eq.trans hs_eq1)
    · intro hv
      exact hv.1

end BolzaSurfaceProof

theorem OMA.solution : type_of% @OMA.S_mo_138244.main := by
  intro q s hq hq0 hs hs0
  open OMA.S_mo_138244 BolzaSurfaceProof in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    refine ⟨?_, ?_, ?_⟩
    · exact fun k u v => minkInner_bolzaGen hq hs k u v
    · exact fun k => bolzaGen_inverses hq hs k
    · exact surface_relation hq hs
  · -- Part 2
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun p hv => vertex_onH2_and_dirichlet hq hq0 hs hs0 p hv
    · refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
      · simp [bolzaV0, abs_of_pos (mul_pos (by linarith : 0 < 1 + q) hs0)]
      · simp [bolzaV0, abs_of_pos hs0]
    · have h0 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 0 = -((1 + q) * s) := by
        simp only [bolzaGenInv, mat3Vec, bolzaTInv, bolzaV0]
        ring
      have h1 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 1 = s := by
        simp [bolzaGenInv, mat3Vec, bolzaTInv, bolzaV0]
      have h2 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 2 = 3 + 2 * q := by
        simp only [bolzaGenInv, mat3Vec, bolzaTInv, bolzaV0]
        linear_combination -2 * (1 + q) ^ 2 * hs - (4 * q + 4) * hq
      refine ⟨h2, Or.inl ⟨?_, ?_⟩⟩
      · rw [h0, abs_neg, abs_of_pos (mul_pos (by linarith : 0 < 1 + q) hs0)]
      · rw [h1, abs_of_pos hs0]
    · have hq3 : q ^ 3 = 2 * q := by linear_combination q * hq
      have hq4 : q ^ 4 = 4 := by linear_combination (q ^ 2 + 2) * hq
      have h0 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 0 = -s := by
        simp only [bolzaGenInv, mat3Vec, mat3Mul, rot45, rot45Inv, bolzaTInv, bolzaV0]
        ring_nf; simp only [hq, hq3, hq4]; ring
      have h1 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 1 = -((1 + q) * s) := by
        simp only [bolzaGenInv, mat3Vec, mat3Mul, rot45, rot45Inv, bolzaTInv, bolzaV0]
        ring_nf; simp only [hq, hq3, hq4]; ring
      have h2 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 2 = 3 + 2 * q := by
        simp only [bolzaGenInv, mat3Vec, mat3Mul, rot45, rot45Inv, bolzaTInv, bolzaV0]
        ring_nf; simp only [hs, hq, hq3]; ring_nf; simp only [hq]; ring
      refine ⟨h2, Or.inr ⟨?_, ?_⟩⟩
      · rw [h0, abs_neg, abs_of_pos hs0]
      · rw [h1, abs_neg, abs_of_pos (mul_pos (by linarith : 0 < 1 + q) hs0)]
  · -- Part 3
    exact fun p hH2 hDir => circumradius_sharp hq hq0 hs hs0 p hH2 hDir
  · -- Part 4
    have hM0_H2 : onH2 (bolzaM0 q s) := by
      refine ⟨?_, by simp [bolzaM0]; linarith⟩
      simp only [minkInner, bolzaM0]
      linear_combination hs - hq
    have hM0_Dir : inDirichlet q s (bolzaM0 q s) := by
      rw [inDirichlet_iff hq hq0 hs0]
      simp only [bolzaM0, abs_of_pos hs0, abs_zero, mul_zero, add_zero]
      refine ⟨?_, by linarith, ?_⟩
      · have : s * s = 2 + 2 * q := by linear_combination hs
        linarith
      · have : s * s = 2 + 2 * q := by linear_combination hs
        have hq_gt1 : 1 < q := by nlinarith
        nlinarith
    have hM2_H2 : onH2 (bolzaM2 q s) := by
      refine ⟨?_, by simp [bolzaM2]; linarith⟩
      simp only [minkInner, bolzaM2]
      linear_combination hs - hq
    have hM2_Dir : inDirichlet q s (bolzaM2 q s) := by
      rw [inDirichlet_iff hq hq0 hs0]
      simp only [bolzaM2, abs_of_pos hs0, abs_zero, mul_zero, zero_add]
      refine ⟨by linarith, ?_, ?_⟩
      · have : s * s = 2 + 2 * q := by linear_combination hs
        linarith
      · have : s * s = 2 + 2 * q := by linear_combination hs
        have hq_gt1 : 1 < q := by nlinarith
        nlinarith
    refine ⟨hM0_H2, hM0_Dir, hM2_H2, hM2_Dir, ?_, ?_, ?_, ?_⟩
    · simp [minkInner, bolzaM0, bolzaOrigin]
    · simp [minkInner, bolzaM2, bolzaOrigin]
    · simp only [minkInner, bolzaM0, bolzaM2]
      linear_combination hq
    · simp only [minkInner, bolzaM0, bolzaM2, bolzaOrigin, bolzaV0]
      linear_combination hq
