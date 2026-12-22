import Std
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace OEISA230563GapOne

def offsetB (d e : Int) : Int := d+e+1
def offsetC (d e : Int) : Int := d+e+d*e-1
def offsetF (d e : Int) : Int := d+e+d*e

def T (d e : Int) : Int :=
  15*(d*e)^2+15*(d*e)*(d+e)-7*(d*e)-14*(d+e)

def G (t d e : Int) : Int :=
  t^7+(t+6*offsetB d e)^7+(t+6*offsetC d e)^7-
    (t+6*d)^7-(t+6*e)^7-(t+6*offsetF d e)^7

def beta (k : Nat) (d e : Int) : Int :=
  d^k+e^k+(offsetF d e)^k-(offsetB d e)^k-(offsetC d e)^k

private theorem beta3 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < beta 3 (x+1) (y+2) := by
  have E : beta 3 (x+1) (y+2) = (6 : Int) + ((((((((0 + (18 * y^1)) + (6 * y^2)) + (36 * x^1)) + (39 * x^1 * y^1)) + (9 * x^1 * y^2)) + (18 * x^2)) + (15 * x^2 * y^1)) + (3 * x^2 * y^2)) := by
    simp only [beta, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (18 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (6 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (36 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (39 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (9 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (18 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (15 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy)))

private theorem beta4 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < beta 4 (x+1) (y+2) := by
  have E : beta 4 (x+1) (y+2) = (130 : Int) + (((((((((((((((0 + (264 * y^1)) + (144 * y^2)) + (24 * y^3)) + (480 * x^1)) + (700 * x^1 * y^1)) + (312 * x^1 * y^2)) + (44 * x^1 * y^3)) + (396 * x^2)) + (492 * x^2 * y^1)) + (192 * x^2 * y^2)) + (24 * x^2 * y^3)) + (96 * x^3)) + (104 * x^3 * y^1)) + (36 * x^3 * y^2)) + (4 * x^3 * y^3)) := by
    simp only [beta, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (264 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (144 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (24 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (480 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (700 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (312 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (44 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (396 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (492 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (192 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (24 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (96 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (104 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (36 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy)))

private theorem beta5 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < beta 5 (x+1) (y+2) := by
  have E : beta 5 (x+1) (y+2) = (1110 : Int) + ((((((((((((((((((((((((0 + (2490 * y^1)) + (1880 * y^2)) + (600 * y^3)) + (70 * y^4)) + (4260 * x^1)) + (7885 * x^1 * y^1)) + (5200 * x^1 * y^2)) + (1480 * x^1 * y^3)) + (155 * x^1 * y^4)) + (4860 * x^2)) + (8040 * x^2 * y^1)) + (4810 * x^2 * y^2)) + (1250 * x^2 * y^3)) + (120 * x^2 * y^4)) + (2280 * x^3)) + (3430 * x^3 * y^1)) + (1880 * x^3 * y^2)) + (450 * x^3 * y^3)) + (40 * x^3 * y^4)) + (390 * x^4)) + (535 * x^4 * y^1)) + (270 * x^4 * y^2)) + (60 * x^4 * y^3)) + (5 * x^4 * y^4)) := by
    simp only [beta, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (2490 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (1880 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (600 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (70 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (4260 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (7885 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5200 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1480 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (155 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (4860 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (8040 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4810 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1250 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (120 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (2280 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3430 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1880 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (450 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (40 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (390 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (535 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (270 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (60 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy)))

private theorem beta6 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < beta 6 (x+1) (y+2) := by
  have E : beta 6 (x+1) (y+2) = (7498 : Int) + (((((((((((((((((((((((((((((((((((0 + (19260 * y^1)) + (18540 * y^2)) + (8640 * y^3)) + (1980 * y^4)) + (180 * y^5)) + (31680 * x^1)) + (71346 * x^1 * y^1)) + (62220 * x^1 * y^2)) + (26640 * x^1 * y^3)) + (5640 * x^1 * y^4)) + (474 * x^1 * y^5)) + (45990 * x^2)) + (95250 * x^2 * y^1)) + (77175 * x^2 * y^2)) + (30840 * x^2 * y^3)) + (6105 * x^2 * y^4)) + (480 * x^2 * y^5)) + (31680 * x^3)) + (61140 * x^3 * y^1)) + (46380 * x^3 * y^2)) + (17400 * x^3 * y^3)) + (3240 * x^3 * y^4)) + (240 * x^3 * y^5)) + (10710 * x^4)) + (19320 * x^4 * y^1)) + (13755 * x^4 * y^2)) + (4860 * x^4 * y^3)) + (855 * x^4 * y^4)) + (60 * x^4 * y^5)) + (1440 * x^5)) + (2424 * x^5 * y^1)) + (1620 * x^5 * y^2)) + (540 * x^5 * y^3)) + (90 * x^5 * y^4)) + (6 * x^5 * y^5)) := by
    simp only [beta, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (19260 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (18540 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (8640 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (1980 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (180 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (31680 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (71346 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (62220 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (26640 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5640 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (474 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (45990 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (95250 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (77175 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (30840 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (6105 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (480 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (31680 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (61140 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (46380 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (17400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3240 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (240 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (10710 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (19320 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (13755 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4860 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (855 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (60 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (1440 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2424 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1620 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (540 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (90 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (6 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy)))

private theorem beta7 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < beta 7 (x+1) (y+2) := by
  have E : beta 7 (x+1) (y+2) = (45486 : Int) + ((((((((((((((((((((((((((((((((((((((((((((((((0 + (133182 * y^1)) + (155652 * y^2)) + (94920 * y^3)) + (32200 * y^4)) + (5796 * y^5)) + (434 * y^6)) + (213444 * x^1)) + (567147 * x^1 * y^1)) + (614544 * x^1 * y^2)) + (350980 * x^1 * y^3)) + (112000 * x^1 * y^4)) + (18984 * x^1 * y^5)) + (1337 * x^1 * y^6)) + (375606 * x^2)) + (935256 * x^2 * y^1)) + (956781 * x^2 * y^2)) + (517650 * x^2 * y^3)) + (156660 * x^2 * y^4)) + (25179 * x^2 * y^5)) + (1680 * x^2 * y^6)) + (339780 * x^3)) + (800905 * x^3 * y^1)) + (778155 * x^3 * y^2)) + (400435 * x^3 * y^3)) + (115325 * x^3 * y^4)) + (17640 * x^3 * y^5)) + (1120 * x^3 * y^6)) + (170730 * x^4)) + (381990 * x^4 * y^1)) + (353010 * x^4 * y^2)) + (173005 * x^4 * y^3)) + (47495 * x^4 * y^4)) + (6930 * x^4 * y^5)) + (420 * x^4 * y^6)) + (45612 * x^5)) + (96789 * x^5 * y^1)) + (85029 * x^5 * y^2)) + (39690 * x^5 * y^3)) + (10395 * x^5 * y^4)) + (1449 * x^5 * y^5)) + (84 * x^5 * y^6)) + (5082 * x^6)) + (10199 * x^6 * y^1)) + (8505 * x^6 * y^2)) + (3780 * x^6 * y^3)) + (945 * x^6 * y^4)) + (126 * x^6 * y^5)) + (7 * x^6 * y^6)) := by
    simp only [beta, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (133182 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (155652 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (94920 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (32200 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (5796 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (434 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (213444 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (567147 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (614544 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (350980 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (112000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (18984 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1337 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (375606 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (935256 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (956781 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (517650 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (156660 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (25179 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1680 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (339780 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (800905 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (778155 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (400435 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (115325 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (17640 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1120 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (170730 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (381990 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (353010 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (173005 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (47495 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (6930 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (420 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (45612 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (96789 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (85029 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (39690 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (10395 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1449 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (84 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (5082 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (10199 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (8505 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3780 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (945 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (126 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (7 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy)))

private theorem bulk_lo (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < (-G (T (x+5) (y+5) - 2) (x+5) (y+5)) := by
  have E : (-G (T (x+5) (y+5) - 2) (x+5) (y+5)) = (1621518671533324032 : Int) + ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0 + (3213029104316140032 * y^1)) + (2521118463462224640 * y^2)) + (1061803286656358400 * y^3)) + (267036011939128320 * y^4)) + (41413212288999936 * y^5)) + (3882520150467840 * y^6)) + (201302817408000 * y^7)) + (4408992000000 * y^8)) + (3213029104316140032 * x^1)) + (5999907978793919232 * x^1 * y^1)) + (4559689873048552704 * x^1 * y^2)) + (1885248307269573120 * x^1 * y^3)) + (469309130102292480 * x^1 * y^4)) + (72479792853103104 * x^1 * y^5)) + (6802660160892288 * x^1 * y^6)) + (355054852051200 * x^1 * y^7)) + (7881073200000 * x^1 * y^8)) + (2521118463462224640 * x^2)) + (4559689873048552704 * x^2 * y^1)) + (3401156483408682432 * x^2 * y^2)) + (1390395703495962240 * x^2 * y^3)) + (343865895185312640 * x^2 * y^4)) + (52954959664962432 * x^2 * y^5)) + (4972356286700544 * x^2 * y^6)) + (260532419051520 * x^2 * y^7)) + (5829054840000 * x^2 * y^8)) + (1061803286656358400 * x^3)) + (1885248307269573120 * x^3 * y^1)) + (1390395703495962240 * x^3 * y^2)) + (564348459199190400 * x^3 * y^3)) + (138979575484817760 * x^3 * y^4)) + (21361273317518400 * x^3 * y^5)) + (2006171194325760 * x^3 * y^6)) + (105371621651520 * x^3 * y^7)) + (2369486196000 * x^3 * y^8)) + (267036011939128320 * x^4)) + (469309130102292480 * x^4 * y^1)) + (343865895185312640 * x^4 * y^2)) + (138979575484817760 * x^4 * y^3)) + (34137601974085680 * x^4 * y^4)) + (5240836670176800 * x^4 * y^5)) + (492292689819840 * x^4 * y^6)) + (25899856012800 * x^4 * y^7)) + (584385354000 * x^4 * y^8)) + (41413212288999936 * x^5)) + (72479792853103104 * x^5 * y^1)) + (52954959664962432 * x^5 * y^2)) + (21361273317518400 * x^5 * y^3)) + (5240836670176800 * x^5 * y^4)) + (804228457221504 * x^5 * y^5)) + (75571065751104 * x^5 * y^6)) + (3980887041600 * x^5 * y^7)) + (90037332000 * x^5 * y^8)) + (3882520150467840 * x^6)) + (6802660160892288 * x^6 * y^1)) + (4972356286700544 * x^6 * y^2)) + (2006171194325760 * x^6 * y^3)) + (492292689819840 * x^6 * y^4)) + (75571065751104 * x^6 * y^5)) + (7105954661568 * x^6 * y^6)) + (374752889280 * x^6 * y^7)) + (8491392000 * x^6 * y^8)) + (201302817408000 * x^7)) + (355054852051200 * x^7 * y^1)) + (260532419051520 * x^7 * y^2)) + (105371621651520 * x^7 * y^3)) + (25899856012800 * x^7 * y^4)) + (3980887041600 * x^7 * y^5)) + (374752889280 * x^7 * y^6)) + (19788209280 * x^7 * y^7)) + (449064000 * x^7 * y^8)) + (4408992000000 * x^8)) + (7881073200000 * x^8 * y^1)) + (5829054840000 * x^8 * y^2)) + (2369486196000 * x^8 * y^3)) + (584385354000 * x^8 * y^4)) + (90037332000 * x^8 * y^5)) + (8491392000 * x^8 * y^6)) + (449064000 * x^8 * y^7)) + (10206000 * x^8 * y^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (3213029104316140032 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (2521118463462224640 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (1061803286656358400 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (267036011939128320 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (41413212288999936 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (3882520150467840 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (201302817408000 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (4408992000000 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (3213029104316140032 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5999907978793919232 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4559689873048552704 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1885248307269573120 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (469309130102292480 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (72479792853103104 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (6802660160892288 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (355054852051200 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (7881073200000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (2521118463462224640 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4559689873048552704 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3401156483408682432 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1390395703495962240 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (343865895185312640 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (52954959664962432 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4972356286700544 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (260532419051520 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5829054840000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (1061803286656358400 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1885248307269573120 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1390395703495962240 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (564348459199190400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (138979575484817760 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (21361273317518400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2006171194325760 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (105371621651520 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2369486196000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (267036011939128320 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (469309130102292480 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (343865895185312640 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (138979575484817760 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (34137601974085680 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5240836670176800 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (492292689819840 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (25899856012800 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (584385354000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (41413212288999936 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (72479792853103104 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (52954959664962432 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (21361273317518400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5240836670176800 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (804228457221504 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (75571065751104 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3980887041600 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (90037332000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (3882520150467840 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (6802660160892288 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4972356286700544 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2006171194325760 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (492292689819840 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (75571065751104 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (7105954661568 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (374752889280 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (8491392000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (201302817408000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (355054852051200 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (260532419051520 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (105371621651520 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (25899856012800 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3980887041600 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (374752889280 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (19788209280 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (449064000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (4408992000000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (7881073200000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5829054840000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2369486196000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (584385354000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (90037332000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (8491392000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (449064000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (10206000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy)))

private theorem bulk_hi (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < G (T (x+5) (y+5) - 1) (x+5) (y+5) := by
  have E : G (T (x+5) (y+5) - 1) (x+5) (y+5) = (40232082381942548664 : Int) + ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0 + (59606041956510728448 * y^1)) + (38677073788934602560 * y^2)) + (14357831843530264320 * y^3)) + (3335395577513005440 * y^4)) + (496537347633997824 * y^5)) + (46260938517212160 * y^6)) + (2466137342592000 * y^7)) + (57592458000000 * y^8)) + (59606041956510728448 * x^1)) + (88012716190870244256 * x^1 * y^1)) + (56917152129070670976 * x^1 * y^2)) + (21057696315753894720 * x^1 * y^3)) + (4875295396640850720 * x^1 * y^4)) + (723331659790510848 * x^1 * y^5)) + (67163550546419712 * x^1 * y^6)) + (3568396903948800 * x^1 * y^7)) + (83054386800000 * x^1 * y^8)) + (38677073788934602560 * x^2)) + (56917152129070670976 * x^2 * y^1)) + (36683574633183019248 * x^2 * y^2)) + (13525939380633372000 * x^2 * y^3)) + (3120930614080727280 * x^2 * y^4)) + (461473815932192448 * x^2 * y^5)) + (42704227136422656 * x^2 * y^6)) + (2261208926148480 * x^2 * y^7)) + (52452308160000 * x^2 * y^8)) + (14357831843530264320 * x^3)) + (21057696315753894720 * x^3 * y^1)) + (13525939380633372000 * x^3 * y^2)) + (4970361420917978400 * x^3 * y^3)) + (1142950010422983840 * x^3 * y^4)) + (168427101130394400 * x^3 * y^5)) + (15533103728751840 * x^3 * y^6)) + (819695931828480 * x^3 * y^7)) + (18949827204000 * x^3 * y^8)) + (3335395577513005440 * x^4)) + (4875295396640850720 * x^4 * y^1)) + (3120930614080727280 * x^4 * y^2)) + (1142950010422983840 * x^4 * y^3)) + (261930620168962920 * x^4 * y^4)) + (38467090066093920 * x^4 * y^5)) + (3535525824258960 * x^4 * y^6)) + (185938227367200 * x^4 * y^7)) + (4283953191000 * x^4 * y^8)) + (496537347633997824 * x^5)) + (723331659790510848 * x^5 * y^1)) + (461473815932192448 * x^5 * y^2)) + (168427101130394400 * x^5 * y^3)) + (38467090066093920 * x^5 * y^4)) + (5630003082766944 * x^5 * y^5)) + (515690352134496 * x^5 * y^6)) + (27028410998400 * x^5 * y^7)) + (620606448000 * x^5 * y^8)) + (46260938517212160 * x^6)) + (67163550546419712 * x^6 * y^1)) + (42704227136422656 * x^6 * y^2)) + (15533103728751840 * x^6 * y^3)) + (3535525824258960 * x^6 * y^4)) + (515690352134496 * x^6 * y^5)) + (47074302781632 * x^6 * y^6)) + (2458840950720 * x^6 * y^7)) + (56265678000 * x^6 * y^8)) + (2466137342592000 * x^7)) + (3568396903948800 * x^7 * y^1)) + (2261208926148480 * x^7 * y^2)) + (819695931828480 * x^7 * y^3)) + (185938227367200 * x^7 * y^4)) + (27028410998400 * x^7 * y^5)) + (2458840950720 * x^7 * y^6)) + (127994670720 * x^7 * y^7)) + (2918916000 * x^7 * y^8)) + (57592458000000 * x^8)) + (83054386800000 * x^8 * y^1)) + (52452308160000 * x^8 * y^2)) + (18949827204000 * x^8 * y^3)) + (4283953191000 * x^8 * y^4)) + (620606448000 * x^8 * y^5)) + (56265678000 * x^8 * y^6)) + (2918916000 * x^8 * y^7)) + (66339000 * x^8 * y^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (59606041956510728448 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (38677073788934602560 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (14357831843530264320 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (3335395577513005440 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (496537347633997824 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (46260938517212160 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (2466137342592000 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (57592458000000 : Int)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (59606041956510728448 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (88012716190870244256 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (56917152129070670976 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (21057696315753894720 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4875295396640850720 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (723331659790510848 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (67163550546419712 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3568396903948800 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (83054386800000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (38677073788934602560 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (56917152129070670976 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (36683574633183019248 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (13525939380633372000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3120930614080727280 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (461473815932192448 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (42704227136422656 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2261208926148480 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (52452308160000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (14357831843530264320 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (21057696315753894720 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (13525939380633372000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4970361420917978400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1142950010422983840 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (168427101130394400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (15533103728751840 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (819695931828480 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (18949827204000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (3335395577513005440 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4875295396640850720 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3120930614080727280 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (1142950010422983840 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (261930620168962920 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (38467090066093920 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3535525824258960 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (185938227367200 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4283953191000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (496537347633997824 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (723331659790510848 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (461473815932192448 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (168427101130394400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (38467090066093920 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (5630003082766944 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (515690352134496 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (27028410998400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (620606448000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (46260938517212160 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (67163550546419712 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (42704227136422656 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (15533103728751840 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3535525824258960 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (515690352134496 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (47074302781632 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2458840950720 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (56265678000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (2466137342592000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (3568396903948800 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2261208926148480 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (819695931828480 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (185938227367200 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (27028410998400 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2458840950720 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (127994670720 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2918916000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (by decide : 0 ≤ (57592458000000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (83054386800000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (52452308160000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (18949827204000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (4283953191000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (620606448000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (56265678000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (2918916000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy))) (Int.mul_nonneg (Int.mul_nonneg (by decide : 0 ≤ (66339000 : Int)) (Int.pow_nonneg hx)) (Int.pow_nonneg hy)))

private theorem row1_lo (x : Int) (hx : 0 ≤ x) :
    0 < (-G (T (1) (x+5) - 3) (1) (x+5)) := by
  have E : (-G (T (1) (x+5) - 3) (1) (x+5)) = (29214641831256 : Int) + ((((((((0 + (72000718715520 * x^1)) + (66077097855552 * x^2)) + (31799413900800 * x^3)) + (9045412871040 * x^4)) + (1580496261120 * x^5)) + (166990408704 * x^6)) + (9797760000 * x^7)) + (244944000 * x^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (72000718715520 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (66077097855552 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (31799413900800 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (9045412871040 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (1580496261120 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (166990408704 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (9797760000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (244944000 : Int)) (Int.pow_nonneg hx)))

private theorem row1_hi (x : Int) (hx : 0 ≤ x) :
    0 < G (T (1) (x+5) - 2) (1) (x+5) := by
  have E : G (T (1) (x+5) - 2) (1) (x+5) = (418128246063360 : Int) + ((((((((0 + (655746482926080 * x^1)) + (450712836580608 * x^2)) + (177418099353600 * x^3)) + (43766280391680 * x^4)) + (6930817850880 * x^5)) + (688256061696 * x^6)) + (39191040000 * x^7)) + (979776000 * x^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (655746482926080 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (450712836580608 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (177418099353600 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (43766280391680 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (6930817850880 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (688256061696 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (39191040000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (979776000 : Int)) (Int.pow_nonneg hx)))

private theorem row2_lo (x : Int) (hx : 0 ≤ x) :
    0 < (-G (T (2) (x+2) - 3) (2) (x+2)) := by
  have E : (-G (T (2) (x+2) - 3) (2) (x+2)) = (22034671249752 : Int) + ((((((((0 + (102294225250560 * x^1)) + (195192700105536 * x^2)) + (202891386297600 * x^3)) + (126672815727360 * x^4)) + (48881684597760 * x^5)) + (11421214866432 * x^6)) + (1480245580800 * x^7)) + (81566352000 * x^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (102294225250560 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (195192700105536 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (202891386297600 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (126672815727360 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (48881684597760 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (11421214866432 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (1480245580800 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (81566352000 : Int)) (Int.pow_nonneg hx)))

private theorem row2_hi (x : Int) (hx : 0 ≤ x) :
    0 < G (T (2) (x+2) - 2) (2) (x+2) := by
  have E : G (T (2) (x+2) - 2) (2) (x+2) = (23752916216064 : Int) + ((((((((0 + (73176449794560 * x^1)) + (96604069250304 * x^2)) + (71993001830400 * x^3)) + (33715661736960 * x^4)) + (10459746501120 * x^5)) + (2174058931968 * x^6)) + (283351219200 * x^7)) + (17635968000 * x^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (73176449794560 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (96604069250304 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (71993001830400 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (33715661736960 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (10459746501120 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (2174058931968 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (283351219200 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (17635968000 : Int)) (Int.pow_nonneg hx)))

private theorem row3_lo (x : Int) (hx : 0 ≤ x) :
    0 < (-G (T (3) (x+3) - 3) (3) (x+3)) := by
  have E : (-G (T (3) (x+3) - 3) (3) (x+3)) = (17722456814106072 : Int) + ((((((((0 + (45895280937855552 * x^1)) + (51365717756462592 * x^2)) + (32468804615842560 * x^3)) + (12683698156886400 * x^4)) + (3136515504385536 * x^5)) + (479590211971584 * x^6)) + (41463336499200 * x^7)) + (1551965184000 * x^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (45895280937855552 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (51365717756462592 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (32468804615842560 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (12683698156886400 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (3136515504385536 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (479590211971584 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (41463336499200 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (1551965184000 : Int)) (Int.pow_nonneg hx)))

private theorem row3_hi (x : Int) (hx : 0 ≤ x) :
    0 < G (T (3) (x+3) - 2) (3) (x+3) := by
  have E : G (T (3) (x+3) - 2) (3) (x+3) = (2689350876705024 : Int) + ((((((((0 + (4789454331045888 * x^1)) + (3498996272421888 * x^2)) + (1344427136962560 * x^3)) + (292808923384320 * x^4)) + (38877639220224 * x^5)) + (4254921570816 * x^6)) + (510267340800 * x^7)) + (35271936000 * x^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (4789454331045888 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (3498996272421888 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (1344427136962560 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (292808923384320 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (38877639220224 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (4254921570816 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (510267340800 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (35271936000 : Int)) (Int.pow_nonneg hx)))

private theorem row4_lo (x : Int) (hx : 0 ≤ x) :
    0 < (-G (T (4) (x+5) - 2) (4) (x+5)) := by
  have E : (-G (T (4) (x+5) - 2) (4) (x+5)) = (97113169998238464 : Int) + ((((((((0 + (290847514932430848 * x^1)) + (267817958769231360 * x^2)) + (122123694909726720 * x^3)) + (31976944060400640 * x^4)) + (5035394212337664 * x^5)) + (469506399183360 * x^6)) + (23683145472000 * x^7)) + (489888000000 * x^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (290847514932430848 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (267817958769231360 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (122123694909726720 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (31976944060400640 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (5035394212337664 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (469506399183360 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (23683145472000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (489888000000 : Int)) (Int.pow_nonneg hx)))

private theorem row4_hi (x : Int) (hx : 0 ≤ x) :
    0 < G (T (4) (x+5) - 1) (4) (x+5) := by
  have E : G (T (4) (x+5) - 1) (4) (x+5) = (7827992994347786232 : Int) + ((((((((0 + (11668423523836871232 * x^1)) + (7617509181080547840 * x^2)) + (2844968754408480000 * x^3)) + (664898186182849920 * x^4)) + (99578772176196096 * x^5)) + (9333018578096640 * x^6)) + (500497014528000 * x^7)) + (11757312000000 * x^8)) := by
    simp only [G, T, offsetB, offsetC, offsetF]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.le_refl 0) (Int.mul_nonneg (by decide : 0 ≤ (11668423523836871232 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (7617509181080547840 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (2844968754408480000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (664898186182849920 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (99578772176196096 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (9333018578096640 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (500497014528000 : Int)) (Int.pow_nonneg hx))) (Int.mul_nonneg (by decide : 0 ≤ (11757312000000 : Int)) (Int.pow_nonneg hx)))

private def P (a b c d e t : Int) : Int :=
  1512*t^5-(a*t^4+b*t^3+c*t^2+d*t+e)

theorem expanded (t d e : Int) :
    G t d e = P (7560*beta 3 d e) (45360*beta 4 d e) (163296*beta 5 d e)
      (326592*beta 6 d e) (279936*beta 7 d e) t := by
  simp only [G, P, beta, offsetB, offsetC, offsetF]
  grind only

private theorem pow_weak {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := Int.pow_nonneg (m:=n) hx
    have hy : 0 ≤ y := by omega
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hxy hp)
      (Int.mul_le_mul_of_nonneg_right ih hy)

private theorem pow_strict {x y : Int} (hx : 0 < x) (hxy : x < y) (n : Nat) :
    x^(n+1) < y^(n+1) := by
  have hp := Int.pow_pos (m:=n) hx
  have hy : 0 ≤ y := by omega
  rw [Int.pow_succ, Int.pow_succ]
  exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_left hxy hp)
    (Int.mul_le_mul_of_nonneg_right (pow_weak (by omega) (by omega) n) hy)

private theorem rise_poly (a b c d e x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e) (hx : 0 < x) (hxy : x < y) :
    0 < x^5 * P a b c d e y - y^5 * P a b c d e x := by
  have hxn : 0 ≤ x := by omega
  have hyn : 0 ≤ y := by omega
  have nn (k : Nat) (z r : Int) (hz : 0 ≤ z) (hr : 0 ≤ r) :
      0 ≤ z*x^k*y^k*r :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hz (Int.pow_nonneg hxn)) (Int.pow_nonneg hyn)) hr
  have q1 := nn 4 a (y-x) ha (by omega)
  have q2 := nn 3 b (y^2-x^2) hb (by have := pow_weak hxn (show x ≤ y by omega) 2; omega)
  have q3 := nn 2 c (y^3-x^3) hc (by have := pow_weak hxn (show x ≤ y by omega) 3; omega)
  have q4 := nn 1 d (y^4-x^4) hd (by have := pow_weak hxn (show x ≤ y by omega) 4; omega)
  have q4' : 0 ≤ d*x*y*(y^4-x^4) := by simpa only [Int.pow_one] using q4
  have q5 : 0 < e*(y^5-x^5) :=
    Int.mul_pos he (by have hp : x^5 < y^5 := pow_strict hx hxy 4; omega)
  have h : x^5 * P a b c d e y - y^5 * P a b c d e x =
    a*x^4*y^4*(y-x) + b*x^3*y^3*(y^2-x^2) + c*x^2*y^2*(y^3-x^3) +
      d*x*y*(y^4-x^4) + e*(y^5-x^5) := by
    simp only [P]
    grind only
  rw [h]
  omega

private theorem rise (d e x y : Int) (hd : 1 ≤ d) (he : 2 ≤ e) (hx : 0 < x) (hxy : x < y) :
    0 < x^5*G y d e - y^5*G x d e := by
  rw [expanded y, expanded x]
  have hd' : 0 ≤ d-1 := by omega
  have he' : 0 ≤ e-2 := by omega
  have hd0 : d-1+1=d := by omega
  have he0 : e-2+2=e := by omega
  have h3 := beta3 (d-1) (e-2) hd' he'
  have h4 := beta4 (d-1) (e-2) hd' he'
  have h5 := beta5 (d-1) (e-2) hd' he'
  have h6 := beta6 (d-1) (e-2) hd' he'
  have h7 := beta7 (d-1) (e-2) hd' he'
  simp only [hd0,he0] at h3 h4 h5 h6 h7
  exact rise_poly _ _ _ _ _ x y
    (Int.mul_nonneg (by decide) (by omega)) (Int.mul_nonneg (by decide) (by omega))
    (Int.mul_nonneg (by decide) (by omega)) (Int.mul_nonneg (by decide) (by omega))
    (Int.mul_pos (by decide) h7) hx hxy

private theorem no_zero_outside (d e x lo hi : Int)
    (hd : 1 ≤ d) (he : 2 ≤ e) (hx : 0 < x) (hhi : 0 < hi)
    (hl : G lo d e < 0) (hh : 0 < G hi d e) (h : x ≤ lo ∨ hi ≤ x) :
    G x d e ≠ 0 := by
  intro hz
  rcases h with h|h
  · by_cases e0 : x = lo
    · rw [e0] at hz
      omega
    · have hr := rise d e x lo hd he hx (show x < lo by omega)
      simp only [hz, Int.mul_zero, Int.sub_zero] at hr
      have hh' := Int.mul_neg_of_pos_of_neg (Int.pow_pos (m:=5) hx) hl
      omega
  · by_cases e0 : hi = x
    · rw [e0] at hh
      omega
    · have hr := rise d e hi x hd he hhi (show hi < x by omega)
      simp only [hz, Int.mul_zero, Int.zero_sub] at hr
      have hh' := Int.mul_pos (Int.pow_pos (m:=5) hx) hh
      omega

private theorem T_pos (d e : Int) (hd : 1 ≤ d) (he : 2 ≤ e) :
    4 ≤ T d e := by
  have hP : 2 ≤ d*e := by
    have hm := Int.mul_le_mul_of_nonneg_right hd (show 0 ≤ e by omega)
    rw [Int.one_mul] at hm
    omega
  have hQ : 0 ≤ (d+e)*(15*(d*e)-14) := Int.mul_nonneg (by omega) (by omega)
  have hR := Int.mul_le_mul_of_nonneg_left (show 23 ≤ 15*(d*e)-7 by omega)
    (show 0 ≤ d*e by omega)
  have hT : T d e = (d*e)*(15*(d*e)-7)+(d+e)*(15*(d*e)-14) := by
    simp only [T]
    grind only
  have hS : (d*e)*23 = 23*(d*e) := Int.mul_comm _ _
  omega

private theorem adjacent_rational (d e i j : Int) (hd : 1 ≤ d) (he : 2 ≤ e)
    (hi : 0 < i) (hj : j ≤ 3) (hl : G (T d e-j) d e < 0)
    (hh : 0 < G (T d e-(j-1)) d e) : G (6*i) d e ≠ 0 := by
  have ht := T_pos d e hd he
  apply no_zero_outside d e (6*i) (T d e-j) (T d e-(j-1)) hd he
    (by omega) (by omega) hl hh
  omega

private theorem adjacent_integral (d e i j : Int) (hd : 1 ≤ d) (he : 2 ≤ e)
    (hi : 0 < i) (hj : 0 ≤ j) (hl : G (6*j) d e < 0)
    (hh : 0 < G (6*(j+1)) d e) : G (6*i) d e ≠ 0 := by
  apply no_zero_outside d e (6*i) (6*j) (6*(j+1)) hd he
    (by omega) (by omega) hl hh
  omega

private theorem row1 (e i : Int) (he : 2 ≤ e) (hi : 0 < i) : G (6*i) 1 e ≠ 0 := by
  by_cases hb : 5 ≤ e
  · have ha : 0 ≤ e-5 := by omega
    have h0 : e-5+5=e := by omega
    have hl := row1_lo (e-5) ha
    have hh := row1_hi (e-5) ha
    rw [h0] at hl hh
    apply adjacent_rational 1 e i 3 (by decide) he hi (by decide) (by omega) hh
  · have h : e = 2 ∨ e = 3 ∨ e = 4 := by omega
    rcases h with rfl | rfl | rfl
    · exact adjacent_integral 1 2 i 15 (by decide) (by decide) hi (by decide) (by decide) (by decide)
    · exact adjacent_integral 1 3 i 39 (by decide) (by decide) hi (by decide) (by decide) (by decide)
    · exact adjacent_integral 1 4 i 73 (by decide) (by decide) hi (by decide) (by decide) (by decide)

private theorem row2 (e i : Int) (he : 2 ≤ e) (hi : 0 < i) : G (6*i) 2 e ≠ 0 := by
  have ha : 0 ≤ e-2 := by omega
  have h0 : e-2+2=e := by omega
  have hl := row2_lo (e-2) ha
  have hh := row2_hi (e-2) ha
  rw [h0] at hl hh
  apply adjacent_rational 2 e i 3 (by decide) he hi (by decide) (by omega) hh

private theorem row3 (e i : Int) (he : 3 ≤ e) (hi : 0 < i) : G (6*i) 3 e ≠ 0 := by
  have ha : 0 ≤ e-3 := by omega
  have h0 : e-3+3=e := by omega
  have hl := row3_lo (e-3) ha
  have hh := row3_hi (e-3) ha
  rw [h0] at hl hh
  apply adjacent_rational 3 e i 3 (by decide) (by omega) hi (by decide) (by omega) hh

private theorem row4 (e i : Int) (he : 4 ≤ e) (hi : 0 < i) : G (6*i) 4 e ≠ 0 := by
  by_cases hb : 5 ≤ e
  · have ha : 0 ≤ e-5 := by omega
    have h0 : e-5+5=e := by omega
    have hl := row4_lo (e-5) ha
    have hh := row4_hi (e-5) ha
    rw [h0] at hl hh
    apply adjacent_rational 4 e i 2 (by decide) (by omega) hi (by decide) (by omega) hh
  · have h : e = 4 := by omega
    subst e
    exact adjacent_integral 4 4 i 922 (by decide) (by decide) hi (by decide) (by decide) (by decide)

theorem scaled_no_collision (d e i : Int) (hd : 1 ≤ d) (hde : d ≤ e)
    (he : 2 ≤ e) (hi : 0 < i) : G (6*i) d e ≠ 0 := by
  by_cases hb : 5 ≤ d
  · have ha : 0 ≤ d-5 := by omega
    have ha' : 0 ≤ e-5 := by omega
    have h0 : d-5+5=d := by omega
    have h0' : e-5+5=e := by omega
    have hl := bulk_lo (d-5) (e-5) ha ha'
    have hh := bulk_hi (d-5) (e-5) ha ha'
    rw [h0,h0'] at hl hh
    apply adjacent_rational d e i 2 hd he hi (by decide) (by omega) hh
  · have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact row1 e i he hi
    · exact row2 e i he hi
    · exact row3 e i hde hi
    · exact row4 e i hde hi

theorem balance_identity (b c d e f g : Int) (hf : f=c+g) (hs : b+c=d+e+f) :
    b=d+e+g ∧ b^2+c^2-(d^2+e^2+f^2) = 2*(d*e-g*(g+c-b)) := by
  have hb : b=d+e+g := by omega
  refine ⟨hb, ?_⟩
  rw [hb,hf]
  grind only

theorem seventh_no_collision (d e i : Int) (hd : 1 ≤ d) (hde : d ≤ e) (he : 2 ≤ e)
    (hi : 0 < i) :
    i^7+(i+offsetB d e)^7+(i+offsetC d e)^7 ≠ (i+d)^7+(i+e)^7+(i+offsetF d e)^7 := by
  intro h
  apply scaled_no_collision d e i hd hde he hi
  have heq : G (6*i) d e = (6:Int)^7 *
    (i^7+(i+offsetB d e)^7+(i+offsetC d e)^7-((i+d)^7+(i+e)^7+(i+offsetF d e)^7)) := by
    simp only [G]
    grind only
  rw [heq,h,Int.sub_self,Int.mul_zero]

theorem balanced_gap_one (b c d e f i : Int)
    (hd : 1 ≤ d) (hde : d ≤ e) (_hEB : e < b) (hBC : b ≤ c)
    (hf : f=c+1) (hs : b+c=d+e+f)
    (himb : b^2+c^2-(d^2+e^2+f^2)=2) (hi : 0 < i) :
    i^7+(i+b)^7+(i+c)^7 ≠ (i+d)^7+(i+e)^7+(i+f)^7 := by
  obtain ⟨hb,hid⟩ := balance_identity b c d e f 1 hf hs
  have hc : c=d+e+d*e-1 := by
    rw [himb, Int.one_mul] at hid
    omega
  have he : 2 ≤ e := by
    by_cases hh : 2 ≤ e
    · exact hh
    · have hed : e=1 := by omega
      have hdd : d=1 := by omega
      rw [hed,hdd] at hb hc
      have hb' : b=3 := by simpa using hb
      have hc' : c=2 := by simpa using hc
      omega
  have hff : f=offsetF d e := by simp only [offsetF]; omega
  rw [show b=offsetB d e from hb, show c=offsetC d e from hc,hff]
  exact seventh_no_collision d e i hd hde he hi

theorem absolute_branch (x y z u v w : Nat)
    (hx : 0 < x) (hxu : x < u) (huv : u ≤ v) (hvy : v < y) (hyz : y ≤ z)
    (hw : w = z+1) (hs : x+y+z = u+v+w)
    (hsquare : x^2+y^2+z^2 = u^2+v^2+w^2+2) :
    x^7+y^7+z^7 ≠ u^7+v^7+w^7 := by
  let b : Int := (y:Int)-x
  let c : Int := (z:Int)-x
  let d : Int := (u:Int)-x
  let e : Int := (v:Int)-x
  let f : Int := (w:Int)-x
  have hbal : b+c=d+e+f := by dsimp [b,c,d,e,f]; omega
  have hi : b^2+c^2-(d^2+e^2+f^2)=2 := by
    have lift := congrArg (fun k : Nat => (k : Int)) hsquare
    simp only [Int.natCast_add, Int.natCast_pow] at lift
    have hexp : b^2+c^2-(d^2+e^2+f^2) =
        ((x:Int)^2+(y:Int)^2+(z:Int)^2-((u:Int)^2+(v:Int)^2+(w:Int)^2))
          - 2*(x:Int)*(b+c-(d+e+f)) := by
      dsimp [b,c,d,e,f]
      grind only
    rw [hexp,hbal,Int.sub_self,Int.mul_zero,Int.sub_zero]
    omega
  have hh := balanced_gap_one b c d e f (x:Int)
    (by dsimp [d]; omega) (by dsimp [d,e]; omega)
    (by dsimp [e,b]; omega) (by dsimp [b,c]; omega)
    (by dsimp [f,c]; omega) hbal hi (by omega)
  intro hz
  apply hh
  have lift := congrArg (fun k : Nat => (k : Int)) hz
  simp only [Int.natCast_add, Int.natCast_pow] at lift
  simpa only [show (x:Int)+b=y by dsimp [b]; omega,
    show (x:Int)+c=z by dsimp [c]; omega, show (x:Int)+d=u by dsimp [d]; omega,
    show (x:Int)+e=v by dsimp [e]; omega, show (x:Int)+f=w by dsimp [f]; omega] using lift

#print axioms beta3
#print axioms beta4
#print axioms beta5
#print axioms beta6
#print axioms beta7
#print axioms bulk_lo
#print axioms bulk_hi
#print axioms row1_lo
#print axioms row1_hi
#print axioms row2_lo
#print axioms row2_hi
#print axioms row3_lo
#print axioms row3_hi
#print axioms row4_lo
#print axioms row4_hi

end OEISA230563GapOne

#print axioms OEISA230563GapOne.expanded
#print axioms OEISA230563GapOne.balance_identity
#print axioms OEISA230563GapOne.scaled_no_collision
#print axioms OEISA230563GapOne.seventh_no_collision
#print axioms OEISA230563GapOne.balanced_gap_one

#print axioms OEISA230563GapOne.absolute_branch
