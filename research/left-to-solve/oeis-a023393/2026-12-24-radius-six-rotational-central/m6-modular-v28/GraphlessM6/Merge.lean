import GraphlessM6.P000
import GraphlessM6.P001
import GraphlessM6.P002
import GraphlessM6.P003
import GraphlessM6.P004
import GraphlessM6.P005
import GraphlessM6.P006
import GraphlessM6.P007
import GraphlessM6.P008
import GraphlessM6.P009
import GraphlessM6.P010
import GraphlessM6.P011
import GraphlessM6.P012
import GraphlessM6.P013
import GraphlessM6.P014
import GraphlessM6.P015
import GraphlessM6.P016
import GraphlessM6.P017
import GraphlessM6.P018
import GraphlessM6.P019
namespace A023393M6
noncomputable section
open A023393M5
def topBrrllrrrrl : Box := ⟨fun i => (#[1000,1600,1900,2600,2600,2600,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1900,1900,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrllrrrrl : goLeft topBrrllrrrrl 5 3400 = pieceB006 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrllrrrrl : goRight topBrrllrrrrl 5 3400 = pieceB007 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrrl : NoBox topBrrllrrrrl := by
  apply glue _ 5 3400
  · rw [edgeArrllrrrrl]; exact pieceQ006
  · rw [edgeBrrllrrrrl]; exact pieceQ007
def topBrrllrrrrrlr : Box := ⟨fun i => (#[1000,1900,1900,2600,3000,3000,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrllrrrrrlr : goLeft topBrrllrrrrrlr 0 1600 = pieceB009 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrllrrrrrlr : goRight topBrrllrrrrrlr 0 1600 = pieceB010 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrrrlr : NoBox topBrrllrrrrrlr := by
  apply glue _ 0 1600
  · rw [edgeArrllrrrrrlr]; exact pieceQ009
  · rw [edgeBrrllrrrrrlr]; exact pieceQ010
def topBrrllrrrrrl : Box := ⟨fun i => (#[1000,1900,1900,2600,2600,2600,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrllrrrrrl : goLeft topBrrllrrrrrl 4 3000 = pieceB008 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrllrrrrrl : goRight topBrrllrrrrrl 4 3000 = topBrrllrrrrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrrrl : NoBox topBrrllrrrrrl := by
  apply glue _ 4 3000
  · rw [edgeArrllrrrrrl]; exact pieceQ008
  · rw [edgeBrrllrrrrrl]; exact topQrrllrrrrrlr
def topBrrllrrrrr : Box := ⟨fun i => (#[1000,1900,1900,2600,2600,2600,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrllrrrrr : goLeft topBrrllrrrrr 5 3400 = topBrrllrrrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrllrrrrr : goRight topBrrllrrrrr 5 3400 = pieceB011 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrrr : NoBox topBrrllrrrrr := by
  apply glue _ 5 3400
  · rw [edgeArrllrrrrr]; exact topQrrllrrrrrl
  · rw [edgeBrrllrrrrr]; exact pieceQ011
def topBrrllrrrr : Box := ⟨fun i => (#[1000,1600,1900,2600,2600,2600,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrllrrrr : goLeft topBrrllrrrr 1 1900 = topBrrllrrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrllrrrr : goRight topBrrllrrrr 1 1900 = topBrrllrrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrr : NoBox topBrrllrrrr := by
  apply glue _ 1 1900
  · rw [edgeArrllrrrr]; exact topQrrllrrrrl
  · rw [edgeBrrllrrrr]; exact topQrrllrrrrr
def topBrrllrrr : Box := ⟨fun i => (#[1000,1600,1900,2600,2600,2600,2600,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrllrrr : goLeft topBrrllrrr 6 3400 = pieceB005 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrllrrr : goRight topBrrllrrr 6 3400 = topBrrllrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrr : NoBox topBrrllrrr := by
  apply glue _ 6 3400
  · rw [edgeArrllrrr]; exact pieceQ005
  · rw [edgeBrrllrrr]; exact topQrrllrrrr
def topBrrllrr : Box := ⟨fun i => (#[1000,1600,1600,2600,2600,2600,2600,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrllrr : goLeft topBrrllrr 2 1900 = pieceB004 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrllrr : goRight topBrrllrr 2 1900 = topBrrllrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrr : NoBox topBrrllrr := by
  apply glue _ 2 1900
  · rw [edgeArrllrr]; exact pieceQ004
  · rw [edgeBrrllrr]; exact topQrrllrrr
def topBrrllr : Box := ⟨fun i => (#[1000,1600,1600,2600,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrllr : goLeft topBrrllr 7 3400 = pieceB003 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrllr : goRight topBrrllr 7 3400 = topBrrllrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllr : NoBox topBrrllr := by
  apply glue _ 7 3400
  · rw [edgeArrllr]; exact pieceQ003
  · rw [edgeBrrllr]; exact topQrrllrr
def topBrrll : Box := ⟨fun i => (#[1000,1000,1000,2600,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2200,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrll : goLeft topBrrll 1 1600 = pieceB002 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrll : goRight topBrrll 1 1600 = topBrrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrll : NoBox topBrrll := by
  apply glue _ 1 1600
  · rw [edgeArrll]; exact pieceQ002
  · rw [edgeBrrll]; exact topQrrllr
def topBrrlrrlrlrlllrrrrllr : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3400,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrllr : goLeft topBrrlrrlrlrlllrrrrllr 0 1300 = pieceB020 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrllr : goRight topBrrlrrlrlrlllrrrrllr 0 1300 = pieceB021 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrllr : NoBox topBrrlrrlrlrlllrrrrllr := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlllrrrrllr]; exact pieceQ020
  · rw [edgeBrrlrrlrlrlllrrrrllr]; exact pieceQ021
def topBrrlrrlrlrlllrrrrll : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrll : goLeft topBrrlrrlrlrlllrrrrll 7 4000 = pieceB019 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrll : goRight topBrrlrrlrlrlllrrrrll 7 4000 = topBrrlrrlrlrlllrrrrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrll : NoBox topBrrlrrlrlrlllrrrrll := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlllrrrrll]; exact pieceQ019
  · rw [edgeBrrlrrlrlrlllrrrrll]; exact topQrrlrrlrlrlllrrrrllr
def topBrrlrrlrlrlllrrrrl : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrl : goLeft topBrrlrrlrlrlllrrrrl 3 3000 = topBrrlrrlrlrlllrrrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrl : goRight topBrrlrrlrlrlllrrrrl 3 3000 = pieceB022 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrl : NoBox topBrrlrrlrlrlllrrrrl := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlllrrrrl]; exact topQrrlrrlrlrlllrrrrll
  · rw [edgeBrrlrrlrlrlllrrrrl]; exact pieceQ022
def topBrrlrrlrlrlllrrrrrlrlr : Box := ⟨fun i => (#[1150,1300,2500,2600,3000,3000,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrrlrlr : goLeft topBrrlrrlrlrlllrrrrrlrlr 5 3200 = pieceB025 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrrlrlr : goRight topBrrlrrlrlrlllrrrrrlrlr 5 3200 = pieceB026 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlrlr : NoBox topBrrlrrlrlrlllrrrrrlrlr := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlllrrrrrlrlr]; exact pieceQ025
  · rw [edgeBrrlrrlrlrlllrrrrrlrlr]; exact pieceQ026
def topBrrlrrlrlrlllrrrrrlrl : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrrlrl : goLeft topBrrlrrlrlrlllrrrrrlrl 0 1150 = pieceB024 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrrlrl : goRight topBrrlrrlrlrlllrrrrrlrl 0 1150 = topBrrlrrlrlrlllrrrrrlrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlrl : NoBox topBrrlrrlrlrlllrrrrrlrl := by
  apply glue _ 0 1150
  · rw [edgeArrlrrlrlrlllrrrrrlrl]; exact pieceQ024
  · rw [edgeBrrlrrlrlrlllrrrrrlrl]; exact topQrrlrrlrlrlllrrrrrlrlr
def topBrrlrrlrlrlllrrrrrlrrl : Box := ⟨fun i => (#[1300,1300,2500,2600,3000,3000,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3200,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrrlrrl : goLeft topBrrlrrlrlrlllrrrrrlrrl 5 3200 = pieceB027 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrrlrrl : goRight topBrrlrrlrlrlllrrrrrlrrl 5 3200 = pieceB028 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlrrl : NoBox topBrrlrrlrlrlllrrrrrlrrl := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlllrrrrrlrrl]; exact pieceQ027
  · rw [edgeBrrlrrlrlrlllrrrrrlrrl]; exact pieceQ028
def topBrrlrrlrlrlllrrrrrlrr : Box := ⟨fun i => (#[1300,1300,2500,2600,3000,3000,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrrlrr : goLeft topBrrlrrlrlrlllrrrrrlrr 4 3200 = topBrrlrrlrlrlllrrrrrlrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrrlrr : goRight topBrrlrrlrlrlllrrrrrlrr 4 3200 = pieceB029 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlrr : NoBox topBrrlrrlrlrlllrrrrrlrr := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrlllrrrrrlrr]; exact topQrrlrrlrlrlllrrrrrlrrl
  · rw [edgeBrrlrrlrlrlllrrrrrlrr]; exact pieceQ029
def topBrrlrrlrlrlllrrrrrlr : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrrlr : goLeft topBrrlrrlrlrlllrrrrrlr 0 1300 = topBrrlrrlrlrlllrrrrrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrrlr : goRight topBrrlrrlrlrlllrrrrrlr 0 1300 = topBrrlrrlrlrlllrrrrrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlr : NoBox topBrrlrrlrlrlllrrrrrlr := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlllrrrrrlr]; exact topQrrlrrlrlrlllrrrrrlrl
  · rw [edgeBrrlrrlrlrlllrrrrrlr]; exact topQrrlrrlrlrlllrrrrrlrr
def topBrrlrrlrlrlllrrrrrl : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrrl : goLeft topBrrlrrlrlrlllrrrrrl 7 4000 = pieceB023 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrrl : goRight topBrrlrrlrlrlllrrrrrl 7 4000 = topBrrlrrlrlrlllrrrrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrl : NoBox topBrrlrrlrlrlllrrrrrl := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlllrrrrrl]; exact pieceQ023
  · rw [edgeBrrlrrlrlrlllrrrrrl]; exact topQrrlrrlrlrlllrrrrrlr
def topBrrlrrlrlrlllrrrrrrr : Box := ⟨fun i => (#[1000,1300,2500,3000,3000,3000,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrrrr : goLeft topBrrlrrlrlrlllrrrrrrr 0 1300 = pieceB031 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrrrr : goRight topBrrlrrlrlrlllrrrrrrr 0 1300 = pieceB032 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrrr : NoBox topBrrlrrlrlrlllrrrrrrr := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlllrrrrrrr]; exact pieceQ031
  · rw [edgeBrrlrrlrlrlllrrrrrrr]; exact pieceQ032
def topBrrlrrlrlrlllrrrrrr : Box := ⟨fun i => (#[1000,1300,2500,3000,3000,3000,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrrr : goLeft topBrrlrrlrlrlllrrrrrr 7 4000 = pieceB030 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrrr : goRight topBrrlrrlrlrlllrrrrrr 7 4000 = topBrrlrrlrlrlllrrrrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrr : NoBox topBrrlrrlrlrlllrrrrrr := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlllrrrrrr]; exact pieceQ030
  · rw [edgeBrrlrrlrlrlllrrrrrr]; exact topQrrlrrlrlrlllrrrrrrr
def topBrrlrrlrlrlllrrrrr : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrrr : goLeft topBrrlrrlrlrlllrrrrr 3 3000 = topBrrlrrlrlrlllrrrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrrr : goRight topBrrlrrlrlrlllrrrrr 3 3000 = topBrrlrrlrlrlllrrrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrr : NoBox topBrrlrrlrlrlllrrrrr := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlllrrrrr]; exact topQrrlrrlrlrlllrrrrrl
  · rw [edgeBrrlrrlrlrlllrrrrr]; exact topQrrlrrlrlrlllrrrrrr
def topBrrlrrlrlrlllrrrr : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrrr : goLeft topBrrlrrlrlrlllrrrr 6 3600 = topBrrlrrlrlrlllrrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrrr : goRight topBrrlrrlrlrlllrrrr 6 3600 = topBrrlrrlrlrlllrrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrr : NoBox topBrrlrrlrlrlllrrrr := by
  apply glue _ 6 3600
  · rw [edgeArrlrrlrlrlllrrrr]; exact topQrrlrrlrlrlllrrrrl
  · rw [edgeBrrlrrlrlrlllrrrr]; exact topQrrlrrlrlrlllrrrrr
def topBrrlrrlrlrlllrrr : Box := ⟨fun i => (#[1000,1300,2500,2600,2600,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrrr : goLeft topBrrlrrlrlrlllrrr 4 3000 = pieceB018 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrrr : goRight topBrrlrrlrlrlllrrr 4 3000 = topBrrlrrlrlrlllrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrr : NoBox topBrrlrrlrlrlllrrr := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrlllrrr]; exact pieceQ018
  · rw [edgeBrrlrrlrlrlllrrr]; exact topQrrlrrlrlrlllrrrr
def topBrrlrrlrlrlllrr : Box := ⟨fun i => (#[1000,1300,2200,2600,2600,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllrr : goLeft topBrrlrrlrlrlllrr 2 2500 = pieceB017 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllrr : goRight topBrrlrrlrlrlllrr 2 2500 = topBrrlrrlrlrlllrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrr : NoBox topBrrlrrlrlrlllrr := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlllrr]; exact pieceQ017
  · rw [edgeBrrlrrlrlrlllrr]; exact topQrrlrrlrlrlllrrr
def topBrrlrrlrlrlllr : Box := ⟨fun i => (#[1000,1300,2200,2600,2600,2600,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlllr : goLeft topBrrlrrlrlrlllr 5 3000 = pieceB016 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlllr : goRight topBrrlrrlrlrlllr 5 3000 = topBrrlrrlrlrlllrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllr : NoBox topBrrlrrlrlrlllr := by
  apply glue _ 5 3000
  · rw [edgeArrlrrlrlrlllr]; exact pieceQ016
  · rw [edgeBrrlrrlrlrlllr]; exact topQrrlrrlrlrlllrr
def topBrrlrrlrlrlll : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlll : goLeft topBrrlrrlrlrlll 1 1300 = pieceB015 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlll : goRight topBrrlrrlrlrlll 1 1300 = topBrrlrrlrlrlllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlll : NoBox topBrrlrrlrlrlll := by
  apply glue _ 1 1300
  · rw [edgeArrlrrlrlrlll]; exact pieceQ015
  · rw [edgeBrrlrrlrlrlll]; exact topQrrlrrlrlrlllr
def topBrrlrrlrlrllrrllrlr : Box := ⟨fun i => (#[1000,1600,2200,2900,2900,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3200,3200,3200,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrllrlr : goLeft topBrrlrrlrlrllrrllrlr 1 1750 = pieceB036 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrllrlr : goRight topBrrlrrlrlrllrrllrlr 1 1750 = pieceB037 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrllrlr : NoBox topBrrlrrlrlrllrrllrlr := by
  apply glue _ 1 1750
  · rw [edgeArrlrrlrlrllrrllrlr]; exact pieceQ036
  · rw [edgeBrrlrrlrlrllrrllrlr]; exact pieceQ037
def topBrrlrrlrlrllrrllrl : Box := ⟨fun i => (#[1000,1600,2200,2600,2900,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3200,3200,3200,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrllrl : goLeft topBrrlrrlrlrllrrllrl 3 2900 = pieceB035 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrllrl : goRight topBrrlrrlrlrllrrllrl 3 2900 = topBrrlrrlrlrllrrllrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrllrl : NoBox topBrrlrrlrlrllrrllrl := by
  apply glue _ 3 2900
  · rw [edgeArrlrrlrlrllrrllrl]; exact pieceQ035
  · rw [edgeBrrlrrlrlrllrrllrl]; exact topQrrlrrlrlrllrrllrlr
def topBrrlrrlrlrllrrllr : Box := ⟨fun i => (#[1000,1600,2200,2600,2900,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3200,3200,3200,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrllr : goLeft topBrrlrrlrlrllrrllr 1 1900 = topBrrlrrlrlrllrrllrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrllr : goRight topBrrlrrlrlrllrrllr 1 1900 = pieceB038 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrllr : NoBox topBrrlrrlrlrllrrllr := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrllr]; exact topQrrlrrlrlrllrrllrl
  · rw [edgeBrrlrrlrlrllrrllr]; exact pieceQ038
def topBrrlrrlrlrllrrll : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3200,3200,3200,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrll : goLeft topBrrlrrlrlrllrrll 4 2900 = pieceB034 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrll : goRight topBrrlrrlrlrllrrll 4 2900 = topBrrlrrlrlrllrrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrll : NoBox topBrrlrrlrlrllrrll := by
  apply glue _ 4 2900
  · rw [edgeArrlrrlrlrllrrll]; exact pieceQ034
  · rw [edgeBrrlrrlrlrllrrll]; exact topQrrlrrlrlrllrrllr
def topBrrlrrlrlrllrrlrrlllrr : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3400,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3000,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrlllrr : goLeft topBrrlrrlrlrllrrlrrlllrr 0 1300 = pieceB042 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrlllrr : goRight topBrrlrrlrlrllrrlrrlllrr 0 1300 = pieceB043 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlllrr : NoBox topBrrlrrlrlrllrrlrrlllrr := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrllrrlrrlllrr]; exact pieceQ042
  · rw [edgeBrrlrrlrlrllrrlrrlllrr]; exact pieceQ043
def topBrrlrrlrlrllrrlrrlllr : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3000,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrlllr : goLeft topBrrlrrlrlrllrrlrrlllr 7 4000 = pieceB041 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrlllr : goRight topBrrlrrlrlrllrrlrrlllr 7 4000 = topBrrlrrlrlrllrrlrrlllrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlllr : NoBox topBrrlrrlrlrllrrlrrlllr := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrllrrlrrlllr]; exact pieceQ041
  · rw [edgeBrrlrrlrlrllrrlrrlllr]; exact topQrrlrrlrlrllrrlrrlllrr
def topBrrlrrlrlrllrrlrrlll : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3000,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrlll : goLeft topBrrlrrlrlrllrrlrrlll 2 2500 = pieceB040 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrlll : goRight topBrrlrrlrlrllrrlrrlll 2 2500 = topBrrlrrlrlrllrrlrrlllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlll : NoBox topBrrlrrlrlrllrrlrrlll := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrlrrlll]; exact pieceQ040
  · rw [edgeBrrlrrlrlrllrrlrrlll]; exact topQrrlrrlrlrllrrlrrlllr
def topBrrlrrlrlrllrrlrrll : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrll : goLeft topBrrlrrlrlrllrrlrrll 1 1900 = topBrrlrrlrlrllrrlrrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrll : goRight topBrrlrrlrlrllrrlrrll 1 1900 = pieceB044 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrll : NoBox topBrrlrrlrlrllrrlrrll := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrll]; exact topQrrlrrlrlrllrrlrrlll
  · rw [edgeBrrlrrlrlrllrrlrrll]; exact pieceQ044
def topBrrlrrlrlrllrrlrrlrl : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3400,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrlrl : goLeft topBrrlrrlrlrllrrlrrlrl 2 2500 = pieceB045 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrlrl : goRight topBrrlrrlrlrllrrlrrlrl 2 2500 = pieceB046 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlrl : NoBox topBrrlrrlrlrllrrlrrlrl := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrlrrlrl]; exact pieceQ045
  · rw [edgeBrrlrrlrlrllrrlrrlrl]; exact pieceQ046
def topBrrlrrlrlrllrrlrrlr : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrlr : goLeft topBrrlrrlrlrllrrlrrlr 1 1900 = topBrrlrrlrlrllrrlrrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrlr : goRight topBrrlrrlrlrllrrlrrlr 1 1900 = pieceB047 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlr : NoBox topBrrlrrlrlrllrrlrrlr := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrlr]; exact topQrrlrrlrlrllrrlrrlrl
  · rw [edgeBrrlrrlrlrllrrlrrlr]; exact pieceQ047
def topBrrlrrlrlrllrrlrrl : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,3600,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrl : goLeft topBrrlrrlrlrllrrlrrl 3 3000 = topBrrlrrlrlrllrrlrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrl : goRight topBrrlrrlrlrllrrlrrl 3 3000 = topBrrlrrlrlrllrrlrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrl : NoBox topBrrlrrlrlrllrrlrrl := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrllrrlrrl]; exact topQrrlrrlrlrllrrlrrll
  · rw [edgeBrrlrrlrlrllrrlrrl]; exact topQrrlrrlrlrllrrlrrlr
def topBrrlrrlrlrllrrlrrrllrrlrll : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3600,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1900,2800,3000,3300,3300,3700,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrllrrlrll : goLeft topBrrlrrlrlrllrrlrrrllrrlrll 3 2800 = pieceB051 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrllrrlrll : goRight topBrrlrrlrlrllrrlrrrllrrlrll 3 2800 = pieceB052 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrlrll : NoBox topBrrlrrlrlrllrrlrrrllrrlrll := by
  apply glue _ 3 2800
  · rw [edgeArrlrrlrlrllrrlrrrllrrlrll]; exact pieceQ051
  · rw [edgeBrrlrrlrlrllrrlrrrllrrlrll]; exact pieceQ052
def topBrrlrrlrlrllrrlrrrllrrlrlr : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3700,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1900,2800,3000,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrllrrlrlr : goLeft topBrrlrrlrlrllrrlrrrllrrlrlr 3 2800 = pieceB053 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrllrrlrlr : goRight topBrrlrrlrlrllrrlrrrllrrlrlr 3 2800 = pieceB054 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrlrlr : NoBox topBrrlrrlrlrllrrlrrrllrrlrlr := by
  apply glue _ 3 2800
  · rw [edgeArrlrrlrlrllrrlrrrllrrlrlr]; exact pieceQ053
  · rw [edgeBrrlrrlrlrllrrlrrrllrrlrlr]; exact pieceQ054
def topBrrlrrlrlrllrrlrrrllrrlrl : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3600,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1900,2800,3000,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrllrrlrl : goLeft topBrrlrrlrlrllrrlrrrllrrlrl 6 3700 = topBrrlrrlrlrllrrlrrrllrrlrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrllrrlrl : goRight topBrrlrrlrlrllrrlrrrllrrlrl 6 3700 = topBrrlrrlrlrllrrlrrrllrrlrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrlrl : NoBox topBrrlrrlrlrllrrlrrrllrrlrl := by
  apply glue _ 6 3700
  · rw [edgeArrlrrlrlrllrrlrrrllrrlrl]; exact topQrrlrrlrlrllrrlrrrllrrlrll
  · rw [edgeBrrlrrlrlrllrrlrrrllrrlrl]; exact topQrrlrrlrlrllrrlrrrllrrlrlr
def topBrrlrrlrlrllrrlrrrllrrlr : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3600,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3000,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrllrrlr : goLeft topBrrlrrlrlrllrrlrrrllrrlr 0 1300 = topBrrlrrlrlrllrrlrrrllrrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrllrrlr : goRight topBrrlrrlrlrllrrlrrrllrrlr 0 1300 = pieceB055 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrlr : NoBox topBrrlrrlrlrllrrlrrrllrrlr := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrllrrlrrrllrrlr]; exact topQrrlrrlrlrllrrlrrrllrrlrl
  · rw [edgeBrrlrrlrlrllrrlrrrllrrlr]; exact pieceQ055
def topBrrlrrlrlrllrrlrrrllrrl : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3000,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrllrrl : goLeft topBrrlrrlrlrllrrlrrrllrrl 7 4100 = pieceB050 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrllrrl : goRight topBrrlrrlrlrllrrlrrrllrrl 7 4100 = topBrrlrrlrlrllrrlrrrllrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrl : NoBox topBrrlrrlrlrllrrlrrrllrrl := by
  apply glue _ 7 4100
  · rw [edgeArrlrrlrlrllrrlrrrllrrl]; exact pieceQ050
  · rw [edgeBrrlrrlrlrllrrlrrrllrrl]; exact topQrrlrrlrlrllrrlrrrllrrlr
def topBrrlrrlrlrllrrlrrrllrr : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrllrr : goLeft topBrrlrrlrlrllrrlrrrllrr 1 1900 = topBrrlrrlrlrllrrlrrrllrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrllrr : goRight topBrrlrrlrlrllrrlrrrllrr 1 1900 = pieceB056 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrr : NoBox topBrrlrrlrlrllrrlrrrllrr := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrrllrr]; exact topQrrlrrlrlrllrrlrrrllrrl
  · rw [edgeBrrlrrlrlrllrrlrrrllrr]; exact pieceQ056
def topBrrlrrlrlrllrrlrrrllr : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrllr : goLeft topBrrlrrlrlrllrrlrrrllr 7 4000 = pieceB049 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrllr : goRight topBrrlrrlrlrllrrlrrrllr 7 4000 = topBrrlrrlrlrllrrlrrrllrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllr : NoBox topBrrlrrlrlrllrrlrrrllr := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrllrrlrrrllr]; exact pieceQ049
  · rw [edgeBrrlrrlrlrllrrlrrrllr]; exact topQrrlrrlrlrllrrlrrrllrr
def topBrrlrrlrlrllrrlrrrll : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrll : goLeft topBrrlrrlrlrllrrlrrrll 2 2500 = pieceB048 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrll : goRight topBrrlrrlrlrllrrlrrrll 2 2500 = topBrrlrrlrlrllrrlrrrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrll : NoBox topBrrlrrlrlrllrrlrrrll := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrlrrrll]; exact pieceQ048
  · rw [edgeBrrlrrlrlrllrrlrrrll]; exact topQrrlrrlrlrllrrlrrrllr
def topBrrlrrlrlrllrrlrrrl : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrl : goLeft topBrrlrrlrlrllrrlrrrl 5 3300 = topBrrlrrlrlrllrrlrrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrl : goRight topBrrlrrlrlrllrrlrrrl 5 3300 = pieceB057 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrl : NoBox topBrrlrrlrlrllrrlrrrl := by
  apply glue _ 5 3300
  · rw [edgeArrlrrlrlrllrrlrrrl]; exact topQrrlrrlrlrllrrlrrrll
  · rw [edgeBrrlrrlrlrllrrlrrrl]; exact pieceQ057
def topBrrlrrlrlrllrrlrrrrlll : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2500,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrlll : goLeft topBrrlrrlrlrllrrlrrrrlll 0 1300 = pieceB058 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrlll : goRight topBrrlrrlrlrllrrlrrrrlll 0 1300 = pieceB059 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlll : NoBox topBrrlrrlrlrllrrlrrrrlll := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrllrrlrrrrlll]; exact pieceQ058
  · rw [edgeBrrlrrlrlrllrrlrrrrlll]; exact pieceQ059
def topBrrlrrlrlrllrrlrrrrll : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2500,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrll : goLeft topBrrlrrlrlrllrrlrrrrll 1 1900 = topBrrlrrlrlrllrrlrrrrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrll : goRight topBrrlrrlrlrllrrlrrrrll 1 1900 = pieceB060 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrll : NoBox topBrrlrrlrlrllrrlrrrrll := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrrrll]; exact topQrrlrrlrlrllrrlrrrrlll
  · rw [edgeBrrlrrlrlrllrrlrrrrll]; exact pieceQ060
def topBrrlrrlrlrllrrlrrrrlrrlrl : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3200,3600,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1900,2800,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrlrrlrl : goLeft topBrrlrrlrlrllrrlrrrrlrrlrl 6 3700 = pieceB063 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrlrrlrl : goRight topBrrlrrlrlrllrrlrrrrlrrlrl 6 3700 = pieceB064 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrlrl : NoBox topBrrlrrlrlrllrrlrrrrlrrlrl := by
  apply glue _ 6 3700
  · rw [edgeArrlrrlrlrllrrlrrrrlrrlrl]; exact pieceQ063
  · rw [edgeBrrlrrlrlrllrrlrrrrlrrlrl]; exact pieceQ064
def topBrrlrrlrlrllrrlrrrrlrrlrrr : Box := ⟨fun i => (#[1300,1600,2500,3000,3000,3200,3700,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrlrrlrrr : goLeft topBrrlrrlrlrllrrlrrrrlrrlrrr 4 3150 = pieceB066 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrlrrlrrr : goRight topBrrlrrlrlrllrrlrrrrlrrlrrr 4 3150 = pieceB067 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrlrrr : NoBox topBrrlrrlrlrllrrlrrrrlrrlrrr := by
  apply glue _ 4 3150
  · rw [edgeArrlrrlrlrllrrlrrrrlrrlrrr]; exact pieceQ066
  · rw [edgeBrrlrrlrlrllrrlrrrrlrrlrrr]; exact pieceQ067
def topBrrlrrlrlrllrrlrrrrlrrlrr : Box := ⟨fun i => (#[1300,1600,2500,3000,3000,3200,3600,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrlrrlrr : goLeft topBrrlrrlrlrllrrlrrrrlrrlrr 6 3700 = pieceB065 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrlrrlrr : goRight topBrrlrrlrlrllrrlrrrrlrrlrr 6 3700 = topBrrlrrlrlrllrrlrrrrlrrlrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrlrr : NoBox topBrrlrrlrlrllrrlrrrrlrrlrr := by
  apply glue _ 6 3700
  · rw [edgeArrlrrlrlrllrrlrrrrlrrlrr]; exact pieceQ065
  · rw [edgeBrrlrrlrlrllrrlrrrrlrrlrr]; exact topQrrlrrlrlrllrrlrrrrlrrlrrr
def topBrrlrrlrlrllrrlrrrrlrrlr : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3200,3600,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrlrrlr : goLeft topBrrlrrlrlrllrrlrrrrlrrlr 0 1300 = topBrrlrrlrlrllrrlrrrrlrrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrlrrlr : goRight topBrrlrrlrlrllrrlrrrrlrrlr 0 1300 = topBrrlrrlrlrllrrlrrrrlrrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrlr : NoBox topBrrlrrlrlrllrrlrrrrlrrlr := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrllrrlrrrrlrrlr]; exact topQrrlrrlrlrllrrlrrrrlrrlrl
  · rw [edgeBrrlrrlrlrllrrlrrrrlrrlr]; exact topQrrlrrlrlrllrrlrrrrlrrlrr
def topBrrlrrlrlrllrrlrrrrlrrl : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3200,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrlrrl : goLeft topBrrlrrlrlrllrrlrrrrlrrl 7 4100 = pieceB062 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrlrrl : goRight topBrrlrrlrlrllrrlrrrrlrrl 7 4100 = topBrrlrrlrlrllrrlrrrrlrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrl : NoBox topBrrlrrlrlrllrrlrrrrlrrl := by
  apply glue _ 7 4100
  · rw [edgeArrlrrlrlrllrrlrrrrlrrl]; exact pieceQ062
  · rw [edgeBrrlrrlrlrllrrlrrrrlrrl]; exact topQrrlrrlrlrllrrlrrrrlrrlr
def topBrrlrrlrlrllrrlrrrrlrr : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3200,3600,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrlrr : goLeft topBrrlrrlrlrllrrlrrrrlrr 1 1900 = topBrrlrrlrlrllrrlrrrrlrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrlrr : goRight topBrrlrrlrlrllrrlrrrrlrr 1 1900 = pieceB068 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrr : NoBox topBrrlrrlrlrllrrlrrrrlrr := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrrrlrr]; exact topQrrlrrlrlrllrrlrrrrlrrl
  · rw [edgeBrrlrrlrlrllrrlrrrrlrr]; exact pieceQ068
def topBrrlrrlrlrllrrlrrrrlr : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrlr : goLeft topBrrlrrlrlrllrrlrrrrlr 7 4000 = pieceB061 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrlr : goRight topBrrlrrlrlrllrrlrrrrlr 7 4000 = topBrrlrrlrlrllrrlrrrrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlr : NoBox topBrrlrrlrlrllrrlrrrrlr := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrllrrlrrrrlr]; exact pieceQ061
  · rw [edgeBrrlrrlrlrllrrlrrrrlr]; exact topQrrlrrlrlrllrrlrrrrlrr
def topBrrlrrlrlrllrrlrrrrl : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3300,3300,3300,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrrl : goLeft topBrrlrrlrlrllrrlrrrrl 2 2500 = topBrrlrrlrlrllrrlrrrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrrl : goRight topBrrlrrlrlrllrrlrrrrl 2 2500 = topBrrlrrlrlrllrrlrrrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrl : NoBox topBrrlrrlrlrllrrlrrrrl := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrlrrrrl]; exact topQrrlrrlrlrllrrlrrrrll
  · rw [edgeBrrlrrlrlrllrrlrrrrl]; exact topQrrlrrlrlrllrrlrrrrlr
def topBrrlrrlrlrllrrlrrrr : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrrr : goLeft topBrrlrrlrlrllrrlrrrr 5 3300 = topBrrlrrlrlrllrrlrrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrrr : goRight topBrrlrrlrlrllrrlrrrr 5 3300 = pieceB069 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrr : NoBox topBrrlrrlrlrllrrlrrrr := by
  apply glue _ 5 3300
  · rw [edgeArrlrrlrlrllrrlrrrr]; exact topQrrlrrlrlrllrrlrrrrl
  · rw [edgeBrrlrrlrlrllrrlrrrr]; exact pieceQ069
def topBrrlrrlrlrllrrlrrr : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3200,3600,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrrr : goLeft topBrrlrrlrlrllrrlrrr 3 3000 = topBrrlrrlrlrllrrlrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrrr : goRight topBrrlrrlrlrllrrlrrr 3 3000 = topBrrlrrlrlrllrrlrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrr : NoBox topBrrlrrlrlrllrrlrrr := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrllrrlrrr]; exact topQrrlrrlrlrllrrlrrrl
  · rw [edgeBrrlrrlrlrllrrlrrr]; exact topQrrlrrlrlrllrrlrrrr
def topBrrlrrlrlrllrrlrr : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlrr : goLeft topBrrlrrlrlrllrrlrr 6 3600 = topBrrlrrlrlrllrrlrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlrr : goRight topBrrlrrlrlrllrrlrr 6 3600 = topBrrlrrlrlrllrrlrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrr : NoBox topBrrlrrlrlrllrrlrr := by
  apply glue _ 6 3600
  · rw [edgeArrlrrlrlrllrrlrr]; exact topQrrlrrlrlrllrrlrrl
  · rw [edgeBrrlrrlrlrllrrlrr]; exact topQrrlrrlrlrllrrlrrr
def topBrrlrrlrlrllrrlr : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrlr : goLeft topBrrlrrlrlrllrrlr 4 3000 = pieceB039 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrlr : goRight topBrrlrrlrlrllrrlr 4 3000 = topBrrlrrlrlrllrrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlr : NoBox topBrrlrrlrlrllrrlr := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrllrrlr]; exact pieceQ039
  · rw [edgeBrrlrrlrlrllrrlr]; exact topQrrlrrlrlrllrrlrr
def topBrrlrrlrlrllrrl : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrl : goLeft topBrrlrrlrlrllrrl 5 3200 = topBrrlrrlrlrllrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrl : goRight topBrrlrrlrlrllrrl 5 3200 = topBrrlrrlrlrllrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrl : NoBox topBrrlrrlrlrllrrl := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrllrrl]; exact topQrrlrrlrlrllrrll
  · rw [edgeBrrlrrlrlrllrrl]; exact topQrrlrrlrlrllrrlr
def topBrrlrrlrlrllrrrrrrrl : Box := ⟨fun i => (#[1600,1600,2200,3000,3200,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1900,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrrrrrrl : goLeft topBrrlrrlrlrllrrrrrrrl 2 2500 = pieceB074 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrrrrrrl : goRight topBrrlrrlrlrllrrrrrrrl 2 2500 = pieceB075 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrrrrrl : NoBox topBrrlrrlrlrllrrrrrrrl := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrrrrrrl]; exact pieceQ074
  · rw [edgeBrrlrrlrlrllrrrrrrrl]; exact pieceQ075
def topBrrlrrlrlrllrrrrrrr : Box := ⟨fun i => (#[1600,1600,2200,3000,3200,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrrrrrr : goLeft topBrrlrrlrlrllrrrrrrr 0 1900 = topBrrlrrlrlrllrrrrrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrrrrrr : goRight topBrrlrrlrlrllrrrrrrr 0 1900 = pieceB076 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrrrrr : NoBox topBrrlrrlrlrllrrrrrrr := by
  apply glue _ 0 1900
  · rw [edgeArrlrrlrlrllrrrrrrr]; exact topQrrlrrlrlrllrrrrrrrl
  · rw [edgeBrrlrrlrlrllrrrrrrr]; exact pieceQ076
def topBrrlrrlrlrllrrrrrr : Box := ⟨fun i => (#[1600,1600,2200,2600,3200,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrrrrr : goLeft topBrrlrrlrlrllrrrrrr 3 3000 = pieceB073 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrrrrr : goRight topBrrlrrlrlrllrrrrrr 3 3000 = topBrrlrrlrlrllrrrrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrrrr : NoBox topBrrlrrlrlrllrrrrrr := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrllrrrrrr]; exact pieceQ073
  · rw [edgeBrrlrrlrlrllrrrrrr]; exact topQrrlrrlrlrllrrrrrrr
def topBrrlrrlrlrllrrrrr : Box := ⟨fun i => (#[1600,1600,2200,2600,3000,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrrrr : goLeft topBrrlrrlrlrllrrrrr 4 3200 = pieceB072 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrrrr : goRight topBrrlrrlrlrllrrrrr 4 3200 = topBrrlrrlrlrllrrrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrrr : NoBox topBrrlrrlrlrllrrrrr := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrllrrrrr]; exact pieceQ072
  · rw [edgeBrrlrrlrlrllrrrrr]; exact topQrrlrrlrlrllrrrrrr
def topBrrlrrlrlrllrrrr : Box := ⟨fun i => (#[1600,1600,2200,2600,2600,3200,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrrr : goLeft topBrrlrrlrlrllrrrr 4 3000 = pieceB071 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrrr : goRight topBrrlrrlrlrllrrrr 4 3000 = topBrrlrrlrlrllrrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrr : NoBox topBrrlrrlrlrllrrrr := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrllrrrr]; exact pieceQ071
  · rw [edgeBrrlrrlrlrllrrrr]; exact topQrrlrrlrlrllrrrrr
def topBrrlrrlrlrllrrr : Box := ⟨fun i => (#[1600,1600,2200,2600,2600,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrrr : goLeft topBrrlrrlrlrllrrr 5 3200 = pieceB070 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrrr : goRight topBrrlrrlrlrllrrr 5 3200 = topBrrlrrlrlrllrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrr : NoBox topBrrlrrlrlrllrrr := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrllrrr]; exact pieceQ070
  · rw [edgeBrrlrrlrlrllrrr]; exact topQrrlrrlrlrllrrrr
def topBrrlrrlrlrllrr : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3000,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllrr : goLeft topBrrlrrlrlrllrr 0 1600 = topBrrlrrlrlrllrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllrr : goRight topBrrlrrlrlrllrr 0 1600 = topBrrlrrlrlrllrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrr : NoBox topBrrlrrlrlrllrr := by
  apply glue _ 0 1600
  · rw [edgeArrlrrlrlrllrr]; exact topQrrlrrlrlrllrrl
  · rw [edgeBrrlrrlrlrllrr]; exact topQrrlrrlrlrllrrr
def topBrrlrrlrlrllr : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,2600,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrllr : goLeft topBrrlrrlrlrllr 5 3000 = pieceB033 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrllr : goRight topBrrlrrlrlrllr 5 3000 = topBrrlrrlrlrllrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllr : NoBox topBrrlrrlrlrllr := by
  apply glue _ 5 3000
  · rw [edgeArrlrrlrlrllr]; exact pieceQ033
  · rw [edgeBrrlrrlrlrllr]; exact topQrrlrrlrlrllrr
def topBrrlrrlrlrll : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrll : goLeft topBrrlrrlrlrll 1 1600 = topBrrlrrlrlrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrll : goRight topBrrlrrlrlrll 1 1600 = topBrrlrrlrlrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrll : NoBox topBrrlrrlrlrll := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrlrll]; exact topQrrlrrlrlrlll
  · rw [edgeBrrlrrlrlrll]; exact topQrrlrrlrlrllr
def topBrrlrrlrlrlrlrrlrrlllrrllrlrr : Box := ⟨fun i => (#[1150,1450,2650,2650,3000,3100,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,2800,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlllrrllrlrr : goLeft topBrrlrrlrlrlrlrrlrrlllrrllrlrr 7 4100 = pieceB086 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlllrrllrlrr : goRight topBrrlrrlrlrlrlrrlrrlllrrllrlrr 7 4100 = pieceB087 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrllrlrr : NoBox topBrrlrrlrlrlrlrrlrrlllrrllrlrr := by
  apply glue _ 7 4100
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrllrlrr]; exact pieceQ086
  · rw [edgeBrrlrrlrlrlrlrrlrrlllrrllrlrr]; exact pieceQ087
def topBrrlrrlrlrlrlrrlrrlllrrllrlr : Box := ⟨fun i => (#[1150,1450,2500,2600,3000,3100,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,2800,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlllrrllrlr : goLeft topBrrlrrlrlrlrlrrlrrlllrrllrlr 2 2650 = pieceB085 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlllrrllrlr : goRight topBrrlrrlrlrlrlrrlrrlllrrllrlr 2 2650 = topBrrlrrlrlrlrlrrlrrlllrrllrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrllrlr : NoBox topBrrlrrlrlrlrlrrlrrlllrrllrlr := by
  apply glue _ 2 2650
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrllrlr]; exact pieceQ085
  · rw [edgeBrrlrrlrlrlrlrrlrrlllrrllrlr]; exact topQrrlrrlrlrlrlrrlrrlllrrllrlrr
def topBrrlrrlrlrlrlrrlrrlllrrllrl : Box := ⟨fun i => (#[1150,1450,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,2800,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlllrrllrl : goLeft topBrrlrrlrlrlrlrrlrrlllrrllrl 5 3100 = pieceB084 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlllrrllrl : goRight topBrrlrrlrlrlrlrrlrrlllrrllrl 5 3100 = topBrrlrrlrlrlrlrrlrrlllrrllrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrllrl : NoBox topBrrlrrlrlrlrlrrlrrlllrrllrl := by
  apply glue _ 5 3100
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrllrl]; exact pieceQ084
  · rw [edgeBrrlrrlrlrlrlrrlrrlllrrllrl]; exact topQrrlrrlrlrlrlrrlrrlllrrllrlr
def topBrrlrrlrlrlrlrrlrrlllrrllr : Box := ⟨fun i => (#[1150,1450,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlllrrllr : goLeft topBrrlrrlrlrlrlrrlrrlllrrllr 3 2800 = topBrrlrrlrlrlrlrrlrrlllrrllrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlllrrllr : goRight topBrrlrrlrlrlrlrrlrrlllrrllr 3 2800 = pieceB088 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrllr : NoBox topBrrlrrlrlrlrlrrlrrlllrrllr := by
  apply glue _ 3 2800
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrllr]; exact topQrrlrrlrlrlrlrrlrrlllrrllrl
  · rw [edgeBrrlrrlrlrlrlrrlrrlllrrllr]; exact pieceQ088
def topBrrlrrlrlrlrlrrlrrlllrrll : Box := ⟨fun i => (#[1150,1300,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlllrrll : goLeft topBrrlrrlrlrlrlrrlrrlllrrll 1 1450 = pieceB083 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlllrrll : goRight topBrrlrrlrlrlrlrrlrrlllrrll 1 1450 = topBrrlrrlrlrlrlrrlrrlllrrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrll : NoBox topBrrlrrlrlrlrlrrlrrlllrrll := by
  apply glue _ 1 1450
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrll]; exact pieceQ083
  · rw [edgeBrrlrrlrlrlrlrrlrrlllrrll]; exact topQrrlrrlrlrlrlrrlrrlllrrllr
def topBrrlrrlrlrlrlrrlrrlllrrl : Box := ⟨fun i => (#[1150,1300,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3200,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlllrrl : goLeft topBrrlrrlrlrlrlrrlrrlllrrl 5 3200 = topBrrlrrlrlrlrlrrlrrlllrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlllrrl : goRight topBrrlrrlrlrlrlrrlrrlllrrl 5 3200 = pieceB089 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrl : NoBox topBrrlrrlrlrlrlrrlrrlllrrl := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrl]; exact topQrrlrrlrlrlrlrrlrrlllrrll
  · rw [edgeBrrlrrlrlrlrlrrlrrlllrrl]; exact pieceQ089
def topBrrlrrlrlrlrlrrlrrlllrr : Box := ⟨fun i => (#[1150,1300,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3400,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlllrr : goLeft topBrrlrrlrlrlrlrrlrrlllrr 4 3200 = topBrrlrrlrlrlrlrrlrrlllrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlllrr : goRight topBrrlrrlrlrlrlrrlrrlllrr 4 3200 = pieceB090 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrr : NoBox topBrrlrrlrlrlrlrrlrrlllrr := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrlrlrrlrrlllrr]; exact topQrrlrrlrlrlrlrrlrrlllrrl
  · rw [edgeBrrlrrlrlrlrlrrlrrlllrr]; exact pieceQ090
def topBrrlrrlrlrlrlrrlrrlllr : Box := ⟨fun i => (#[1150,1300,2500,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3400,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlllr : goLeft topBrrlrrlrlrlrlrrlrrlllr 7 4000 = pieceB082 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlllr : goRight topBrrlrrlrlrlrlrrlrrlllr 7 4000 = topBrrlrrlrlrlrlrrlrrlllrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllr : NoBox topBrrlrrlrlrlrlrrlrrlllr := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlrlrrlrrlllr]; exact pieceQ082
  · rw [edgeBrrlrrlrlrlrlrrlrrlllr]; exact topQrrlrrlrlrlrlrrlrrlllrr
def topBrrlrrlrlrlrlrrlrrlll : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1600,2800,3000,3400,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlll : goLeft topBrrlrrlrlrlrlrrlrrlll 0 1150 = pieceB081 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlll : goRight topBrrlrrlrlrlrlrrlrrlll 0 1150 = topBrrlrrlrlrlrlrrlrrlllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlll : NoBox topBrrlrrlrlrlrlrrlrrlll := by
  apply glue _ 0 1150
  · rw [edgeArrlrrlrlrlrlrrlrrlll]; exact pieceQ081
  · rw [edgeBrrlrrlrlrlrlrrlrrlll]; exact topQrrlrrlrlrlrlrrlrrlllr
def topBrrlrrlrlrlrlrrlrrllr : Box := ⟨fun i => (#[1300,1300,2500,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrllr : goLeft topBrrlrrlrlrlrlrrlrrllr 7 4000 = pieceB091 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrllr : goRight topBrrlrrlrlrlrlrrlrrllr 7 4000 = pieceB092 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrllr : NoBox topBrrlrrlrlrlrlrrlrrllr := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlrlrrlrrllr]; exact pieceQ091
  · rw [edgeBrrlrrlrlrlrlrrlrrllr]; exact pieceQ092
def topBrrlrrlrlrlrlrrlrrll : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrll : goLeft topBrrlrrlrlrlrlrrlrrll 0 1300 = topBrrlrrlrlrlrlrrlrrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrll : goRight topBrrlrrlrlrlrlrrlrrll 0 1300 = topBrrlrrlrlrlrlrrlrrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrll : NoBox topBrrlrrlrlrlrlrrlrrll := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrlrrlrrll]; exact topQrrlrrlrlrlrlrrlrrlll
  · rw [edgeBrrlrrlrlrlrlrrlrrll]; exact topQrrlrrlrlrlrlrrlrrllr
def topBrrlrrlrlrlrlrrlrrlr : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3900,3900,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrlr : goLeft topBrrlrrlrlrlrlrrlrrlr 0 1300 = pieceB093 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrlr : goRight topBrrlrrlrlrlrlrrlrrlr 0 1300 = pieceB094 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlr : NoBox topBrrlrrlrlrlrlrrlrrlr := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrlrrlrrlr]; exact pieceQ093
  · rw [edgeBrrlrrlrlrlrlrrlrrlr]; exact pieceQ094
def topBrrlrrlrlrlrlrrlrrl : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3000,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrl : goLeft topBrrlrrlrlrlrlrrlrrl 6 3900 = topBrrlrrlrlrlrlrrlrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrl : goRight topBrrlrrlrlrlrlrrlrrl 6 3900 = topBrrlrrlrlrlrlrrlrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrl : NoBox topBrrlrrlrlrlrlrrlrrl := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrlrrlrrl]; exact topQrrlrrlrlrlrlrrlrrll
  · rw [edgeBrrlrrlrlrlrlrrlrrl]; exact topQrrlrrlrlrlrlrrlrrlr
def topBrrlrrlrlrlrlrrlrrrlr : Box := ⟨fun i => (#[1300,1300,2500,3000,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3200,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrrlr : goLeft topBrrlrrlrlrlrlrrlrrrlr 6 3900 = pieceB096 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrrlr : goRight topBrrlrrlrlrlrlrrlrrrlr 6 3900 = pieceB097 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrrlr : NoBox topBrrlrrlrlrlrlrrlrrrlr := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrlrrlrrrlr]; exact pieceQ096
  · rw [edgeBrrlrrlrlrlrlrrlrrrlr]; exact pieceQ097
def topBrrlrrlrlrlrlrrlrrrl : Box := ⟨fun i => (#[1000,1300,2500,3000,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3200,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrrl : goLeft topBrrlrrlrlrlrlrrlrrrl 0 1300 = pieceB095 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrrl : goRight topBrrlrrlrlrlrlrrlrrrl 0 1300 = topBrrlrrlrlrlrlrrlrrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrrl : NoBox topBrrlrrlrlrlrlrrlrrrl := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrlrrlrrrl]; exact pieceQ095
  · rw [edgeBrrlrrlrlrlrlrrlrrrl]; exact topQrrlrrlrlrlrlrrlrrrlr
def topBrrlrrlrlrlrlrrlrrr : Box := ⟨fun i => (#[1000,1300,2500,3000,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrrr : goLeft topBrrlrrlrlrlrlrrlrrr 3 3200 = topBrrlrrlrlrlrlrrlrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrrr : goRight topBrrlrrlrlrlrlrrlrrr 3 3200 = pieceB098 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrr : NoBox topBrrlrrlrlrlrlrrlrrr := by
  apply glue _ 3 3200
  · rw [edgeArrlrrlrlrlrlrrlrrr]; exact topQrrlrrlrlrlrlrrlrrrl
  · rw [edgeBrrlrrlrlrlrlrrlrrr]; exact pieceQ098
def topBrrlrrlrlrlrlrrlrr : Box := ⟨fun i => (#[1000,1300,2500,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlrr : goLeft topBrrlrrlrlrlrlrrlrr 3 3000 = topBrrlrrlrlrlrlrrlrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlrr : goRight topBrrlrrlrlrlrlrrlrr 3 3000 = topBrrlrrlrlrlrlrrlrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrr : NoBox topBrrlrrlrlrlrlrrlrr := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlrlrrlrr]; exact topQrrlrrlrlrlrlrrlrrl
  · rw [edgeBrrlrrlrlrlrlrrlrr]; exact topQrrlrrlrlrlrlrrlrrr
def topBrrlrrlrlrlrlrrlr : Box := ⟨fun i => (#[1000,1300,2200,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrlr : goLeft topBrrlrrlrlrlrlrrlr 2 2500 = pieceB080 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrlr : goRight topBrrlrrlrlrlrlrrlr 2 2500 = topBrrlrrlrlrlrlrrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlr : NoBox topBrrlrrlrlrlrlrrlr := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlrlrrlr]; exact pieceQ080
  · rw [edgeBrrlrrlrlrlrlrrlr]; exact topQrrlrrlrlrlrlrrlrr
def topBrrlrrlrlrlrlrrl : Box := ⟨fun i => (#[1000,1300,2200,2600,2600,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrrl : goLeft topBrrlrrlrlrlrlrrl 4 3000 = pieceB079 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrrl : goRight topBrrlrrlrlrlrlrrl 4 3000 = topBrrlrrlrlrlrlrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrl : NoBox topBrrlrrlrlrlrlrrl := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrlrlrrl]; exact pieceQ079
  · rw [edgeBrrlrrlrlrlrlrrl]; exact topQrrlrrlrlrlrlrrlr
def topBrrlrrlrlrlrlrr : Box := ⟨fun i => (#[1000,1300,2200,2600,2600,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlrr : goLeft topBrrlrrlrlrlrlrr 6 4000 = topBrrlrrlrlrlrlrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlrr : goRight topBrrlrrlrlrlrlrr 6 4000 = pieceB099 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrr : NoBox topBrrlrrlrlrlrlrr := by
  apply glue _ 6 4000
  · rw [edgeArrlrrlrlrlrlrr]; exact topQrrlrrlrlrlrlrrl
  · rw [edgeBrrlrrlrlrlrlrr]; exact pieceQ099
def topBrrlrrlrlrlrlr : Box := ⟨fun i => (#[1000,1300,2200,2600,2600,2600,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrlr : goLeft topBrrlrrlrlrlrlr 5 3000 = pieceB078 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrlr : goRight topBrrlrrlrlrlrlr 5 3000 = topBrrlrrlrlrlrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlr : NoBox topBrrlrrlrlrlrlr := by
  apply glue _ 5 3000
  · rw [edgeArrlrrlrlrlrlr]; exact pieceQ078
  · rw [edgeBrrlrrlrlrlrlr]; exact topQrrlrrlrlrlrlrr
def topBrrlrrlrlrlrl : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1600,2800,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrl : goLeft topBrrlrrlrlrlrl 1 1300 = pieceB077 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrl : goRight topBrrlrrlrlrlrl 1 1300 = topBrrlrrlrlrlrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrl : NoBox topBrrlrrlrlrlrl := by
  apply glue _ 1 1300
  · rw [edgeArrlrrlrlrlrl]; exact pieceQ077
  · rw [edgeBrrlrrlrlrlrl]; exact topQrrlrrlrlrlrlr
def topBrrlrrlrlrlrrrllrll : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3400,3400,4000,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrll : goLeft topBrrlrrlrlrlrrrllrll 5 3200 = pieceB102 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrll : goRight topBrrlrrlrlrlrrrllrll 5 3200 = pieceB103 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrll : NoBox topBrrlrrlrlrlrrrllrll := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrrrllrll]; exact pieceQ102
  · rw [edgeBrrlrrlrlrlrrrllrll]; exact pieceQ103
def topBrrlrrlrlrlrrrllrlrlll : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2500,3200,3400,3400,3900,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrlrlll : goLeft topBrrlrrlrlrlrrrllrlrlll 1 1900 = pieceB104 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrlrlll : goRight topBrrlrrlrlrlrrrllrlrlll 1 1900 = pieceB105 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrlrlll : NoBox topBrrlrrlrlrlrrrllrlrlll := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrlrrrllrlrlll]; exact pieceQ104
  · rw [edgeBrrlrrlrlrlrrrllrlrlll]; exact pieceQ105
def topBrrlrrlrlrlrrrllrlrll : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2500,3200,3400,3400,4000,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrlrll : goLeft topBrrlrrlrlrlrrrllrlrll 6 3900 = topBrrlrrlrlrlrrrllrlrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrlrll : goRight topBrrlrrlrlrlrrrllrlrll 6 3900 = pieceB106 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrlrll : NoBox topBrrlrrlrlrlrrrllrlrll := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrrrllrlrll]; exact topQrrlrrlrlrlrrrllrlrlll
  · rw [edgeBrrlrrlrlrlrrrllrlrll]; exact pieceQ106
def topBrrlrrlrlrlrrrllrlrl : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3200,3400,3400,4000,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrlrl : goLeft topBrrlrrlrlrlrrrllrlrl 2 2500 = topBrrlrrlrlrlrrrllrlrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrlrl : goRight topBrrlrrlrlrlrrrllrlrl 2 2500 = pieceB107 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrlrl : NoBox topBrrlrrlrlrlrrrllrlrl := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlrrrllrlrl]; exact topQrrlrrlrlrlrrrllrlrll
  · rw [edgeBrrlrrlrlrlrrrllrlrl]; exact pieceQ107
def topBrrlrrlrlrlrrrllrlr : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,4000,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrlr : goLeft topBrrlrrlrlrlrrrllrlr 3 3200 = topBrrlrrlrlrlrrrllrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrlr : goRight topBrrlrrlrlrlrrrllrlr 3 3200 = pieceB108 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrlr : NoBox topBrrlrrlrlrlrrrllrlr := by
  apply glue _ 3 3200
  · rw [edgeArrlrrlrlrlrrrllrlr]; exact topQrrlrrlrlrlrrrllrlrl
  · rw [edgeBrrlrrlrlrlrrrllrlr]; exact pieceQ108
def topBrrlrrlrlrlrrrllrl : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,4000,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrl : goLeft topBrrlrrlrlrlrrrllrl 3 3000 = topBrrlrrlrlrlrrrllrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrl : goRight topBrrlrrlrlrlrrrllrl 3 3000 = topBrrlrrlrlrlrrrllrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrl : NoBox topBrrlrrlrlrlrrrllrl := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlrrrllrl]; exact topQrrlrrlrlrlrrrllrll
  · rw [edgeBrrlrrlrlrlrrrllrl]; exact topQrrlrrlrlrlrrrllrlr
def topBrrlrrlrlrlrrrllrrllrlllll : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1750,2800,3000,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrllrlllll : goLeft topBrrlrrlrlrlrrrllrrllrlllll 3 2800 = pieceB110 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrllrlllll : goRight topBrrlrrlrlrlrrrllrrllrlllll 3 2800 = pieceB111 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrlllll : NoBox topBrrlrrlrlrlrrrllrrllrlllll := by
  apply glue _ 3 2800
  · rw [edgeArrlrrlrlrlrrrllrrllrlllll]; exact pieceQ110
  · rw [edgeBrrlrrlrlrlrrrllrrllrlllll]; exact pieceQ111
def topBrrlrrlrlrlrrrllrrllrllll : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1900,2800,3000,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrllrllll : goLeft topBrrlrrlrlrlrrrllrrllrllll 1 1750 = topBrrlrrlrlrlrrrllrrllrlllll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrllrllll : goRight topBrrlrrlrlrlrrrllrrllrllll 1 1750 = pieceB112 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrllll : NoBox topBrrlrrlrlrlrrrllrrllrllll := by
  apply glue _ 1 1750
  · rw [edgeArrlrrlrlrlrrrllrrllrllll]; exact topQrrlrrlrlrlrrrllrrllrlllll
  · rw [edgeBrrlrrlrlrlrrrllrrllrllll]; exact pieceQ112
def topBrrlrrlrlrlrrrllrrllrlll : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3000,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrllrlll : goLeft topBrrlrrlrlrlrrrllrrllrlll 0 1300 = topBrrlrrlrlrlrrrllrrllrllll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrllrlll : goRight topBrrlrrlrlrlrrrllrrllrlll 0 1300 = pieceB113 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrlll : NoBox topBrrlrrlrlrlrrrllrrllrlll := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrrrllrrllrlll]; exact topQrrlrrlrlrlrrrllrrllrllll
  · rw [edgeBrrlrrlrlrlrrrllrrllrlll]; exact pieceQ113
def topBrrlrrlrlrlrrrllrrllrll : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3000,3200,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrllrll : goLeft topBrrlrrlrlrlrrrllrrllrll 5 3200 = topBrrlrrlrlrlrrrllrrllrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrllrll : goRight topBrrlrrlrlrlrrrllrrllrll 5 3200 = pieceB114 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrll : NoBox topBrrlrrlrlrlrrrllrrllrll := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrrrllrrllrll]; exact topQrrlrrlrlrlrrrllrrllrlll
  · rw [edgeBrrlrrlrlrlrrrllrrllrll]; exact pieceQ114
def topBrrlrrlrlrlrrrllrrllrl : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3200,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrllrl : goLeft topBrrlrrlrlrlrrrllrrllrl 1 1900 = topBrrlrrlrlrlrrrllrrllrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrllrl : goRight topBrrlrrlrlrlrrrllrrllrl 1 1900 = pieceB115 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrl : NoBox topBrrlrrlrlrlrrrllrrllrl := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrlrrrllrrllrl]; exact topQrrlrrlrlrlrrrllrrllrll
  · rw [edgeBrrlrrlrlrlrrrllrrllrl]; exact pieceQ115
def topBrrlrrlrlrlrrrllrrllr : Box := ⟨fun i => (#[1000,1600,2500,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3200,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrllr : goLeft topBrrlrrlrlrlrrrllrrllr 6 3900 = topBrrlrrlrlrlrrrllrrllrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrllr : goRight topBrrlrrlrlrlrrrllrrllr 6 3900 = pieceB116 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllr : NoBox topBrrlrrlrlrlrrrllrrllr := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrrrllrrllr]; exact topQrrlrrlrlrlrrrllrrllrl
  · rw [edgeBrrlrrlrlrlrrrllrrllr]; exact pieceQ116
def topBrrlrrlrlrlrrrllrrll : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3200,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrll : goLeft topBrrlrrlrlrlrrrllrrll 2 2500 = pieceB109 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrll : goRight topBrrlrrlrlrlrrrllrrll 2 2500 = topBrrlrrlrlrlrrrllrrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrll : NoBox topBrrlrrlrlrlrrrllrrll := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlrrrllrrll]; exact pieceQ109
  · rw [edgeBrrlrrlrlrlrrrllrrll]; exact topQrrlrrlrlrlrrrllrrllr
def topBrrlrrlrlrlrrrllrrl : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3000,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrl : goLeft topBrrlrrlrlrlrrrllrrl 4 3200 = topBrrlrrlrlrlrrrllrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrl : goRight topBrrlrrlrlrlrrrllrrl 4 3200 = pieceB117 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrl : NoBox topBrrlrrlrlrlrrrllrrl := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrlrrrllrrl]; exact topQrrlrrlrlrlrrrllrrll
  · rw [edgeBrrlrrlrlrlrrrllrrl]; exact pieceQ117
def topBrrlrrlrlrlrrrllrrrlrlllllllrrrr : Box := ⟨fun i => (#[1150,1600,2500,3000,3100,3150,3800,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1750,2650,3200,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrlllllllrrrr : goLeft topBrrlrrlrlrlrrrllrrrlrlllllllrrrr 3 3100 = pieceB123 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrlllllllrrrr : goRight topBrrlrrlrlrlrrrllrrrlrlllllllrrrr 3 3100 = pieceB124 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllllrrrr : NoBox topBrrlrrlrlrlrrrllrrrlrlllllllrrrr := by
  apply glue _ 3 3100
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllllrrrr]; exact pieceQ123
  · rw [edgeBrrlrrlrlrlrrrllrrrlrlllllllrrrr]; exact pieceQ124
def topBrrlrrlrlrlrrrllrrrlrlllllllrrr : Box := ⟨fun i => (#[1150,1600,2500,3000,3100,3100,3800,4100,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1750,2650,3200,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrlllllllrrr : goLeft topBrrlrrlrlrlrrrllrrrlrlllllllrrr 5 3150 = pieceB122 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrlllllllrrr : goRight topBrrlrrlrlrlrrrllrrrlrlllllllrrr 5 3150 = topBrrlrrlrlrlrrrllrrrlrlllllllrrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllllrrr : NoBox topBrrlrrlrlrlrrrllrrrlrlllllllrrr := by
  apply glue _ 5 3150
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllllrrr]; exact pieceQ122
  · rw [edgeBrrlrrlrlrlrrrllrrrlrlllllllrrr]; exact topQrrlrrlrlrlrrrllrrrlrlllllllrrrr
def topBrrlrrlrlrlrrrllrrrlrlllllllrr : Box := ⟨fun i => (#[1150,1600,2500,3000,3100,3100,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1750,2650,3200,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrlllllllrr : goLeft topBrrlrrlrlrlrrrllrrrlrlllllllrr 7 4100 = pieceB121 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrlllllllrr : goRight topBrrlrrlrlrlrrrllrrrlrlllllllrr 7 4100 = topBrrlrrlrlrlrrrllrrrlrlllllllrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllllrr : NoBox topBrrlrrlrlrlrrrllrrrlrlllllllrr := by
  apply glue _ 7 4100
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllllrr]; exact pieceQ121
  · rw [edgeBrrlrrlrlrlrrrllrrrlrlllllllrr]; exact topQrrlrrlrlrlrrrllrrrlrlllllllrrr
def topBrrlrrlrlrlrrrllrrrlrlllllllr : Box := ⟨fun i => (#[1150,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1750,2650,3200,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrlllllllr : goLeft topBrrlrrlrlrlrrrllrrrlrlllllllr 4 3100 = pieceB120 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrlllllllr : goRight topBrrlrrlrlrlrrrllrrrlrlllllllr 4 3100 = topBrrlrrlrlrlrrrllrrrlrlllllllrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllllr : NoBox topBrrlrrlrlrlrrrllrrrlrlllllllr := by
  apply glue _ 4 3100
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllllr]; exact pieceQ120
  · rw [edgeBrrlrrlrlrlrrrllrrrlrlllllllr]; exact topQrrlrrlrlrlrrrllrrrlrlllllllrr
def topBrrlrrlrlrlrrrllrrrlrlllllll : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1750,2650,3200,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrlllllll : goLeft topBrrlrrlrlrlrrrllrrrlrlllllll 0 1150 = pieceB119 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrlllllll : goRight topBrrlrrlrlrlrrrllrrrlrlllllll 0 1150 = topBrrlrrlrlrlrrrllrrrlrlllllllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllll : NoBox topBrrlrrlrlrlrrrllrrrlrlllllll := by
  apply glue _ 0 1150
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllll]; exact pieceQ119
  · rw [edgeBrrlrrlrlrlrrrllrrrlrlllllll]; exact topQrrlrrlrlrlrrrllrrrlrlllllllr
def topBrrlrrlrlrlrrrllrrrlrllllll : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1900,2650,3200,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrllllll : goLeft topBrrlrrlrlrlrrrllrrrlrllllll 1 1750 = topBrrlrrlrlrlrrrllrrrlrlllllll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrllllll : goRight topBrrlrrlrlrlrrrllrrrlrllllll 1 1750 = pieceB125 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrllllll : NoBox topBrrlrrlrlrlrrrllrrrlrllllll := by
  apply glue _ 1 1750
  · rw [edgeArrlrrlrlrlrrrllrrrlrllllll]; exact topQrrlrrlrlrlrrrllrrrlrlllllll
  · rw [edgeBrrlrrlrlrlrrrllrrrlrllllll]; exact pieceQ125
def topBrrlrrlrlrlrrrllrrrlrlllll : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1900,2800,3200,3200,3200,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrlllll : goLeft topBrrlrrlrlrlrrrllrrrlrlllll 2 2650 = topBrrlrrlrlrlrrrllrrrlrllllll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrlllll : goRight topBrrlrrlrlrlrrrllrrrlrlllll 2 2650 = pieceB126 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllll : NoBox topBrrlrrlrlrlrrrllrrrlrlllll := by
  apply glue _ 2 2650
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllll]; exact topQrrlrrlrlrlrrrllrrrlrllllll
  · rw [edgeBrrlrrlrlrlrrrllrrrlrlllll]; exact pieceQ126
def topBrrlrrlrlrlrrrllrrrlrllll : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1300,1900,2800,3200,3200,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrllll : goLeft topBrrlrrlrlrlrrrllrrrlrllll 5 3200 = topBrrlrrlrlrlrrrllrrrlrlllll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrllll : goRight topBrrlrrlrlrlrrrllrrrlrllll 5 3200 = pieceB127 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrllll : NoBox topBrrlrrlrlrlrrrllrrrlrllll := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrrrllrrrlrllll]; exact topQrrlrrlrlrlrrrllrrrlrlllll
  · rw [edgeBrrlrrlrlrlrrrllrrrlrllll]; exact pieceQ127
def topBrrlrrlrlrlrrrllrrrlrlllr : Box := ⟨fun i => (#[1300,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3200,3200,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrlllr : goLeft topBrrlrrlrlrlrrrllrrrlrlllr 5 3200 = pieceB128 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrlllr : goRight topBrrlrrlrlrlrrrllrrrlrlllr 5 3200 = pieceB129 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllr : NoBox topBrrlrrlrlrlrrrllrrrlrlllr := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllr]; exact pieceQ128
  · rw [edgeBrrlrrlrlrlrrrllrrrlrlllr]; exact pieceQ129
def topBrrlrrlrlrlrrrllrrrlrlll : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3200,3200,3400,3900,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrlll : goLeft topBrrlrrlrlrlrrrllrrrlrlll 0 1300 = topBrrlrrlrlrlrrrllrrrlrllll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrlll : goRight topBrrlrrlrlrlrrrllrrrlrlll 0 1300 = topBrrlrrlrlrlrrrllrrrlrlllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlll : NoBox topBrrlrrlrlrlrrrllrrrlrlll := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrrrllrrrlrlll]; exact topQrrlrrlrlrlrrrllrrrlrllll
  · rw [edgeBrrlrrlrlrlrrrllrrrlrlll]; exact topQrrlrrlrlrlrrrllrrrlrlllr
def topBrrlrrlrlrlrrrllrrrlrll : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,1900,2800,3200,3200,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrll : goLeft topBrrlrrlrlrlrrrllrrrlrll 6 3900 = topBrrlrrlrlrlrrrllrrrlrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrll : goRight topBrrlrrlrlrlrrrllrrrlrll 6 3900 = pieceB130 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrll : NoBox topBrrlrrlrlrlrrrllrrrlrll := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrrrllrrrlrll]; exact topQrrlrrlrlrlrrrllrrrlrlll
  · rw [edgeBrrlrrlrlrlrrrllrrrlrll]; exact pieceQ130
def topBrrlrrlrlrlrrrllrrrlrl : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3200,3200,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlrl : goLeft topBrrlrrlrlrlrrrllrrrlrl 1 1900 = topBrrlrrlrlrlrrrllrrrlrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlrl : goRight topBrrlrrlrlrlrrrllrrrlrl 1 1900 = pieceB131 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrl : NoBox topBrrlrrlrlrlrrrllrrrlrl := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrlrrrllrrrlrl]; exact topQrrlrrlrlrlrrrllrrrlrll
  · rw [edgeBrrlrrlrlrlrrrllrrrlrl]; exact pieceQ131
def topBrrlrrlrlrlrrrllrrrlr : Box := ⟨fun i => (#[1000,1600,2500,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3200,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrlr : goLeft topBrrlrrlrlrlrrrllrrrlr 4 3200 = topBrrlrrlrlrlrrrllrrrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrlr : goRight topBrrlrrlrlrlrrrllrrrlr 4 3200 = pieceB132 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlr : NoBox topBrrlrrlrlrlrrrllrrrlr := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrlrrrllrrrlr]; exact topQrrlrrlrlrlrrrllrrrlrl
  · rw [edgeBrrlrrlrlrlrrrllrrrlr]; exact pieceQ132
def topBrrlrrlrlrlrrrllrrrl : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3200,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrrl : goLeft topBrrlrrlrlrlrrrllrrrl 2 2500 = pieceB118 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrrl : goRight topBrrlrrlrlrlrrrllrrrl 2 2500 = topBrrlrrlrlrlrrrllrrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrl : NoBox topBrrlrrlrlrlrrrllrrrl := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlrrrllrrrl]; exact pieceQ118
  · rw [edgeBrrlrrlrlrlrrrllrrrl]; exact topQrrlrrlrlrlrrrllrrrlr
def topBrrlrrlrlrlrrrllrrr : Box := ⟨fun i => (#[1000,1600,2200,3000,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrrr : goLeft topBrrlrrlrlrlrrrllrrr 3 3200 = topBrrlrrlrlrlrrrllrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrrr : goRight topBrrlrrlrlrlrrrllrrr 3 3200 = pieceB133 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrr : NoBox topBrrlrrlrlrlrrrllrrr := by
  apply glue _ 3 3200
  · rw [edgeArrlrrlrlrlrrrllrrr]; exact topQrrlrrlrlrlrrrllrrrl
  · rw [edgeBrrlrrlrlrlrrrllrrr]; exact pieceQ133
def topBrrlrrlrlrlrrrllrr : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3000,3800,4000,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllrr : goLeft topBrrlrrlrlrlrrrllrr 3 3000 = topBrrlrrlrlrlrrrllrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllrr : goRight topBrrlrrlrlrlrrrllrr 3 3000 = topBrrlrrlrlrlrrrllrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrr : NoBox topBrrlrrlrlrlrrrllrr := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlrrrllrr]; exact topQrrlrrlrlrlrrrllrrl
  · rw [edgeBrrlrrlrlrlrrrllrr]; exact topQrrlrrlrlrlrrrllrrr
def topBrrlrrlrlrlrrrllr : Box := ⟨fun i => (#[1000,1600,2200,2600,3000,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrllr : goLeft topBrrlrrlrlrlrrrllr 7 4000 = topBrrlrrlrlrlrrrllrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrllr : goRight topBrrlrrlrlrlrrrllr 7 4000 = topBrrlrrlrlrlrrrllrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllr : NoBox topBrrlrrlrlrlrrrllr := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlrrrllr]; exact topQrrlrrlrlrlrrrllrl
  · rw [edgeBrrlrrlrlrlrrrllr]; exact topQrrlrrlrlrlrrrllrr
def topBrrlrrlrlrlrrrll : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,4000,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrll : goLeft topBrrlrrlrlrlrrrll 4 3000 = pieceB101 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrll : goRight topBrrlrrlrlrlrrrll 4 3000 = topBrrlrrlrlrlrrrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrll : NoBox topBrrlrrlrlrlrrrll := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrlrrrll]; exact pieceQ101
  · rw [edgeBrrlrrlrlrlrrrll]; exact topQrrlrrlrlrlrrrllr
def topBrrlrrlrlrlrrrl : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,2800,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrrl : goLeft topBrrlrrlrlrlrrrl 6 4000 = topBrrlrrlrlrlrrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrrl : goRight topBrrlrrlrlrlrrrl 6 4000 = pieceB134 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrl : NoBox topBrrlrrlrlrlrrrl := by
  apply glue _ 6 4000
  · rw [edgeArrlrrlrlrlrrrl]; exact topQrrlrrlrlrlrrrll
  · rw [edgeBrrlrrlrlrlrrrl]; exact pieceQ134
def topBrrlrrlrlrlrrr : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3000,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrrr : goLeft topBrrlrrlrlrlrrr 0 1600 = topBrrlrrlrlrlrrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrrr : goRight topBrrlrrlrlrlrrr 0 1600 = pieceB135 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrr : NoBox topBrrlrrlrlrlrrr := by
  apply glue _ 0 1600
  · rw [edgeArrlrrlrlrlrrr]; exact topQrrlrrlrlrlrrrl
  · rw [edgeBrrlrrlrlrlrrr]; exact pieceQ135
def topBrrlrrlrlrlrr : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,2600,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlrr : goLeft topBrrlrrlrlrlrr 5 3000 = pieceB100 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlrr : goRight topBrrlrrlrlrlrr 5 3000 = topBrrlrrlrlrlrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrr : NoBox topBrrlrrlrlrlrr := by
  apply glue _ 5 3000
  · rw [edgeArrlrrlrlrlrr]; exact pieceQ100
  · rw [edgeBrrlrrlrlrlrr]; exact topQrrlrrlrlrlrrr
def topBrrlrrlrlrlr : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrlr : goLeft topBrrlrrlrlrlr 1 1600 = topBrrlrrlrlrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrlr : goRight topBrrlrrlrlrlr 1 1600 = topBrrlrrlrlrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlr : NoBox topBrrlrrlrlrlr := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrlrlr]; exact topQrrlrrlrlrlrl
  · rw [edgeBrrlrrlrlrlr]; exact topQrrlrrlrlrlrr
def topBrrlrrlrlrl : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrl : goLeft topBrrlrrlrlrl 6 3800 = topBrrlrrlrlrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrl : goRight topBrrlrrlrlrl 6 3800 = topBrrlrrlrlrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrl : NoBox topBrrlrrlrlrl := by
  apply glue _ 6 3800
  · rw [edgeArrlrrlrlrl]; exact topQrrlrrlrlrll
  · rw [edgeBrrlrrlrlrl]; exact topQrrlrrlrlrlr
def topBrrlrrlrlrrr : Box := ⟨fun i => (#[1000,1000,2800,2800,2800,2800,3800,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrrr : goLeft topBrrlrrlrlrrr 1 1600 = pieceB137 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrrr : goRight topBrrlrrlrlrrr 1 1600 = pieceB138 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrrr : NoBox topBrrlrrlrlrrr := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrlrrr]; exact pieceQ137
  · rw [edgeBrrlrrlrlrrr]; exact pieceQ138
def topBrrlrrlrlrr : Box := ⟨fun i => (#[1000,1000,2800,2800,2800,2800,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlrr : goLeft topBrrlrrlrlrr 6 3800 = pieceB136 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlrr : goRight topBrrlrrlrlrr 6 3800 = topBrrlrrlrlrrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrr : NoBox topBrrlrrlrlrr := by
  apply glue _ 6 3800
  · rw [edgeArrlrrlrlrr]; exact pieceQ136
  · rw [edgeBrrlrrlrlrr]; exact topQrrlrrlrlrrr
def topBrrlrrlrlr : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrlr : goLeft topBrrlrrlrlr 2 2800 = topBrrlrrlrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrlr : goRight topBrrlrrlrlr 2 2800 = topBrrlrrlrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlr : NoBox topBrrlrrlrlr := by
  apply glue _ 2 2800
  · rw [edgeArrlrrlrlr]; exact topQrrlrrlrlrl
  · rw [edgeBrrlrrlrlr]; exact topQrrlrrlrlrr
def topBrrlrrlrl : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3400,3400,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrl : goLeft topBrrlrrlrl 7 3800 = pieceB014 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrl : goRight topBrrlrrlrl 7 3800 = topBrrlrrlrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrl : NoBox topBrrlrrlrl := by
  apply glue _ 7 3800
  · rw [edgeArrlrrlrl]; exact pieceQ014
  · rw [edgeBrrlrrlrl]; exact topQrrlrrlrlr
def topBrrlrrlrrlllrllr : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3400,3400,3800,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,3200,3200,3200,3600,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlllrllr : goLeft topBrrlrrlrrlllrllr 2 2700 = pieceB141 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlllrllr : goRight topBrrlrrlrrlllrllr 2 2700 = pieceB142 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlllrllr : NoBox topBrrlrrlrrlllrllr := by
  apply glue _ 2 2700
  · rw [edgeArrlrrlrrlllrllr]; exact pieceQ141
  · rw [edgeBrrlrrlrrlllrllr]; exact pieceQ142
def topBrrlrrlrrlllrll : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[1600,2200,3200,3200,3200,3600,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlllrll : goLeft topBrrlrrlrrlllrll 7 3800 = pieceB140 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlllrll : goRight topBrrlrrlrrlllrll 7 3800 = topBrrlrrlrrlllrllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlllrll : NoBox topBrrlrrlrrlllrll := by
  apply glue _ 7 3800
  · rw [edgeArrlrrlrrlllrll]; exact pieceQ140
  · rw [edgeBrrlrrlrrlllrll]; exact topQrrlrrlrrlllrllr
def topBrrlrrlrrlllrl : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3200,3200,3200,3600,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlllrl : goLeft topBrrlrrlrrlllrl 0 1600 = topBrrlrrlrrlllrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlllrl : goRight topBrrlrrlrrlllrl 0 1600 = pieceB143 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlllrl : NoBox topBrrlrrlrrlllrl := by
  apply glue _ 0 1600
  · rw [edgeArrlrrlrrlllrl]; exact topQrrlrrlrrlllrll
  · rw [edgeBrrlrrlrrlllrl]; exact pieceQ143
def topBrrlrrlrrlllr : Box := ⟨fun i => (#[1000,1600,2200,2600,2600,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3200,3200,3200,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlllr : goLeft topBrrlrrlrrlllr 5 3600 = topBrrlrrlrrlllrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlllr : goRight topBrrlrrlrrlllr 5 3600 = pieceB144 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlllr : NoBox topBrrlrrlrrlllr := by
  apply glue _ 5 3600
  · rw [edgeArrlrrlrrlllr]; exact topQrrlrrlrrlllrl
  · rw [edgeBrrlrrlrrlllr]; exact pieceQ144
def topBrrlrrlrrlll : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3200,3200,3200,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlll : goLeft topBrrlrrlrrlll 1 1600 = pieceB139 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlll : goRight topBrrlrrlrrlll 1 1600 = topBrrlrrlrrlllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlll : NoBox topBrrlrrlrrlll := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrrlll]; exact pieceQ139
  · rw [edgeBrrlrrlrrlll]; exact topQrrlrrlrrlllr
def topBrrlrrlrrll : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3200,3200,3200,3800,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrll : goLeft topBrrlrrlrrll 6 3800 = topBrrlrrlrrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrll : goRight topBrrlrrlrrll 6 3800 = pieceB145 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrll : NoBox topBrrlrrlrrll := by
  apply glue _ 6 3800
  · rw [edgeArrlrrlrrll]; exact topQrrlrrlrrlll
  · rw [edgeBrrlrrlrrll]; exact pieceQ145
def topBrrlrrlrrlrlllr : Box := ⟨fun i => (#[1000,1600,2200,2600,3200,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3500,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlrlllr : goLeft topBrrlrrlrrlrlllr 5 3600 = pieceB147 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlrlllr : goRight topBrrlrrlrrlrlllr 5 3600 = pieceB148 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlrlllr : NoBox topBrrlrrlrrlrlllr := by
  apply glue _ 5 3600
  · rw [edgeArrlrrlrrlrlllr]; exact pieceQ147
  · rw [edgeBrrlrrlrrlrlllr]; exact pieceQ148
def topBrrlrrlrrlrlll : Box := ⟨fun i => (#[1000,1000,2200,2600,3200,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3500,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlrlll : goLeft topBrrlrrlrrlrlll 1 1600 = pieceB146 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlrlll : goRight topBrrlrrlrrlrlll 1 1600 = topBrrlrrlrrlrlllr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlrlll : NoBox topBrrlrrlrrlrlll := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrrlrlll]; exact pieceQ146
  · rw [edgeBrrlrrlrrlrlll]; exact topQrrlrrlrrlrlllr
def topBrrlrrlrrlrll : Box := ⟨fun i => (#[1000,1000,2200,2600,3200,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,2800,3400,3800,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlrll : goLeft topBrrlrrlrrlrll 4 3500 = topBrrlrrlrrlrlll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlrll : goRight topBrrlrrlrrlrll 4 3500 = pieceB149 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlrll : NoBox topBrrlrrlrrlrll := by
  apply glue _ 4 3500
  · rw [edgeArrlrrlrrlrll]; exact topQrrlrrlrrlrlll
  · rw [edgeBrrlrrlrrlrll]; exact pieceQ149
def topBrrlrrlrrlrl : Box := ⟨fun i => (#[1000,1000,2200,2600,3200,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3800,3800,3800,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlrl : goLeft topBrrlrrlrrlrl 2 2800 = topBrrlrrlrrlrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlrl : goRight topBrrlrrlrrlrl 2 2800 = pieceB150 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlrl : NoBox topBrrlrrlrrlrl := by
  apply glue _ 2 2800
  · rw [edgeArrlrrlrrlrl]; exact topQrrlrrlrrlrll
  · rw [edgeBrrlrrlrrlrl]; exact pieceQ150
def topBrrlrrlrrlr : Box := ⟨fun i => (#[1000,1000,2200,2600,3200,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3800,3800,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrlr : goLeft topBrrlrrlrrlr 6 3800 = topBrrlrrlrrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrlr : goRight topBrrlrrlrrlr 6 3800 = pieceB151 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlr : NoBox topBrrlrrlrrlr := by
  apply glue _ 6 3800
  · rw [edgeArrlrrlrrlr]; exact topQrrlrrlrrlrl
  · rw [edgeBrrlrrlrrlr]; exact pieceQ151
def topBrrlrrlrrl : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,3800,3800,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrrl : goLeft topBrrlrrlrrl 4 3200 = topBrrlrrlrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrrl : goRight topBrrlrrlrrl 4 3200 = topBrrlrrlrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrl : NoBox topBrrlrrlrrl := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrrl]; exact topQrrlrrlrrll
  · rw [edgeBrrlrrlrrl]; exact topQrrlrrlrrlr
def topBrrlrrlrr : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,3400,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlrr : goLeft topBrrlrrlrr 5 3800 = topBrrlrrlrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlrr : goRight topBrrlrrlrr 5 3800 = pieceB152 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrr : NoBox topBrrlrrlrr := by
  apply glue _ 5 3800
  · rw [edgeArrlrrlrr]; exact topQrrlrrlrrl
  · rw [edgeBrrlrrlrr]; exact pieceQ152
def topBrrlrrlr : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,3400,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrlr : goLeft topBrrlrrlr 5 3400 = topBrrlrrlrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrlr : goRight topBrrlrrlr 5 3400 = topBrrlrrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlr : NoBox topBrrlrrlr := by
  apply glue _ 5 3400
  · rw [edgeArrlrrlr]; exact topQrrlrrlrl
  · rw [edgeBrrlrrlr]; exact topQrrlrrlrr
def topBrrlrrl : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,2600,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[2200,2200,3400,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrrl : goLeft topBrrlrrl 6 3400 = pieceB013 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrrl : goRight topBrrlrrl 6 3400 = topBrrlrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrl : NoBox topBrrlrrl := by
  apply glue _ 6 3400
  · rw [edgeArrlrrl]; exact pieceQ013
  · rw [edgeBrrlrrl]; exact topQrrlrrlr
def topBrrlrr : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,2600,3400,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[3400,3400,3400,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlrr : goLeft topBrrlrr 1 2200 = topBrrlrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlrr : goRight topBrrlrr 1 2200 = pieceB153 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrr : NoBox topBrrlrr := by
  apply glue _ 1 2200
  · rw [edgeArrlrr]; exact topQrrlrrl
  · rw [edgeBrrlrr]; exact pieceQ153
def topBrrlr : Box := ⟨fun i => (#[1000,1000,2200,2600,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[3400,3400,3400,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrlr : goLeft topBrrlr 7 3400 = pieceB012 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrlr : goRight topBrrlr 7 3400 = topBrrlrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlr : NoBox topBrrlr := by
  apply glue _ 7 3400
  · rw [edgeArrlr]; exact pieceQ012
  · rw [edgeBrrlr]; exact topQrrlrr
def topBrrl : Box := ⟨fun i => (#[1000,1000,1000,2600,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[3400,3400,3400,3400,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArrl : goLeft topBrrl 2 2200 = topBrrll := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrrl : goRight topBrrl 2 2200 = topBrrlr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrl : NoBox topBrrl := by
  apply glue _ 2 2200
  · rw [edgeArrl]; exact topQrrll
  · rw [edgeBrrl]; exact topQrrlr
def topBrr : Box := ⟨fun i => (#[1000,1000,1000,2600,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeArr : goLeft topBrr 3 3400 = topBrrl := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBrr : goRight topBrr 3 3400 = pieceB154 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrr : NoBox topBrr := by
  apply glue _ 3 3400
  · rw [edgeArr]; exact topQrrl
  · rw [edgeBrr]; exact pieceQ154
def topBr : Box := ⟨fun i => (#[1000,1000,1000,1000,2600,2600,2600,2600,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0,fun i => (#[4216,4216,4216,4216,4216,4216,4216,4216,5013,5013,5013,5013,5013,5013])[i.val]?.getD 0⟩
theorem edgeAr : goLeft topBr 3 2600 = pieceB001 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeBr : goRight topBr 3 2600 = topBrr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQr : NoBox topBr := by
  apply glue _ 3 2600
  · rw [edgeAr]; exact pieceQ001
  · rw [edgeBr]; exact topQrr
def topB : Box := initialBox6
theorem edgeA : goLeft topB 4 2600 = pieceB000 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeB : goRight topB 4 2600 = topBr := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQ : NoBox topB := by
  apply glue _ 4 2600
  · rw [edgeA]; exact pieceQ000
  · rw [edgeB]; exact topQr
theorem no_sorted_case6 (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1≤r i) (hm : Monotone r) (hb : initialBox6.Holds r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j → 4≤A023393AngleTick6.D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤A023393AngleTick6.D (r i) (r j) (-Real.cos (θ j-θ i))) : False :=
  sorted_from_closed topQ r θ hr hm hb hθ hD
#print axioms A023393M6.no_sorted_case6
end
end A023393M6

namespace A023393M6
noncomputable section
open A023393AngleTick6 A023393M5

theorem lower_than_eight : ∀ i : Fin 14,
    ¬ i ∈ ({8,9,10,11,12,13} : Finset (Fin 14)) → i.val < 8 := by decide

theorem high_if_last_six : ∀ i : Fin 14,
    i ∈ ({8,9,10,11,12,13} : Finset (Fin 14)) ↔ 8 ≤ i.val := by decide

theorem no_case_exactly_six
    (case6_verified : ∀ r θ : Fin 14 → ℝ,
      (∀ i, 1≤r i) → Monotone r → initialBox6.Holds r →
      (∀ i, 0≤θ i ∧ θ i≤Real.pi) →
      (∀ i j, i≠j →
        4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
        4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) → False)
    (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 6) : False := by
  classical
  let R : ℝ := 5013/1000
  let Q : ℝ := 4216/1000
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration r 14 (Fintype.card_fin _)
  let rr (i : Fin 14) := r (e i)
  let tt (i : Fin 14) := θ (e i)
  let S := Finset.univ.filter (fun i => rr i = R)
  let S₀ := Finset.univ.filter (fun i => r i = R)
  let E : Finset (Fin 14) := {8,9,10,11,12,13}
  have hE : E.card = 6 := by decide
  have hmap : S.map e.toEmbedding = S₀ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hix⟩ := Finset.mem_map.mp hx
      have hEq : rr i = R := (Finset.mem_filter.mp hi).2
      change e i = x at hix
      rw [← hix]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq⟩
    · intro hx
      have hEq : r x = R := (Finset.mem_filter.mp hx).2
      refine Finset.mem_map.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change r (e (e.symm x)) = R
      simpa only [Equiv.apply_symm_apply] using hEq
  have hS : S.card = 6 := by
    rw [← Finset.card_map (f:=e.toEmbedding),hmap]
    exact hc
  have hSub : S ⊆ E := by
    intro i hi
    by_contra hh
    have hiL : i.val < 8 := lower_than_eight i hh
    have hir : rr i = R := (Finset.mem_filter.mp hi).2
    have hu : insert i E ⊆ S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with hc | hE'
      · simpa only [hc] using hi
      · have hjL : 8 ≤ j.val := (high_if_last_six j).1 hE'
        have hjr : rr j = R := by
          refine le_antisymm (hr (e j)).2.1 ?_
          have hij : i ≤ j := le_of_lt (Fin.mk_lt_mk.mpr (hiL.trans_le hjL))
          exact hir.symm.trans_le (he hij)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjr⟩
    have h := Finset.card_le_card hu
    rw [Finset.card_insert_of_notMem hh,hE,hS] at h
    omega
  have hSE : S = E := Finset.eq_of_subset_of_card_le hSub (by rw [hE,hS])
  have hb : initialBox6.Holds rr := by
    intro i
    by_cases h : i.val < 8
    · have hN : ¬ i ∈ E := fun hl => (not_le_of_gt h) ((high_if_last_six i).1 hl)
      have hnr : rr i ≠ R := fun heq =>
        hN (hSE ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩ : i ∈ S))
      have hv := ((hr (e i)).2.2).resolve_right hnr
      simp only [initialBox6,if_pos h]
      exact ⟨by norm_num [rad]; exact (hr (e i)).1, hv.le⟩
    · have hiE : i ∈ E := (high_if_last_six i).2 (le_of_not_gt h)
      have hiS : i ∈ S := hSE.symm ▸ hiE
      have hEq : rr i = R := (Finset.mem_filter.mp hiS).2
      simp only [initialBox6,if_neg h,hEq]
      exact ⟨le_rfl,le_rfl⟩
  exact case6_verified rr tt (fun i => (hr (e i)).1) he hb (fun i => hθ (e i))
    (fun i j hn => hD _ _ (fun hi => hn (e.injective hi)))

#print axioms A023393M6.no_case_exactly_six

end
end A023393M6

namespace A023393M6
open A023393AngleTick6
theorem no_case_exactly_six_unconditional (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 6) : False :=
  no_case_exactly_six no_sorted_case6 r θ hr hθ hD hc
#print axioms A023393M6.no_case_exactly_six_unconditional
end A023393M6
