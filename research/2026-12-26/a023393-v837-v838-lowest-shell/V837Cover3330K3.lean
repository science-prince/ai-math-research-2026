import V837Leaves3330K3P0

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

theorem whole_3330_3 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 1999, 3330, 3330, 3330, 3330] [2129, 2129, 2129, 3330, 3330, 3330, 3330]) r) : False := by
  rcases split_cover H (0:Fin 7) 1564 with xa1|xb1
  · have q2 : Within (mkBox [1000, 1414, 1999, 3330, 3330, 3330, 3330] [1564, 2129, 2129, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa1
    exact L3330K3N2.close_3330_3_2 P q2
  · have q3 : Within (mkBox [1564, 1414, 1999, 3330, 3330, 3330, 3330] [2129, 2129, 2129, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb1
    exact L3330K3N3.close_3330_3_3 P q3
end A023393EarlyTrace
#print axioms A023393EarlyTrace.whole_3330_3
