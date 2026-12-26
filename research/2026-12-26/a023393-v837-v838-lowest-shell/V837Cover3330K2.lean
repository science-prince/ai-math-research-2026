import V837Leaves3330K2P0
import V837Leaves3330K2P1
import V837Leaves3330K2P2

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

theorem whole_3330_2 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 3330, 3330, 3330, 3330, 3330] [2129, 2129, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  rcases split_cover H (0:Fin 7) 1564 with xa1|xb1
  · have q2 : Within (mkBox [1000, 1414, 3330, 3330, 3330, 3330, 3330] [1564, 2129, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa1
    rcases split_cover q2 (1:Fin 7) 1771 with xa2|xb2
    · have q4 : Within (mkBox [1000, 1414, 3330, 3330, 3330, 3330, 3330] [1564, 1771, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa2
      rcases split_cover q4 (0:Fin 7) 1282 with xa4|xb4
      · have q8 : Within (mkBox [1000, 1414, 3330, 3330, 3330, 3330, 3330] [1282, 1771, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa4
        exact L3330K2N8.close_3330_2_8 P q8
      · have q9 : Within (mkBox [1282, 1414, 3330, 3330, 3330, 3330, 3330] [1564, 1771, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb4
        rcases split_cover q9 (1:Fin 7) 1592 with xa9|xb9
        · have q18 : Within (mkBox [1282, 1414, 3330, 3330, 3330, 3330, 3330] [1564, 1592, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa9
          rcases split_cover q18 (0:Fin 7) 1423 with xa18|xb18
          · have q36 : Within (mkBox [1282, 1414, 3330, 3330, 3330, 3330, 3330] [1423, 1592, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa18
            rcases split_cover q36 (1:Fin 7) 1503 with xa36|xb36
            · have q72 : Within (mkBox [1282, 1414, 3330, 3330, 3330, 3330, 3330] [1423, 1503, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa36
              rcases split_cover q72 (0:Fin 7) 1371 with xa72|xb72
              · have q144 : Within (mkBox [1282, 1414, 3330, 3330, 3330, 3330, 3330] [1371, 1503, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa72
                rcases split_cover q144 (0:Fin 7) 1345 with xa144|xb144
                · have q288 : Within (mkBox [1282, 1414, 3330, 3330, 3330, 3330, 3330] [1345, 1503, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa144
                  rcases split_cover q288 (0:Fin 7) 1332 with xa288|xb288
                  · have q576 : Within (mkBox [1282, 1414, 3330, 3330, 3330, 3330, 3330] [1332, 1503, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xa288
                    exact L3330K2N576.close_3330_2_576 P q576
                  · have q577 : Within (mkBox [1332, 1414, 3330, 3330, 3330, 3330, 3330] [1345, 1503, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb288
                    exact L3330K2N577.close_3330_2_577 P q577
                · have q289 : Within (mkBox [1345, 1414, 3330, 3330, 3330, 3330, 3330] [1371, 1503, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb144
                  exact L3330K2N289.close_3330_2_289 P q289
              · have q145 : Within (mkBox [1371, 1414, 3330, 3330, 3330, 3330, 3330] [1423, 1503, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb72
                exact L3330K2N145.close_3330_2_145 P q145
            · have q73 : Within (mkBox [1282, 1503, 3330, 3330, 3330, 3330, 3330] [1423, 1592, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb36
              exact L3330K2N73.close_3330_2_73 P q73
          · have q37 : Within (mkBox [1423, 1414, 3330, 3330, 3330, 3330, 3330] [1564, 1592, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb18
            exact L3330K2N37.close_3330_2_37 P q37
        · have q19 : Within (mkBox [1282, 1592, 3330, 3330, 3330, 3330, 3330] [1564, 1771, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb9
          exact L3330K2N19.close_3330_2_19 P q19
    · have q5 : Within (mkBox [1000, 1771, 3330, 3330, 3330, 3330, 3330] [1564, 2129, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb2
      exact L3330K2N5.close_3330_2_5 P q5
  · have q3 : Within (mkBox [1564, 1414, 3330, 3330, 3330, 3330, 3330] [2129, 2129, 3330, 3330, 3330, 3330, 3330]) r := transfer_box (by decide +kernel) xb1
    exact L3330K2N3.close_3330_2_3 P q3
end A023393EarlyTrace
#print axioms A023393EarlyTrace.whole_3330_2
