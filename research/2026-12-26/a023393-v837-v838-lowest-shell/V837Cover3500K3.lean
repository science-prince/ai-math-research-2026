import V837Leaves3500K3P0
import V837Leaves3500K3P1
import V837Leaves3500K3P2
import V837Leaves3500K3P3
import V837Leaves3500K3P4

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

theorem whole_3500_3 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 1999, 3500, 3500, 3500, 3500] [2358, 2358, 2358, 3500, 3500, 3500, 3500]) r) : False := by
  rcases split_cover H (0:Fin 7) 1679 with xa1|xb1
  · have q2 : Within (mkBox [1000, 1414, 1999, 3500, 3500, 3500, 3500] [1679, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa1
    rcases split_cover q2 (1:Fin 7) 1886 with xa2|xb2
    · have q4 : Within (mkBox [1000, 1414, 1999, 3500, 3500, 3500, 3500] [1679, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa2
      rcases split_cover q4 (0:Fin 7) 1339 with xa4|xb4
      · have q8 : Within (mkBox [1000, 1414, 1999, 3500, 3500, 3500, 3500] [1339, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa4
        exact L3500K3N8.close_3500_3_8 P q8
      · have q9 : Within (mkBox [1339, 1414, 1999, 3500, 3500, 3500, 3500] [1679, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb4
        rcases split_cover q9 (1:Fin 7) 1650 with xa9|xb9
        · have q18 : Within (mkBox [1339, 1414, 1999, 3500, 3500, 3500, 3500] [1679, 1650, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa9
          exact L3500K3N18.close_3500_3_18 P q18
        · have q19 : Within (mkBox [1339, 1650, 1999, 3500, 3500, 3500, 3500] [1679, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb9
          rcases split_cover q19 (2:Fin 7) 2178 with xa19|xb19
          · have q38 : Within (mkBox [1339, 1650, 1999, 3500, 3500, 3500, 3500] [1679, 1886, 2178, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa19
            exact L3500K3N38.close_3500_3_38 P q38
          · have q39 : Within (mkBox [1339, 1650, 2178, 3500, 3500, 3500, 3500] [1679, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb19
            rcases split_cover q39 (0:Fin 7) 1509 with xa39|xb39
            · have q78 : Within (mkBox [1339, 1650, 2178, 3500, 3500, 3500, 3500] [1509, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa39
              exact L3500K3N78.close_3500_3_78 P q78
            · have q79 : Within (mkBox [1509, 1650, 2178, 3500, 3500, 3500, 3500] [1679, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb39
              rcases split_cover q79 (1:Fin 7) 1768 with xa79|xb79
              · have q158 : Within (mkBox [1509, 1650, 2178, 3500, 3500, 3500, 3500] [1679, 1768, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa79
                exact L3500K3N158.close_3500_3_158 P q158
              · have q159 : Within (mkBox [1509, 1768, 2178, 3500, 3500, 3500, 3500] [1679, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb79
                rcases split_cover q159 (2:Fin 7) 2268 with xa159|xb159
                · have q318 : Within (mkBox [1509, 1768, 2178, 3500, 3500, 3500, 3500] [1679, 1886, 2268, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa159
                  exact L3500K3N318.close_3500_3_318 P q318
                · have q319 : Within (mkBox [1509, 1768, 2268, 3500, 3500, 3500, 3500] [1679, 1886, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb159
                  exact L3500K3N319.close_3500_3_319 P q319
    · have q5 : Within (mkBox [1000, 1886, 1999, 3500, 3500, 3500, 3500] [1679, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb2
      rcases split_cover q5 (0:Fin 7) 1339 with xa5|xb5
      · have q10 : Within (mkBox [1000, 1886, 1999, 3500, 3500, 3500, 3500] [1339, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa5
        rcases split_cover q10 (1:Fin 7) 2122 with xa10|xb10
        · have q20 : Within (mkBox [1000, 1886, 1999, 3500, 3500, 3500, 3500] [1339, 2122, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa10
          rcases split_cover q20 (2:Fin 7) 2178 with xa20|xb20
          · have q40 : Within (mkBox [1000, 1886, 1999, 3500, 3500, 3500, 3500] [1339, 2122, 2178, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa20
            exact L3500K3N40.close_3500_3_40 P q40
          · have q41 : Within (mkBox [1000, 1886, 2178, 3500, 3500, 3500, 3500] [1339, 2122, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb20
            exact L3500K3N41.close_3500_3_41 P q41
        · have q21 : Within (mkBox [1000, 2122, 1999, 3500, 3500, 3500, 3500] [1339, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb10
          exact L3500K3N21.close_3500_3_21 P q21
      · have q11 : Within (mkBox [1339, 1886, 1999, 3500, 3500, 3500, 3500] [1679, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb5
        rcases split_cover q11 (1:Fin 7) 2122 with xa11|xb11
        · have q22 : Within (mkBox [1339, 1886, 1999, 3500, 3500, 3500, 3500] [1679, 2122, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa11
          rcases split_cover q22 (2:Fin 7) 2178 with xa22|xb22
          · have q44 : Within (mkBox [1339, 1886, 1999, 3500, 3500, 3500, 3500] [1679, 2122, 2178, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa22
            rcases split_cover q44 (0:Fin 7) 1509 with xa44|xb44
            · have q88 : Within (mkBox [1339, 1886, 1999, 3500, 3500, 3500, 3500] [1509, 2122, 2178, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa44
              exact L3500K3N88.close_3500_3_88 P q88
            · have q89 : Within (mkBox [1509, 1886, 1999, 3500, 3500, 3500, 3500] [1679, 2122, 2178, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb44
              exact L3500K3N89.close_3500_3_89 P q89
          · have q45 : Within (mkBox [1339, 1886, 2178, 3500, 3500, 3500, 3500] [1679, 2122, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb22
            exact L3500K3N45.close_3500_3_45 P q45
        · have q23 : Within (mkBox [1339, 2122, 1999, 3500, 3500, 3500, 3500] [1679, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb11
          exact L3500K3N23.close_3500_3_23 P q23
  · have q3 : Within (mkBox [1679, 1414, 1999, 3500, 3500, 3500, 3500] [2358, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb1
    rcases split_cover q3 (0:Fin 7) 2018 with xa3|xb3
    · have q6 : Within (mkBox [1679, 1414, 1999, 3500, 3500, 3500, 3500] [2018, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa3
      rcases split_cover q6 (1:Fin 7) 2018 with xa6|xb6
      · have q12 : Within (mkBox [1679, 1414, 1999, 3500, 3500, 3500, 3500] [2018, 2018, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa6
        rcases split_cover q12 (2:Fin 7) 2178 with xa12|xb12
        · have q24 : Within (mkBox [1679, 1414, 1999, 3500, 3500, 3500, 3500] [2018, 2018, 2178, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa12
          exact L3500K3N24.close_3500_3_24 P q24
        · have q25 : Within (mkBox [1679, 1414, 2178, 3500, 3500, 3500, 3500] [2018, 2018, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb12
          rcases split_cover q25 (0:Fin 7) 1848 with xa25|xb25
          · have q50 : Within (mkBox [1679, 1414, 2178, 3500, 3500, 3500, 3500] [1848, 2018, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xa25
            exact L3500K3N50.close_3500_3_50 P q50
          · have q51 : Within (mkBox [1848, 1414, 2178, 3500, 3500, 3500, 3500] [2018, 2018, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb25
            exact L3500K3N51.close_3500_3_51 P q51
      · have q13 : Within (mkBox [1679, 2018, 1999, 3500, 3500, 3500, 3500] [2018, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb6
        exact L3500K3N13.close_3500_3_13 P q13
    · have q7 : Within (mkBox [2018, 1414, 1999, 3500, 3500, 3500, 3500] [2358, 2358, 2358, 3500, 3500, 3500, 3500]) r := transfer_box (by decide +kernel) xb3
      exact L3500K3N7.close_3500_3_7 P q7
end A023393EarlyTrace
#print axioms A023393EarlyTrace.whole_3500_3
