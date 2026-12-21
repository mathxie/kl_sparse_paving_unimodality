import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_m_strip4 (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 < recurrenceQm (3 + a) (16 + (2 * b)) (7 + b) + recurrenceRm (3 + a) (16 + (2 * b)) (7 + b) := by
  have hq : 0 < (recurrenceQmD (3 + a) (16 + (2 * b)) (7 + b)) := by
    have he : recurrenceQmD (3 + a) (16 + (2 * b)) (7 + b) = (260 + (a * (33 + a + (3 * b))) + (b * (46 + (2 * b)))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hr : (recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b)) < 0 := by
    have he : -(recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b)) = (5448643200 + (a * (2185807680 + (a * (346827096 + (a * (27163836 + (a * (1047816 + (a * (15876 + (b * (8064 + (b * (1528 + (b * (128 + (4 * b))))))))) + (b * (627480 + (b * (149232 + (b * (17616 + (b * (1032 + (24 * b))))))))))) + (b * (18719064 + (b * (5336512 + (b * (805584 + (b * (67916 + (b * (3032 + (56 * b))))))))))))) + (b * (270215568 + (b * (89629608 + (b * (16408352 + (b * (1790632 + (b * (116496 + (b * (4184 + (64 * b))))))))))))))) + (b * (1899574488 + (b * (717908332 + (b * (154124056 + (b * (20559756 + (b * (1745224 + (b * (92068 + (b * (2760 + (36 * b))))))))))))))))) + (b * (5225804640 + (b * (2215535232 + (b * (545006680 + (b * (85734976 + (b * (8944952 + (b * (619008 + (b * (27400 + (b * (704 + (8 * b)))))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    have hp : 0 < -(recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b)) := by
      rw [he]
      positivity
    linarith only [hp]
  have hn : ((recurrenceQmN (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b))+(recurrenceRmN (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceQmD (3 + a) (16 + (2 * b)) (7 + b))-(recurrenceQmD (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b))) < 0 := by
    have he : -((recurrenceQmN (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b))+(recurrenceRmN (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceQmD (3 + a) (16 + (2 * b)) (7 + b))-(recurrenceQmD (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b))) = (582918336000 + (a * (422256562560 + (a * (92889443808 + (a * (9448285896 + (a * (494951436 + (a * (12997656 + (a * (135828 + (b * (116522 + (b * (41195 + (b * (7690 + (b * (800 + (b * (44 + b)))))))))))) + (b * (12168872 + (b * (4828910 + (b * (1053429 + (b * (136493 + (b * (10507 + (b * (445 + (8 * b))))))))))))))) + (b * (501399302 + (b * (219977245 + (b * (54611220 + (b * (8393244 + (b * (817919 + (b * (49362 + (b * (1687 + (25 * b))))))))))))))))) + (b * (10276819568 + (b * (4923056646 + (b * (1363564691 + (b * (240688574 + (b * (28082188 + (b * (2165982 + (b * (106507 + (b * (3030 + (38 * b))))))))))))))))))) + (b * (107594387648 + (b * (55617997964 + (b * (16897856882 + (b * (3341836672 + (b * (449546792 + (b * (41659324 + (b * (2626110 + (b * (107772 + (b * (2600 + (28 * b))))))))))))))))))))) + (b * (514665491456 + (b * (282758905360 + (b * (92424404544 + (b * (19968281036 + (b * (2993624740 + (b * (317716816 + (b * (23864624 + (b * (1242860 + (b * (42724 + (b * (872 + (8 * b))))))))))))))))))))))) + (b * (722011660800 + (b * (404245070080 + (b * (135054916736 + (b * (29917477920 + (b * (4614274432 + (b * (505643952 + (b * (39370768 + (b * (2134720 + (b * (76768 + (b * (1648 + (16 * b)))))))))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    have hp : 0 < -((recurrenceQmN (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b))+(recurrenceRmN (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceQmD (3 + a) (16 + (2 * b)) (7 + b))-(recurrenceQmD (3 + a) (16 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (7 + b))) := by
      rw [he]
      positivity
    linarith only [hp]
  exact affine_gt_one_of_negative_denominator hq hr hn

end SparsePaving
