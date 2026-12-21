import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_m_at_3i1 (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 < recurrenceQ3 (3 + a) (19 + (3 * b)) (6 + b) + recurrenceR3 (3 + a) (19 + (3 * b)) (6 + b) := by
  have hq : 0 < (recurrenceQ3D (3 + a) (19 + (3 * b)) (6 + b)) := by
    have he : recurrenceQ3D (3 + a) (19 + (3 * b)) (6 + b) = (391 + (a * (40 + a + (5 * b))) + (b * (97 + (6 * b)))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    rw [he]
    positivity
  have hr : (recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b)) < 0 := by
    have he : -(recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b)) = (2824208640 + (a * (1141889664 + (a * (180065280 + (a * (13789440 + (a * (510720 + (a * (7296 + (b * (3592 + (b * (588 + (32 * b))))))) + (b * (309808 + (b * (69896 + (b * (6944 + (256 * b))))))))) + (b * (9904272 + (b * (2820208 + (b * (397764 + (b * (27776 + (768 * b))))))))))) + (b * (149039552 + (b * (50962440 + (b * (9212932 + (b * (928540 + (b * (49464 + (1088 * b))))))))))))) + (b * (1068325736 + (b * (424987780 + (b * (93178892 + (b * (12160032 + (b * (944548 + (b * (40436 + (736 * b))))))))))))))) + (b * (2944030224 + (b * (1333012016 + (b * (342417548 + (b * (54580004 + (b * (5528156 + (b * (347468 + (b * (12392 + (192 * b)))))))))))))))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    have hp : 0 < -(recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b)) := by
      rw [he]
      positivity
    linarith only [hp]
  have hn : ((recurrenceQ3N (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b))+(recurrenceR3N (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceQ3D (3 + a) (19 + (3 * b)) (6 + b))-(recurrenceQ3D (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b))) < 0 := by
    have he : -((recurrenceQ3N (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b))+(recurrenceR3N (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceQ3D (3 + a) (19 + (3 * b)) (6 + b))-(recurrenceQ3D (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b))) = (1092671458560 + (a * (550723275648 + (a * (83298752256 + (a * (5628907776 + (a * (182778624 + (a * (2548608 + (a * (8448 + (b * (15352 + (b * (8012 + (b * (1836 + (b * (196 + (8 * b))))))))))) + (b * (3203992 + (b * (1576732 + (b * (396500 + (b * (54304 + (b * (3864 + (112 * b))))))))))))) + (b * (223924896 + (b * (114972568 + (b * (32172900 + (b * (5310596 + (b * (517836 + (b * (27648 + (624 * b))))))))))))))) + (b * (7179754640 + (b * (3959175544 + (b * (1233554392 + (b * (237620828 + (b * (28988920 + (b * (2187852 + (b * (93416 + (1728 * b))))))))))))))))) + (b * (112482654872 + (b * (66941717180 + (b * (23046104932 + (b * (5058223440 + (b * (733999484 + (b * (70418544 + (b * (4306936 + (b * (152380 + (2376 * b))))))))))))))))))) + (b * (785574611928 + (b * (500329798892 + (b * (187318882708 + (b * (45640859204 + (b * (7559636688 + (b * (861670876 + (b * (66706292 + (b * (3354580 + (b * (98880 + (1296 * b))))))))))))))))))))) + (b * (1596044870352 + (b * (1044780185568 + (b * (403630960588 + (b * (101917934824 + (b * (17575742320 + (b * (2096464024 + (b * (170804836 + (b * (9097120 + (b * (286032 + (4032 * b)))))))))))))))))))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    have hp : 0 < -((recurrenceQ3N (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b))+(recurrenceR3N (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceQ3D (3 + a) (19 + (3 * b)) (6 + b))-(recurrenceQ3D (3 + a) (19 + (3 * b)) (6 + b))*(recurrenceR3D (3 + a) (19 + (3 * b)) (6 + b))) := by
      rw [he]
      positivity
    linarith only [hp]
  exact affine_gt_one_of_negative_denominator hq hr hn

end SparsePaving
