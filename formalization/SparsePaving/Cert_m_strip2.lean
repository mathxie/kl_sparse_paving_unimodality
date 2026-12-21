import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_m_strip2 (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 < recurrenceQm (3 + a) (16 + (2 * b)) (6 + b) + recurrenceRm (3 + a) (16 + (2 * b)) (6 + b) := by
  have hq : 0 < (recurrenceQmD (3 + a) (16 + (2 * b)) (6 + b)) := by
    have he : recurrenceQmD (3 + a) (16 + (2 * b)) (6 + b) = (280 + (a * (34 + a + (3 * b))) + (b * (48 + (2 * b)))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hr : (recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b)) < 0 := by
    have he : -(recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b)) = (3599164800 + (a * (1524061920 + (a * (253915104 + (a * (20761416 + (a * (830976 + (a * (12984 + (b * (7456 + (b * (1496 + (b * (128 + (4 * b))))))))) + (b * (555088 + (b * (140480 + (b * (17168 + (b * (1024 + (24 * b))))))))))) + (b * (15817344 + (b * (4810680 + (b * (757856 + (b * (65740 + (b * (2992 + (56 * b))))))))))))) + (b * (217429280 + (b * (77082816 + (b * (14810144 + (b * (1675504 + (b * (112048 + (b * (4112 + (64 * b))))))))))))))) + (b * (1450220672 + (b * (586767048 + (b * (132805440 + (b * (18475728 + (b * (1622784 + (b * (88068 + (b * (2704 + (36 * b))))))))))))))))) + (b * (3770823360 + (b * (1714336928 + (b * (446315344 + (b * (73591872 + (b * (7989600 + (b * (572112 + (b * (26088 + (b * (688 + (8 * b)))))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    have hp : 0 < -(recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b)) := by
      rw [he]
      positivity
    linarith only [hp]
  have hn : ((recurrenceQmN (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b))+(recurrenceRmN (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceQmD (3 + a) (16 + (2 * b)) (6 + b))-(recurrenceQmD (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b))) < 0 := by
    have he : -((recurrenceQmN (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b))+(recurrenceRmN (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceQmD (3 + a) (16 + (2 * b)) (6 + b))-(recurrenceQmD (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b))) = (522005299200 + (a * (344671042560 + (a * (72342654720 + (a * (7081719552 + (a * (357411648 + (a * (9026688 + (a * (90432 + (b * (92168 + (b * (36412 + (b * (7280 + (b * (787 + (b * (44 + b)))))))))))) + (b * (9704736 + (b * (4229770 + (b * (981827 + (b * (132277 + (b * (10409 + (b * (445 + (8 * b))))))))))))))) + (b * (404746456 + (b * (192144006 + (b * (50397491 + (b * (8038954 + (b * (802214 + (b * (49075 + (b * (1687 + (25 * b))))))))))))))))) + (b * (8425591648 + (b * (4310740704 + (b * (1252393090 + (b * (228709791 + (b * (27315537 + (b * (2138979 + (b * (106103 + (b * (3030 + (38 * b))))))))))))))))))) + (b * (90004234656 + (b * (49105908920 + (b * (15535039784 + (b * (3165391678 + (b * (435067822 + (b * (40923674 + (b * (2604946 + (b * (107508 + (b * (2600 + (28 * b))))))))))))))))))))) + (b * (444013894016 + (b * (254553356736 + (b * (85947517616 + (b * (19026162064 + (b * (2903707228 + (b * (312095712 + (b * (23643256 + (b * (1237896 + (b * (42676 + (b * (872 + (8 * b))))))))))))))))))))))) + (b * (674110602240 + (b * (389629638272 + (b * (133286661184 + (b * (30026734048 + (b * (4682756144 + (b * (516352032 + (b * (40287936 + (b * (2181184 + (b * (78080 + (b * (1664 + (16 * b)))))))))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    have hp : 0 < -((recurrenceQmN (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b))+(recurrenceRmN (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceQmD (3 + a) (16 + (2 * b)) (6 + b))-(recurrenceQmD (3 + a) (16 + (2 * b)) (6 + b))*(recurrenceRmD (3 + a) (16 + (2 * b)) (6 + b))) := by
      rw [he]
      positivity
    linarith only [hp]
  exact affine_gt_one_of_negative_denominator hq hr hn

end SparsePaving
