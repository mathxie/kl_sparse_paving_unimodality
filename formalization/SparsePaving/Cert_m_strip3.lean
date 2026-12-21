import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_m_strip3 (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 < recurrenceQm (3 + a) (17 + (2 * b)) (7 + b) + recurrenceRm (3 + a) (17 + (2 * b)) (7 + b) := by
  have hq : 0 < (recurrenceQmD (3 + a) (17 + (2 * b)) (7 + b)) := by
    have he : recurrenceQmD (3 + a) (17 + (2 * b)) (7 + b) = (294 + (a * (35 + a + (3 * b))) + (b * (49 + (2 * b)))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hr : (recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b)) < 0 := by
    have he : -(recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b)) = (7516333440 + (a * (2956099104 + (a * (458866656 + (a * (35075448 + (a * (1317024 + (a * (19368 + (b * (9496 + (b * (1716 + (b * (136 + (4 * b))))))))) + (b * (761936 + (b * (173664 + (b * (19544 + (b * (1088 + (24 * b))))))))))) + (b * (23375648 + (b * (6408052 + (b * (926644 + (b * (74652 + (b * (3180 + (56 * b))))))))))))) + (b * (346164808 + (b * (110704976 + (b * (19482316 + (b * (2039740 + (b * (127148 + (b * (4372 + (64 * b))))))))))))))) + (b * (2490811584 + (b * (909673368 + (b * (188270320 + (b * (24170660 + (b * (1972276 + (b * (99936 + (b * (2876 + (36 * b))))))))))))))))) + (b * (6999227424 + (b * (2873376288 + (b * (683074568 + (b * (103689568 + (b * (10427748 + (b * (695012 + (b * (29612 + (b * (732 + (8 * b)))))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    have hp : 0 < -(recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b)) := by
      rw [he]
      positivity
    linarith only [hp]
  have hn : ((recurrenceQmN (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b))+(recurrenceRmN (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceQmD (3 + a) (17 + (2 * b)) (7 + b))-(recurrenceQmD (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b))) < 0 := by
    have he : -((recurrenceQmN (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b))+(recurrenceRmN (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceQmD (3 + a) (17 + (2 * b)) (7 + b))-(recurrenceQmD (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b))) = (1059540362496 + (a * (729721040832 + (a * (153157302720 + (a * (14857011216 + (a * (741507552 + (a * (18530352 + (a * (184032 + (b * (153324 + (b * (52042 + (b * (9245 + (b * (909 + (b * (47 + b)))))))))))) + (b * (16762912 + (b * (6376956 + (b * (1325527 + (b * (162883 + (b * (11849 + (b * (473 + (8 * b))))))))))))))) + (b * (723039284 + (b * (303685270 + (b * (71869913 + (b * (10495027 + (b * (969320 + (b * (55342 + (b * (1787 + (25 * b))))))))))))))))) + (b * (15508606208 + (b * (7103321372 + (b * (1875551161 + (b * (314871707 + (b * (34879710 + (b * (2550952 + (b * (118835 + (b * (3201 + (38 * b))))))))))))))))))) + (b * (169827752032 + (b * (83827838952 + (b * (24271057026 + (b * (4567215484 + (b * (583908005 + (b * (51383709 + (b * (3074237 + (b * (119707 + (b * (2740 + (28 * b))))))))))))))))))))) + (b * (849291037440 + (b * (444830028464 + (b * (138439112560 + (b * (28450791974 + (b * (4054590977 + (b * (408900787 + (b * (29181181 + (b * (1444075 + (b * (47186 + (b * (916 + (8 * b))))))))))))))))))))))) + (b * (1248112555200 + (b * (663730318752 + (b * (210385745808 + (b * (44176087632 + (b * (6453375372 + (b * (669381840 + (b * (49308848 + (b * (2528336 + (b * (85956 + (b * (1744 + (16 * b)))))))))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    have hp : 0 < -((recurrenceQmN (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b))+(recurrenceRmN (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceQmD (3 + a) (17 + (2 * b)) (7 + b))-(recurrenceQmD (3 + a) (17 + (2 * b)) (7 + b))*(recurrenceRmD (3 + a) (17 + (2 * b)) (7 + b))) := by
      rw [he]
      positivity
    linarith only [hp]
  exact affine_gt_one_of_negative_denominator hq hr hn

end SparsePaving
