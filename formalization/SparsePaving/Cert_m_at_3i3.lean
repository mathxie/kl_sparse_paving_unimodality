import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_m_at_3i3 (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 < recurrenceQm (3 + a) (12 + (3 * b)) (3 + b) + recurrenceRm (3 + a) (12 + (3 * b)) (3 + b) := by
  have hq : 0 < (recurrenceQmD (3 + a) (12 + (3 * b)) (3 + b)) := by
    have he : recurrenceQmD (3 + a) (12 + (3 * b)) (3 + b) = (208 + (a * (29 + a + (5 * b))) + (b * (71 + (6 * b)))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hr : 0 < (recurrenceRmD (3 + a) (12 + (3 * b)) (3 + b)) := by
    have he : recurrenceRmD (3 + a) (12 + (3 * b)) (3 + b) = (183106560 + (a * (105093440 + (a * (23417560 + (a * (2523060 + (a * (131000 + (a * (2620 + (b * (1824 + (b * (420 + (32 * b))))))) + (b * (112160 + (b * (35592 + (b * (4960 + (256 * b))))))))) + (b * (2555612 + (b * (1023660 + (b * (202692 + (b * (19840 + (768 * b))))))))))) + (b * (27330492 + (b * (13152516 + (b * (3341244 + (b * (472644 + (b * (35304 + (1088 * b))))))))))))) + (b * (138706208 + (b * (77727244 + (b * (23977188 + (b * (4398168 + (b * (479804 + (b * (28828 + (736 * b))))))))))))))) + (b * (269542592 + (b * (172142536 + (b * (62308996 + (b * (13983108 + (b * (1992548 + (b * (176084 + (b * (8824 + (192 * b)))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hn : 0 < ((recurrenceQmN (3 + a) (12 + (3 * b)) (3 + b))*(recurrenceRmD (3 + a) (12 + (3 * b)) (3 + b))+(recurrenceRmN (3 + a) (12 + (3 * b)) (3 + b))*(recurrenceQmD (3 + a) (12 + (3 * b)) (3 + b))-(recurrenceQmD (3 + a) (12 + (3 * b)) (3 + b))*(recurrenceRmD (3 + a) (12 + (3 * b)) (3 + b))) := by
    have he : (recurrenceQmN (3 + a) (12 + (3 * b)) (3 + b))*(recurrenceRmD (3 + a) (12 + (3 * b)) (3 + b))+(recurrenceRmN (3 + a) (12 + (3 * b)) (3 + b))*(recurrenceQmD (3 + a) (12 + (3 * b)) (3 + b))-(recurrenceQmD (3 + a) (12 + (3 * b)) (3 + b))*(recurrenceRmD (3 + a) (12 + (3 * b)) (3 + b)) = (11579043840 + (a * (11603511040 + (a * (3689050560 + (a * (511961720 + (a * (35074180 + (a * (1171080 + (a * (15260 + (b * (21832 + (b * (12216 + (b * (3352 + (b * (452 + (24 * b))))))))))) + (b * (1828696 + (b * (1164936 + (b * (388168 + (b * (71432 + (b * (6888 + (272 * b))))))))))))) + (b * (59281176 + (b * (42148348 + (b * (16358876 + (b * (3746192 + (b * (506444 + (b * (37440 + (1168 * b))))))))))))))) + (b * (928563584 + (b * (724693548 + (b * (318078040 + (b * (85915136 + (b * (14628720 + (b * (1533708 + (b * (90536 + (2304 * b))))))))))))))))) + (b * (7101521032 + (b * (5980138504 + (b * (2891904844 + (b * (885083436 + (b * (177768304 + (b * (23424488 + (b * (1951772 + (b * (93244 + (1944 * b))))))))))))))))))) + (b * (23279966208 + (b * (20644172280 + (b * (10647774176 + (b * (3533349436 + (b * (786927376 + (b * (118838280 + (b * (11973800 + (b * (766268 + (b * (27888 + (432 * b))))))))))))))))))))) + (b * (23532936448 + (b * (21204287296 + (b * (11147368392 + (b * (3782647828 + (b * (864419884 + (b * (134436732 + (b * (14005660 + (b * (930928 + (b * (35376 + (576 * b)))))))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  exact affine_gt_one_of_positive_denominators hq hr hn

end SparsePaving
