import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_m_at_3i2 (a c : ℚ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    1 < recurrenceQm (8 + a + c) (17 + (3 * a)) (5 + a) + recurrenceRm (8 + a + c) (17 + (3 * a)) (5 + a) := by
  have hq : 0 < (recurrenceQmD (8 + a + c) (17 + (3 * a)) (5 + a)) := by
    have he : recurrenceQmD (8 + a + c) (17 + (3 * a)) (5 + a) = (546 + (a * (162 + (7 * c) + (12 * a))) + (c * (47 + c))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hr : 0 < (recurrenceRmD (8 + a + c) (17 + (3 * a)) (5 + a)) := by
    have he : recurrenceRmD (8 + a + c) (17 + (3 * a)) (5 + a) = (536608800 + (a * (586731600 + (a * (274161168 + (a * (70978320 + (a * (10997136 + (a * (1019808 + (a * (52416 + (1152 * a) + (2400 * c))) + (c * (92544 + (1968 * c))))) + (c * (1482696 + (c * (62256 + (792 * c))))))) + (c * (12631872 + (c * (784836 + (c * (19584 + (156 * c))))))))) + (c * (60345624 + (c * (4927440 + (c * (180636 + (c * (2784 + (12 * c))))))))))) + (c * (153242784 + (c * (15402372 + (c * (736284 + (c * (16428 + (132 * c))))))))))) + (c * (161572320 + (c * (19170360 + (c * (1118520 + (c * (32040 + (360 * c)))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hn : 0 < ((recurrenceQmN (8 + a + c) (17 + (3 * a)) (5 + a))*(recurrenceRmD (8 + a + c) (17 + (3 * a)) (5 + a))+(recurrenceRmN (8 + a + c) (17 + (3 * a)) (5 + a))*(recurrenceQmD (8 + a + c) (17 + (3 * a)) (5 + a))-(recurrenceQmD (8 + a + c) (17 + (3 * a)) (5 + a))*(recurrenceRmD (8 + a + c) (17 + (3 * a)) (5 + a))) := by
    have he : (recurrenceQmN (8 + a + c) (17 + (3 * a)) (5 + a))*(recurrenceRmD (8 + a + c) (17 + (3 * a)) (5 + a))+(recurrenceRmN (8 + a + c) (17 + (3 * a)) (5 + a))*(recurrenceQmD (8 + a + c) (17 + (3 * a)) (5 + a))-(recurrenceQmD (8 + a + c) (17 + (3 * a)) (5 + a))*(recurrenceRmD (8 + a + c) (17 + (3 * a)) (5 + a)) = (365108627520 + (a * (588499146144 + (a * (425697679008 + (a * (181990183776 + (a * (50923067520 + (a * (9745185312 + (a * (1291764960 + (a * (117115488 + (a * (6950592 + (a * (243840 + (a * (3840 + (1536 * c))) + (c * (109184 + (3200 * c))))) + (c * (3433376 + (c * (191408 + (2336 * c))))))) + (c * (63081952 + (c * (5046528 + (c * (120272 + (792 * c))))))))) + (c * (751523384 + (c * (77026564 + (c * (2689976 + (c * (34772 + (128 * c))))))))))) + (c * (6075562816 + (c * (750474016 + (c * (34148220 + (c * (649236 + (c * (4688 + (8 * c))))))))))))) + (c * (33794500832 + (c * (4842415104 + (c * (269199776 + (c * (6685204 + (c * (70856 + (236 * c))))))))))))) + (c * (127827632624 + (c * (20700219816 + (c * (1349836296 + (c * (41014360 + (c * (566108 + (2748 * c))))))))))))) + (c * (314892293832 + (c * (56546934444 + (c * (4205183040 + (c * (149967888 + (c * (2523248 + (15820 * c))))))))))))) + (c * (456452028144 + (c * (89593169400 + (c * (7443104620 + (c * (302690876 + (c * (5952356 + (45100 * c))))))))))))) + (c * (295789777920 + (c * (62743010400 + (c * (5731686600 + (c * (260224680 + (c * (5809080 + (51000 * c)))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  exact affine_gt_one_of_positive_denominators hq hr hn

end SparsePaving
