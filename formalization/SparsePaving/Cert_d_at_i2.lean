import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_d_at_i2 (a c : ℚ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    1 < recurrenceQ1 (4 + a) (10 + c) 2 + recurrenceR1 (4 + a) (10 + c) 2 := by
  have hq : 0 < (recurrenceQ1D (4 + a) (10 + c) 2) := by
    have he : recurrenceQ1D (4 + a) (10 + c) 2 = (2218320 + (a * (318528 + (a * (11376 + (c * (9648 + (c * (3092 + (c * (474 + (c * (35 + c)))))))))) + (c * (292896 + (c * (105872 + (c * (19456 + (c * (1928 + (c * (98 + (2 * c))))))))))))) + (c * (2199888 + (c * (884460 + (c * (188654 + (c * (23189 + (c * (1649 + (c * (63 + c))))))))))))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    rw [he]
    positivity
  have hr : 0 < (recurrenceR1D (4 + a) (10 + c) 2) := by
    have he : recurrenceR1D (4 + a) (10 + c) 2 = (62112960 + (a * (28144224 + (a * (4557984 + (a * (310944 + (a * (7584 + (c * (5168 + (c * (1200 + (c * (116 + (4 * c))))))))) + (c * (227056 + (c * (59536 + (c * (7156 + (c * (396 + (8 * c))))))))))) + (c * (3515504 + (c * (1007856 + (c * (139684 + (c * (9868 + (c * (332 + (4 * c))))))))))))) + (c * (22576080 + (c * (6867056 + (c * (1035260 + (c * (82412 + (c * (3300 + (52 * c))))))))))))) + (c * (51244704 + (c * (16224096 + (c * (2578296 + (c * (219576 + (c * (9576 + (168 * c)))))))))))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    rw [he]
    positivity
  have hn : 0 < ((recurrenceQ1N (4 + a) (10 + c) 2)*(recurrenceR1D (4 + a) (10 + c) 2)+(recurrenceR1N (4 + a) (10 + c) 2)*(recurrenceQ1D (4 + a) (10 + c) 2)-(recurrenceQ1D (4 + a) (10 + c) 2)*(recurrenceR1D (4 + a) (10 + c) 2)) := by
    have he : (recurrenceQ1N (4 + a) (10 + c) 2)*(recurrenceR1D (4 + a) (10 + c) 2)+(recurrenceR1N (4 + a) (10 + c) 2)*(recurrenceQ1D (4 + a) (10 + c) 2)-(recurrenceQ1D (4 + a) (10 + c) 2)*(recurrenceR1D (4 + a) (10 + c) 2) = (54342806169600 + (a * (38273416220160 + (a * (9606478307328 + (a * (1125289165824 + (a * (65835915264 + (a * (1811787264 + (a * (17473536 + (c * (22372992 + (c * (12202176 + (c * (3714272 + (c * (691552 + (c * (80752 + (c * (5780 + (c * (232 + (4 * c))))))))))))))))) + (c * (2652883200 + (c * (1705927680 + (c * (636526976 + (c * (153082272 + (c * (24869792 + (c * (2772728 + (c * (210152 + (c * (10396 + (c * (304 + (4 * c))))))))))))))))))))) + (c * (104218834176 + (c * (73166460288 + (c * (30134628032 + (c * (8105541760 + (c * (1497450080 + (c * (194145368 + (c * (17681944 + (c * (1109220 + (c * (45644 + (c * (1108 + (12 * c))))))))))))))))))))))) + (c * (1884086155008 + (c * (1407102536832 + (c * (620725580352 + (c * (180365469312 + (c * (36403263904 + (c * (5236233416 + (c * (540956800 + (c * (39827292 + (c * (2036272 + (c * (68528 + (c * (1360 + (12 * c))))))))))))))))))))))))) + (c * (16801102917504 + (c * (13156212863040 + (c * (6113191962784 + (c * (1882048478816 + (c * (405568519376 + (c * (62933673004 + (c * (7115689056 + (c * (585456200 + (c * (34542500 + (c * (1415644 + (c * (37960 + (c * (592 + (4 * c))))))))))))))))))))))))))) + (c * (69307699396608 + (c * (56287293229440 + (c * (27183337287744 + (c * (8721784323040 + (c * (1965618575360 + (c * (320424948928 + (c * (38279908136 + (c * (3352750064 + (c * (212652248 + (c * (9492320 + (c * (282264 + (c * (5008 + (40 * c))))))))))))))))))))))))))) + (c * (101629696170240 + (c * (85213457619840 + (c * (42489492603840 + (c * (14082063945408 + (c * (3281178477216 + (c * (553742184552 + (c * (68610496080 + (c * (6247039896 + (c * (413111904 + (c * (19295640 + (c * (603024 + (c * (11304 + (96 * c)))))))))))))))))))))))))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    rw [he]
    positivity
  exact affine_gt_one_of_positive_denominators hq hr hn

end SparsePaving
