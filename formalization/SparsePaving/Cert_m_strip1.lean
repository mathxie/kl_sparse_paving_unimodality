import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_m_strip1 (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 < recurrenceQ3 (3 + a) (17 + (2 * b)) (6 + b) + recurrenceR3 (3 + a) (17 + (2 * b)) (6 + b) := by
  have hq : 0 < (recurrenceQ3D (3 + a) (17 + (2 * b)) (6 + b)) := by
    have he : recurrenceQ3D (3 + a) (17 + (2 * b)) (6 + b) = (315 + (a * (36 + a + (3 * b))) + (b * (51 + (2 * b)))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    rw [he]
    positivity
  have hr : (recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b)) < 0 := by
    have he : -(recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b)) = (4131388800 + (a * (1719921600 + (a * (280910592 + (a * (22442112 + (a * (874368 + (a * (13248 + (b * (8328 + (b * (1660 + (b * (136 + (4 * b))))))))) + (b * (629136 + (b * (159528 + (b * (18936 + (b * (1080 + (24 * b))))))))))) + (b * (18201264 + (b * (5570864 + (b * (859916 + (b * (72040 + (b * (3140 + (56 * b))))))))))))) + (b * (253836000 + (b * (90793896 + (b * (17197340 + (b * (1892540 + (b * (122100 + (b * (4300 + (64 * b))))))))))))))) + (b * (1715536584 + (b * (701450964 + (b * (157226172 + (b * (21396292 + (b * (1823704 + (b * (95524 + (b * (2820 + (36 * b))))))))))))))))) + (b * (4513741200 + (b * (2075967792 + (b * (537119676 + (b * (87026172 + (b * (9213328 + (b * (639880 + (b * (28188 + (b * (716 + (8 * b)))))))))))))))))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    have hp : 0 < -(recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b)) := by
      rw [he]
      positivity
    linarith only [hp]
  have hn : ((recurrenceQ3N (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b))+(recurrenceR3N (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceQ3D (3 + a) (17 + (2 * b)) (6 + b))-(recurrenceQ3D (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b))) < 0 := by
    have he : -((recurrenceQ3N (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b))+(recurrenceR3N (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceQ3D (3 + a) (17 + (2 * b)) (6 + b))-(recurrenceQ3D (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b))) = (795705482880 + (a * (495241610112 + (a * (97749307008 + (a * (8981816832 + (a * (424586880 + (a * (10014336 + (a * (93312 + (b * (106704 + (b * (43446 + (b * (8561 + (b * (889 + (b * (47 + b)))))))))))) + (b * (11727120 + (b * (5222662 + (b * (1196281 + (b * (155777 + (b * (11695 + (b * (473 + (8 * b))))))))))))))) + (b * (511476912 + (b * (246135972 + (b * (63667202 + (b * (9846868 + (b * (942339 + (b * (54879 + (b * (1787 + (25 * b))))))))))))))))) + (b * (11148913536 + (b * (5738989868 + (b * (1641538938 + (b * (291067516 + (b * (33441649 + (b * (2503127 + (b * (118159 + (b * (3201 + (38 * b))))))))))))))))))) + (b * (124802499600 + (b * (68016430014 + (b * (21132680941 + (b * (4181702223 + (b * (553872746 + (b * (49933396 + (b * (3034533 + (b * (119235 + (b * (2740 + (28 * b))))))))))))))))))))) + (b * (645397053552 + (b * (366967179918 + (b * (121293984525 + (b * (26051455747 + (b * (3833313600 + (b * (395456428 + (b * (28662553 + (b * (1432559 + (b * (47074 + (b * (916 + (8 * b))))))))))))))))))))))) + (b * (1027606288752 + (b * (584872772904 + (b * (194908442400 + (b * (42441535332 + (b * (6360398468 + (b * (670940256 + (b * (49905704 + (b * (2568628 + (b * (87220 + (b * (1760 + (16 * b)))))))))))))))))))))) := by
      dsimp [recurrenceQ1N, recurrenceQ1D, recurrenceR1N, recurrenceR1D, recurrenceR3N, recurrenceR3D, recurrenceQ3N, recurrenceQ3D]
      ring
    have hp : 0 < -((recurrenceQ3N (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b))+(recurrenceR3N (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceQ3D (3 + a) (17 + (2 * b)) (6 + b))-(recurrenceQ3D (3 + a) (17 + (2 * b)) (6 + b))*(recurrenceR3D (3 + a) (17 + (2 * b)) (6 + b))) := by
      rw [he]
      positivity
    linarith only [hp]
  exact affine_gt_one_of_negative_denominator hq hr hn

end SparsePaving
