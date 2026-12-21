import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_q1_increasing (a b c : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < recurrenceQd (4 + a) (9 + c + (3 * b)) (2 + b) := by
  have hq : 0 < (recurrenceQdD (4 + a) (9 + c + (3 * b)) (2 + b)) := by
    have he : recurrenceQdD (4 + a) (9 + c + (3 * b)) (2 + b) = (735840 + (a * (113880 + (a * (4380 + (b * (5227 + (b * (2305 + (b * (446 + (b * (32 + (16 * c))) + (c * (284 + (32 * c))))) + (c * (1797 + (c * (380 + (24 * c))))))) + (c * (4855 + (c * (1475 + (c * (183 + (8 * c))))))))) + (c * (4751 + (c * (1870 + (c * (344 + (c * (30 + c)))))))))) + (b * (157802 + (b * (86065 + (b * (23121 + (b * (3062 + (b * (160 + (80 * c))) + (c * (1900 + (192 * c))))) + (c * (17261 + (c * (3300 + (184 * c))))))) + (c * (75607 + (c * (20849 + (c * (2299 + (88 * c))))))))) + (c * (160439 + (c * (57410 + (c * (9428 + (c * (724 + (21 * c))))))))))) + (c * (132286 + (c * (58122 + (c * (12684 + (c * (1468 + (c * (86 + (2 * c))))))))))))) + (b * (1158456 + (b * (748048 + (b * (253810 + (b * (47750 + (b * (4724 + (b * (192 + (96 * c))) + (c * (2888 + (272 * c))))) + (c * (34708 + (c * (6196 + (320 * c))))))) + (c * (214971 + (c * (55361 + (c * (5650 + (200 * c))))))))) + (c * (727187 + (c * (242762 + (c * (36860 + (c * (2611 + (70 * c))))))))))) + (c * (1277506 + (c * (522692 + (c * (105315 + (c * (11217 + (c * (605 + (13 * c))))))))))))) + (c * (912048 + (c * (442066 + (c * (111163 + (c * (15854 + (c * (1292 + (c * (56 + c))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hn : 0 < (recurrenceQdN (4 + a) (9 + c + (3 * b)) (2 + b)) := by
    have he : recurrenceQdN (4 + a) (9 + c + (3 * b)) (2 + b) = (213120 + (a * (13320 + (b * (17774 + (b * (9367 + (b * (2439 + (b * (314 + (b * (16 + (16 * c))) + (c * (356 + (48 * c))))) + (c * (3093 + (c * (788 + (56 * c))))))) + (c * (13156 + (c * (4798 + (c * (669 + (32 * c))))))))) + (c * (27450 + (c * (12845 + (c * (2643 + (c * (251 + (9 * c))))))))))) + (c * (22504 + (c * (12758 + (c * (3453 + (c * (489 + (c * (35 + c)))))))))))) + (b * (324344 + (b * (203194 + (b * (67125 + (b * (12341 + (b * (1198 + (b * (48 + (48 * c))) + (c * (1340 + (160 * c))))) + (c * (15289 + (c * (3488 + (216 * c))))))) + (c * (91395 + (c * (30095 + (c * (3691 + (152 * c))))))))) + (c * (302213 + (c * (128459 + (c * (23431 + (c * (1934 + (59 * c))))))))))) + (c * (524486 + (c * (271244 + (c * (65492 + (c * (8126 + (c * (500 + (12 * c))))))))))))) + (c * (373384 + (c * (226632 + (c * (68006 + (c * (11277 + (c * (1049 + (c * (51 + c))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  exact div_pos hn hq

end SparsePaving
