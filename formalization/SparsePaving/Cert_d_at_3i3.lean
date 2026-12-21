import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_d_at_3i3 (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 < recurrenceQd (4 + a) (12 + (3 * b)) (3 + b) + recurrenceRd (4 + a) (12 + (3 * b)) (3 + b) := by
  have hq : 0 < (recurrenceQdD (4 + a) (12 + (3 * b)) (3 + b)) := by
    have he : recurrenceQdD (4 + a) (12 + (3 * b)) (3 + b) = (2948820 + (a * (384090 + (a * (12390 + (b * (11303 + (b * (3835 + (b * (574 + (32 * b))))))))) + (b * (412343 + (b * (175400 + (b * (36969 + (b * (3862 + (160 * b))))))))))) + (b * (3631754 + (b * (1846098 + (b * (495890 + (b * (74250 + (b * (5876 + (192 * b)))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hr : 0 < (recurrenceRdD (4 + a) (12 + (3 * b)) (3 + b)) := by
    have he : recurrenceRdD (4 + a) (12 + (3 * b)) (3 + b) = (94362240 + (a * (37566480 + (a * (5373720 + (a * (325680 + (a * (7080 + (b * (4436 + (b * (924 + (64 * b))))))) + (b * (253616 + (b * (73556 + (b * (9412 + (448 * b))))))))) + (b * (4981164 + (b * (1833084 + (b * (334660 + (b * (30300 + (1088 * b))))))))))) + (b * (40253296 + (b * (17839980 + (b * (4185236 + (b * (548068 + (b * (37980 + (1088 * b))))))))))))) + (b * (114531088 + (b * (59166328 + (b * (16862800 + (b * (2863456 + (b * (289696 + (b * (16168 + (384 * b)))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hn : 0 < ((recurrenceQdN (4 + a) (12 + (3 * b)) (3 + b))*(recurrenceRdD (4 + a) (12 + (3 * b)) (3 + b))+(recurrenceRdN (4 + a) (12 + (3 * b)) (3 + b))*(recurrenceQdD (4 + a) (12 + (3 * b)) (3 + b))-(recurrenceQdD (4 + a) (12 + (3 * b)) (3 + b))*(recurrenceRdD (4 + a) (12 + (3 * b)) (3 + b))) := by
    have he : (recurrenceQdN (4 + a) (12 + (3 * b)) (3 + b))*(recurrenceRdD (4 + a) (12 + (3 * b)) (3 + b))+(recurrenceRdN (4 + a) (12 + (3 * b)) (3 + b))*(recurrenceQdD (4 + a) (12 + (3 * b)) (3 + b))-(recurrenceQdD (4 + a) (12 + (3 * b)) (3 + b))*(recurrenceRdD (4 + a) (12 + (3 * b)) (3 + b)) = (127911318998400 + (a * (93050355081600 + (a * (22981259235600 + (a * (2648911447800 + (a * (155956717800 + (a * (4533784200 + (a * (51294600 + (b * (106241640 + (b * (93947054 + (b * (46562802 + (b * (14197650 + (b * (2734182 + (b * (325392 + (b * (21912 + (640 * b))))))))))))))))) + (b * (9790107480 + (b * (9247070438 + (b * (5025318122 + (b * (1734532762 + (b * (394829390 + (b * (59330512 + (b * (5679848 + (b * (314528 + (7680 * b))))))))))))))))))) + (b * (352857281520 + (b * (355238106222 + (b * (209753530776 + (b * (80501854380 + (b * (20996543104 + (b * (3770903222 + (b * (460659880 + (b * (36645560 + (b * (1714624 + (35840 * b))))))))))))))))))))) + (b * (6283839715320 + (b * (6717803306242 + (b * (4273552854338 + (b * (1798001308744 + (b * (525439931884 + (b * (108855044618 + (b * (15989553154 + (b * (1632174724 + (b * (110278136 + (b * (4438864 + (80640 * b))))))))))))))))))))))) + (b * (57003994115640 + (b * (64341046367884 + (b * (43697626756466 + (b * (19888498056256 + (b * (6390718814006 + (b * (1486548175780 + (b * (252202282838 + (b * (30970532424 + (b * (2684380194 + (b * (155862456 + (b * (5442216 + (86400 * b))))))))))))))))))))))))) + (b * (239547584509440 + (b * (282633933055584 + (b * (202303867624312 + (b * (97982920720404 + (b * (33898865316104 + (b * (8615521469508 + (b * (1627972288296 + (b * (228590046732 + (b * (23542059896 + (b * (1727175084 + (b * (85396960 + (b * (2547216 + (34560 * b))))))))))))))))))))))))))) + (b * (335135821980960 + (b * (403681686622176 + (b * (295946908084904 + (b * (147313454550504 + (b * (52571032829752 + (b * (13836446361672 + (b * (2719203993768 + (b * (398999615352 + (b * (43171672264 + (b * (3347854392 + (b * (176194448 + (b * (5640384 + (82944 * b)))))))))))))))))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  exact affine_gt_one_of_positive_denominators hq hr hn

end SparsePaving
