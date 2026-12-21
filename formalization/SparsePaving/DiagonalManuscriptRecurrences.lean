-- Generated from the current manuscript's five normalized shifts.
import SparsePaving.NormalizedRecurrenceI
import SparsePaving.DiagonalData

namespace SparsePaving
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def manuscriptStep2_1Q (q : ℚ) : ℚ := (42 + (q * (87 + (q * (57 + (12 * q)))))) / (200 + (q * (705 + (q * (891 + (q * (484 + (96 * q))))))))

theorem manuscriptStep2_1Q_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQ1 (q+2) (3*q+2) q = manuscriptStep2_1Q q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceQ1D (q+2) (3*q+2) q = (q * (800 + (q * (3220 + (q * (4974 + (q * (3718 + (q * (1352 + (192 * q))))))))))) := by
    unfold recurrenceQ1D
    ring
  unfold recurrenceQ1
  rw [hd]
  unfold recurrenceQ1N manuscriptStep2_1Q
  field_simp (disch := positivity)
  ring

def manuscriptStep2_1R (q : ℚ) : ℚ := (364 + (q * (1300 + (q * (1779 + (q * (1178 + (q * (380 + (48 * q)))))))))) / (400 + (q * (1410 + (q * (1782 + (q * (968 + (192 * q))))))))

theorem manuscriptStep2_1R_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceR1 (q+2) (3*q+2) q = manuscriptStep2_1R q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceR1D (q+2) (3*q+2) q = (9600 + (q * (54640 + (q * (130488 + (q * (169856 + (q * (130376 + (q * (59088 + (q * (14656 + (1536 * q)))))))))))))) := by
    unfold recurrenceR1D
    ring
  unfold recurrenceR1
  rw [hd]
  unfold recurrenceR1N manuscriptStep2_1R
  field_simp (disch := positivity)
  ring

def manuscriptAccum2_1Q (q : ℚ) : ℚ := (42 + (q * (87 + (q * (57 + (12 * q)))))) / (200 + (q * (705 + (q * (891 + (q * (484 + (96 * q))))))))

def manuscriptAccum2_1R (q : ℚ) : ℚ := (364 + (q * (1300 + (q * (1779 + (q * (1178 + (q * (380 + (48 * q)))))))))) / (400 + (q * (1410 + (q * (1782 + (q * (968 + (192 * q))))))))

theorem manuscriptCompose2_1 (q : ℚ) (hq : 2 ≤ q) (v : ℚ) :
    manuscriptStep2_1Q q * (1 * v + 0) + manuscriptStep2_1R q =
      manuscriptAccum2_1Q q * v + manuscriptAccum2_1R q := by
  have hq0 : 0 < q := by linarith
  unfold manuscriptStep2_1Q manuscriptStep2_1R manuscriptAccum2_1Q manuscriptAccum2_1R
  field_simp (disch := positivity)
  ring

def manuscriptStep2_2Q (q : ℚ) : ℚ := (240 + (q * (686 + (q * (646 + (q * (244 + (32 * q)))))))) / (405 + (q * (1575 + (q * (2004 + (q * (1044 + (192 * q))))))))

theorem manuscriptStep2_2Q_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQ1 (q+2) (3*q+3) q = manuscriptStep2_2Q q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceQ1D (q+2) (3*q+3) q = (3240 + (q * (15840 + (q * (29442 + (q * (27534 + (q * (13896 + (q * (3624 + (384 * q)))))))))))) := by
    unfold recurrenceQ1D
    ring
  unfold recurrenceQ1
  rw [hd]
  unfold recurrenceQ1N manuscriptStep2_2Q
  field_simp (disch := positivity)
  ring

def manuscriptStep2_2R (q : ℚ) : ℚ := (300 + (q * (610 + (q * (466 + (q * (158 + (20 * q)))))))) / (405 + (q * (765 + (q * (474 + (96 * q))))))

theorem manuscriptStep2_2R_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceR1 (q+2) (3*q+3) q = manuscriptStep2_2R q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceR1D (q+2) (3*q+3) q = (77760 + (q * (354240 + (q * (683568 + (q * (724800 + (q * (456336 + (q * (170688 + (q * (35136 + (3072 * q)))))))))))))) := by
    unfold recurrenceR1D
    ring
  unfold recurrenceR1
  rw [hd]
  unfold recurrenceR1N manuscriptStep2_2R
  field_simp (disch := positivity)
  ring

def manuscriptAccum2_2Q (q : ℚ) : ℚ := (420 + (q * (1178 + (q * (1264 + (q * (654 + (q * (164 + (16 * q)))))))))) / (3375 + (q * (17850 + (q * (36695 + (q * (38380 + (q * (21796 + (q * (6416 + (768 * q))))))))))))

def manuscriptAccum2_2R (q : ℚ) : ℚ := (4320 + (q * (21418 + (q * (43271 + (q * (46873 + (q * (29666 + (q * (11032 + (q * (2240 + (192 * q)))))))))))))) / (3375 + (q * (17850 + (q * (36695 + (q * (38380 + (q * (21796 + (q * (6416 + (768 * q))))))))))))

theorem manuscriptCompose2_2 (q : ℚ) (hq : 2 ≤ q) (v : ℚ) :
    manuscriptStep2_2Q q * (manuscriptAccum2_1Q q * v + manuscriptAccum2_1R q) + manuscriptStep2_2R q =
      manuscriptAccum2_2Q q * v + manuscriptAccum2_2R q := by
  have hq0 : 0 < q := by linarith
  unfold manuscriptStep2_2Q manuscriptStep2_2R manuscriptAccum2_2Q manuscriptAccum2_2R manuscriptAccum2_1Q manuscriptAccum2_1R
  field_simp (disch := positivity)
  ring

def manuscriptStep2_3Q (q : ℚ) : ℚ := (4860 + (q * (10935 + (q * (9498 + (q * (3991 + (q * (812 + (64 * q)))))))))) / (7056 + (q * (19845 + (q * (21426 + (q * (11217 + (q * (2868 + (288 * q))))))))))

theorem manuscriptStep2_3Q_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQ1 (q+2) (3*q+4) q = manuscriptStep2_3Q q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceQ1D (q+2) (3*q+4) q = (28224 + (q * (93492 + (q * (125394 + (q * (87720 + (q * (33906 + (q * (6888 + (576 * q)))))))))))) := by
    unfold recurrenceQ1D
    ring
  unfold recurrenceQ1
  rw [hd]
  unfold recurrenceQ1N manuscriptStep2_3Q
  field_simp (disch := positivity)
  ring

def manuscriptStep2_3R (q : ℚ) : ℚ := (13770 + (q * (37035 + (q * (41523 + (q * (24840 + (q * (8360 + (q * (1500 + (112 * q)))))))))))) / (21168 + (q * (52479 + (q * (51489 + (q * (25014 + (q * (6024 + (576 * q))))))))))

theorem manuscriptStep2_3R_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceR1 (q+2) (3*q+4) q = manuscriptStep2_3R q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceR1D (q+2) (3*q+4) q = (338688 + (q * (1347696 + (q * (2252664 + (q * (2055792 + (q * (1108632 + (q * (353904 + (q * (62016 + (4608 * q)))))))))))))) := by
    unfold recurrenceR1D
    ring
  unfold recurrenceR1
  rw [hd]
  unfold recurrenceR1N manuscriptStep2_3R
  field_simp (disch := positivity)
  ring

def manuscriptAccum2_3Q (q : ℚ) : ℚ := (6480 + (q * (14652 + (q * (13674 + (q * (6740 + (q * (1850 + (q * (268 + (16 * q)))))))))))) / (75600 + (q * (401265 + (q * (839808 + (q * (921999 + (q * (581484 + (q * (212484 + (q * (41904 + (3456 * q))))))))))))))

def manuscriptAccum2_3R (q : ℚ) : ℚ := (38610 + (q * (201399 + (q * (432227 + (q * (507572 + (q * (360513 + (q * (159691 + (q * (43288 + (q * (6588 + (432 * q)))))))))))))))) / (25200 + (q * (142155 + (q * (318921 + (q * (374655 + (q * (251391 + (q * (97062 + (q * (20088 + (1728 * q))))))))))))))

theorem manuscriptCompose2_3 (q : ℚ) (hq : 2 ≤ q) (v : ℚ) :
    manuscriptStep2_3Q q * (manuscriptAccum2_2Q q * v + manuscriptAccum2_2R q) + manuscriptStep2_3R q =
      manuscriptAccum2_3Q q * v + manuscriptAccum2_3R q := by
  have hq0 : 0 < q := by linarith
  unfold manuscriptStep2_3Q manuscriptStep2_3R manuscriptAccum2_3Q manuscriptAccum2_3R manuscriptAccum2_2Q manuscriptAccum2_2R
  field_simp (disch := positivity)
  ring

def manuscriptStep2_4Q (q : ℚ) : ℚ := (15 + (q * (11 + (2 * q)))) / (32 + (q * (28 + (6 * q))))

theorem manuscriptStep2_4Q_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQ3 (q+2) (3*q+5) q = manuscriptStep2_4Q q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceQ3D (q+2) (3*q+5) q = (64 + (q * (56 + (12 * q)))) := by
    unfold recurrenceQ3D
    ring
  unfold recurrenceQ3
  rw [hd]
  unfold recurrenceQ3N manuscriptStep2_4Q
  field_simp (disch := positivity)
  ring

def manuscriptStep2_4R (q : ℚ) : ℚ := (3150 + (q * (5925 + (q * (4466 + (q * (1685 + (q * (318 + (24 * q)))))))))) / (4608 + (q * (7776 + (q * (4908 + (q * (1374 + (144 * q))))))))

theorem manuscriptStep2_4R_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceR3 (q+2) (3*q+5) q = manuscriptStep2_4R q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceR3D (q+2) (3*q+5) q = (1769472 + (q * (7704576 + (q * (14418432 + (q * (15184128 + (q * (9860736 + (q * (4049856 + (q * (1028544 + (q * (147840 + (9216 * q)))))))))))))))) := by
    unfold recurrenceR3D
    ring
  unfold recurrenceR3
  rw [hd]
  unfold recurrenceR3N manuscriptStep2_4R
  field_simp (disch := positivity)
  ring

def manuscriptAccum2_4Q (q : ℚ) : ℚ := (24300 + (q * (60615 + (q * (64503 + (q * (37953 + (q * (13333 + (q * (2796 + (q * (324 + (16 * q)))))))))))))) / (604800 + (q * (3436920 + (q * (7922259 + (q * (9895416 + (q * (7417869 + (q * (3444324 + (q * (972684 + (q * (153360 + (10368 * q))))))))))))))))

def manuscriptAccum2_4R (q : ℚ) : ℚ := (1130400 + (q * (7144320 + (q * (19286039 + (q * (29636545 + (q * (28925125 + (q * (18832465 + (q * (8315440 + (q * (2466082 + (q * (471224 + (q * (52488 + (2592 * q)))))))))))))))))))) / (806400 + (q * (5254560 + (q * (14337012 + (q * (21771678 + (q * (20448378 + (q * (12392862 + (q * (4868898 + (q * (1200132 + (q * (168912 + (10368 * q))))))))))))))))))

theorem manuscriptCompose2_4 (q : ℚ) (hq : 2 ≤ q) (v : ℚ) :
    manuscriptStep2_4Q q * (manuscriptAccum2_3Q q * v + manuscriptAccum2_3R q) + manuscriptStep2_4R q =
      manuscriptAccum2_4Q q * v + manuscriptAccum2_4R q := by
  have hq0 : 0 < q := by linarith
  unfold manuscriptStep2_4Q manuscriptStep2_4R manuscriptAccum2_4Q manuscriptAccum2_4R manuscriptAccum2_3Q manuscriptAccum2_3R
  field_simp (disch := positivity)
  ring

def manuscriptStep2_5Q (q : ℚ) : ℚ := (-384 + (q * (-840 + (q * (-637 + (q * (-205 + (-24 * q)))))))) / (24 + (q * (26 + (q * (9 + q)))))

theorem manuscriptStep2_5Q_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQ2 (q+2+1) (3*q+5) q = manuscriptStep2_5Q q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceQ2D (q+2+1) (3*q+5) q = (864 + (q * (2520 + (q * (2904 + (q * (1710 + (q * (546 + (q * (90 + (6 * q)))))))))))) := by
    unfold recurrenceQ2D
    ring
  unfold recurrenceQ2
  rw [hd]
  unfold recurrenceQ2N manuscriptStep2_5Q
  field_simp (disch := positivity)
  ring

def manuscriptStep2_5R (q : ℚ) : ℚ := (1020 + (q * (2353 + (q * (2123 + (q * (943 + (q * (207 + (18 * q)))))))))) / (48 + (q * (60 + (q * (24 + (3 * q))))))

theorem manuscriptStep2_5R_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceR2 (q+2+1) (3*q+5) q = manuscriptStep2_5R q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceR2D (q+2+1) (3*q+5) q = (17280 + (q * (63072 + (q * (95424 + (q * (77784 + (q * (36960 + (q * (10248 + (q * (1536 + (96 * q)))))))))))))) := by
    unfold recurrenceR2D
    ring
  unfold recurrenceR2
  rw [hd]
  unfold recurrenceR2N manuscriptStep2_5R
  field_simp (disch := positivity)
  ring

def manuscriptAccum2_5Q (q : ℚ) : ℚ := (-2025 + (q * (-5895 + (q * (-6819 + (q * (-4069 + (q * (-1332 + (q * (-228 + (-16 * q)))))))))))) / (3150 + (q * (15735 + (q * (30042 + (q * (28881 + (q * (14964 + (q * (3996 + (432 * q))))))))))))

def manuscriptAccum2_5R (q : ℚ) : ℚ := (-2475 + (q * (-6330 + (q * (-6131 + (q * (-2848 + (q * (-640 + (-56 * q)))))))))) / (2100 + (q * (9090 + (q * (13968 + (q * (9942 + (q * (3348 + (432 * q))))))))))

theorem manuscriptCompose2_5 (q : ℚ) (hq : 2 ≤ q) (v : ℚ) :
    manuscriptStep2_5Q q * (manuscriptAccum2_4Q q * v + manuscriptAccum2_4R q) + manuscriptStep2_5R q =
      manuscriptAccum2_5Q q * v + manuscriptAccum2_5R q := by
  have hq0 : 0 < q := by linarith
  unfold manuscriptStep2_5Q manuscriptStep2_5R manuscriptAccum2_5Q manuscriptAccum2_5R manuscriptAccum2_4Q manuscriptAccum2_4R
  field_simp (disch := positivity)
  ring

theorem manuscriptAccum2_final (q : ℚ) (hq : 2 ≤ q) (v : ℚ) :
    manuscriptAccum2_5Q q * v + manuscriptAccum2_5R q = diagonalf2 q * v + diagonalg2 q := by
  have hq0 : 0 < q := by linarith
  unfold manuscriptAccum2_5Q manuscriptAccum2_5R diagonalf2 diagonalg2
  field_simp (disch := positivity)
  ring

theorem manuscript_diagonal_recurrence2 (q : ℕ) (hq : 2 ≤ q) :
    normalizedDifference (q+1+2) (3*(q+1)+2) (q+1) =
      diagonalf2 q * normalizedDifference (q+2) (3*q+2) q + diagonalg2 q := by
  have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hs1 : normalizedDifference (q+2) (3*q+3) (q) =
      recurrenceQ1 (q+2 : ℚ) (3*q+2) q * normalizedDifference (q+2) (3*q+2) (q) +
      recurrenceR1 (q+2 : ℚ) (3*q+2) q := by
    convert normalizedDifference_succ_d (q+2) (3*q+2) q (by omega) (by omega) using 1
    push_cast
    ring
  rw [manuscriptStep2_1Q_eq q hqq, manuscriptStep2_1R_eq q hqq] at hs1
  have h1 : normalizedDifference (q+2) (3*q+3) (q) = manuscriptAccum2_1Q q * normalizedDifference (q+2) (3*q+2) (q) + manuscriptAccum2_1R q := by
    rw [hs1]
    simpa only [one_mul, add_zero] using manuscriptCompose2_1 q hqq (normalizedDifference (q+2) (3*q+2) (q))
  have hs2 : normalizedDifference (q+2) (3*q+4) (q) =
      recurrenceQ1 (q+2 : ℚ) (3*q+3) q * normalizedDifference (q+2) (3*q+3) (q) +
      recurrenceR1 (q+2 : ℚ) (3*q+3) q := by
    convert normalizedDifference_succ_d (q+2) (3*q+3) q (by omega) (by omega) using 1
    push_cast
    ring
  rw [manuscriptStep2_2Q_eq q hqq, manuscriptStep2_2R_eq q hqq] at hs2
  have h2 : normalizedDifference (q+2) (3*q+4) (q) = manuscriptAccum2_2Q q * normalizedDifference (q+2) (3*q+2) (q) + manuscriptAccum2_2R q := by
    rw [hs2, h1]
    simpa only [one_mul, add_zero] using manuscriptCompose2_2 q hqq (normalizedDifference (q+2) (3*q+2) (q))
  have hs3 : normalizedDifference (q+2) (3*q+5) (q) =
      recurrenceQ1 (q+2 : ℚ) (3*q+4) q * normalizedDifference (q+2) (3*q+4) (q) +
      recurrenceR1 (q+2 : ℚ) (3*q+4) q := by
    convert normalizedDifference_succ_d (q+2) (3*q+4) q (by omega) (by omega) using 1
    push_cast
    ring
  rw [manuscriptStep2_3Q_eq q hqq, manuscriptStep2_3R_eq q hqq] at hs3
  have h3 : normalizedDifference (q+2) (3*q+5) (q) = manuscriptAccum2_3Q q * normalizedDifference (q+2) (3*q+2) (q) + manuscriptAccum2_3R q := by
    rw [hs3, h2]
    simpa only [one_mul, add_zero] using manuscriptCompose2_3 q hqq (normalizedDifference (q+2) (3*q+2) (q))
  have hs4 : normalizedDifference (q+2+1) (3*q+5) (q) =
      recurrenceQ3 (q+2 : ℚ) (3*q+5) q * normalizedDifference (q+2) (3*q+5) (q) +
      recurrenceR3 (q+2 : ℚ) (3*q+5) q := by
    convert normalizedDifference_succ_m (q+2) (3*q+5) q (by omega) (by omega) using 1
    push_cast
    ring
  rw [manuscriptStep2_4Q_eq q hqq, manuscriptStep2_4R_eq q hqq] at hs4
  have h4 : normalizedDifference (q+2+1) (3*q+5) (q) = manuscriptAccum2_4Q q * normalizedDifference (q+2) (3*q+2) (q) + manuscriptAccum2_4R q := by
    rw [hs4, h3]
    simpa only [one_mul, add_zero] using manuscriptCompose2_4 q hqq (normalizedDifference (q+2) (3*q+2) (q))
  have hs5 : normalizedDifference (q+2+1) (3*q+5) (q+1) =
      recurrenceQ2 (q+2+1 : ℚ) (3*q+5) q * normalizedDifference (q+2+1) (3*q+5) (q) +
      recurrenceR2 (q+2+1 : ℚ) (3*q+5) q := by
    convert normalizedDifference_succ_i (q+2+1) (3*q+5) q (by omega) (by omega) using 1
    push_cast
    ring
  rw [manuscriptStep2_5Q_eq q hqq, manuscriptStep2_5R_eq q hqq] at hs5
  have h5 : normalizedDifference (q+2+1) (3*q+5) (q+1) = manuscriptAccum2_5Q q * normalizedDifference (q+2) (3*q+2) (q) + manuscriptAccum2_5R q := by
    rw [hs5, h4]
    simpa only [one_mul, add_zero] using manuscriptCompose2_5 q hqq (normalizedDifference (q+2) (3*q+2) (q))
  have ht := h5.trans (manuscriptAccum2_final q hqq (normalizedDifference (q+2) (3*q+2) (q)))
  convert ht using 1
  congr 1

end SparsePaving
