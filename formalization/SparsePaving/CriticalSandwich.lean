-- Generated from the manuscript's single diagonal and corank recurrence.
import SparsePaving.CriticalRecurrences
namespace SparsePaving
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def criticalMu (q : ℚ) : ℚ :=
  (q+3)*(3*q-1)*(4*q+7)/(24*(q+1)*(3*q+5))

theorem diagonalf2_neg (q : ℚ) (hq : 0 ≤ q) : diagonalf2 q < 0 := by
  unfold diagonalf2
  apply div_neg_of_neg_of_pos
  · have : 0 < (3+q)^2*(5+2*q)^2*(1+q)*(9+4*q) := by positivity
    nlinarith only [this]
  · positivity

def criticalBridgeStep2Q (q : ℚ) : ℚ := ((3 + q) * (7 + (4 * q))) / ((5 + (3 * q)) * (5 + (4 * q)))

theorem criticalBridgeStep2Q_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQm (q+2) (3*q+2) q = criticalBridgeStep2Q q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceQmD (q+2) (3*q+2) q = (25 + (q * (35 + (12 * q)))) := by
    unfold recurrenceQmD
    ring
  unfold recurrenceQm
  rw [hd]
  unfold recurrenceQmN criticalBridgeStep2Q
  field_simp (disch := positivity)
  ring

def criticalBridgeStep2R (q : ℚ) : ℚ := ((3 + q) * (7 + (4 * q)) * (1 + (3 * (q ^ 2)) + (5 * q))) / (6 * (1 + q) * (5 + (3 * q)) * (5 + (4 * q)))

theorem criticalBridgeStep2R_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceRm (q+2) (3*q+2) q = criticalBridgeStep2R q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceRmD (q+2) (3*q+2) q = (q * (7200 + (q * (32880 + (q * (61776 + (q * (61104 + (q * (33552 + (q * (9696 + (1152 * q))))))))))))) := by
    unfold recurrenceRmD
    ring
  unfold recurrenceRm
  rw [hd]
  unfold recurrenceRmN criticalBridgeStep2R
  field_simp (disch := positivity)
  ring

def criticalBridgeStep3Q (q : ℚ) : ℚ := (8 + (2 * q)) / (9 + (6 * q))

theorem criticalBridgeStep3Q_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQm (q+3) (3*q+2) q = criticalBridgeStep3Q q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceQmD (q+3) (3*q+2) q = (36 + (q * (42 + (12 * q)))) := by
    unfold recurrenceQmD
    ring
  unfold recurrenceQm
  rw [hd]
  unfold recurrenceQmN criticalBridgeStep3Q
  field_simp (disch := positivity)
  ring

def criticalBridgeStep3R (q : ℚ) : ℚ := ((4 + q) * (3 + (10 * (q ^ 2)) + (19 * q))) / (9 * (3 + (2 * q)) * (5 + (2 * q)))

theorem criticalBridgeStep3R_eq (q : ℚ) (hq : 2 ≤ q) :
    recurrenceRm (q+3) (3*q+2) q = criticalBridgeStep3R q := by
  have hq0 : 0 < q := by linarith
  have hd : recurrenceRmD (q+3) (3*q+2) q = (q * (25920 + (q * (96768 + (q * (147600 + (q * (117936 + (q * (52128 + (q * (12096 + (1152 * q))))))))))))) := by
    unfold recurrenceRmD
    ring
  unfold recurrenceRm
  rw [hd]
  unfold recurrenceRmN criticalBridgeStep3R
  field_simp (disch := positivity)
  ring

theorem critical_negative_upper_residual (q : ℚ) (hq : 0 ≤ q) :
    diagonalg2 q-(3/8)*diagonalf2 q = -(136575 + ((q - 2) * (163955 + ((q - 2) * (77993 + ((q - 2) * (18393 + ((q - 2) * (2152 + (100 * (q - 2))))))))))) / (5040 + (q * (21144 + (q * (31152 + (q * (21288 + (q * (6912 + (864 * q)))))))))) := by
  unfold diagonalg2 diagonalf2
  field_simp (disch := positivity)
  ring

theorem critical_negative_lower_residual (q : ℚ) (hq : 0 ≤ q) :
    diagonalg2 q+3/8 = (36720 + ((q - 2) * (128983 + ((q - 2) * (110562 + ((q - 2) * (40177 + ((q - 2) * (6702 + (424 * (q - 2))))))))))) / (8400 + (q * (36360 + (q * (55872 + (q * (39768 + (q * (13392 + (1728 * q)))))))))) := by
  unfold diagonalg2
  field_simp (disch := positivity)
  ring

theorem critical_negative_upper_residual_neg (q : ℚ) (hq : 2 ≤ q) :
    diagonalg2 q-(3/8)*diagonalf2 q < 0 := by
  have hq0 : 0 ≤ q := by linarith
  have hq2 : 0 ≤ q-2 := by linarith
  rw [critical_negative_upper_residual q hq0]
  apply div_neg_of_neg_of_pos
  · exact neg_neg_of_pos (by positivity)
  · positivity

/-- The quartic I in the lower bound for β(i). -/
def criticalI (i : ℚ) : ℚ :=
  106*i^4 + 377*i^3 + 32*i^2 - 965*i - 750

theorem critical_negative_lower_factored (i : ℚ) (hi : 0 ≤ i) :
    diagonalg2 i + 3/8 = (4*i+9)*criticalI i /
      (24*(i+2)*(2*i+1)*(3*i+5)*(3*i+7)*(4*i+5)) := by
  rw [critical_negative_lower_residual i hi]
  unfold criticalI
  field_simp (disch := positivity)
  ring

theorem criticalI_pos (i : ℚ) (hi : 2 ≤ i) : 0 < criticalI i := by
  have he : criticalI i =
      106*(i-2)^4 + 1225*(i-2)^3 + 4838*(i-2)^2 + 7079*(i-2) + 2160 := by
    unfold criticalI
    ring
  rw [he]
  have hx : 0 ≤ i-2 := by linarith
  positivity

theorem critical_negative_lower_residual_pos (q : ℚ) (hq : 2 ≤ q) :
    0 < diagonalg2 q+3/8 := by
  have hq0 : 0 ≤ q := by linarith
  rw [critical_negative_lower_factored q hq0]
  have hp := criticalI_pos q hq
  positivity

theorem critical_bridge_identity (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQm (q+2) (3*q+2) q * (-3/8) + recurrenceRm (q+2) (3*q+2) q =
      criticalMu q := by
  rw [criticalBridgeStep2Q_eq q hq, criticalBridgeStep2R_eq q hq]
  have hq0 : 0 ≤ q := by linarith
  unfold criticalBridgeStep2Q criticalBridgeStep2R criticalMu
  field_simp (disch := positivity)
  ring

theorem critical_bridge_sharp_residual (q : ℚ) (hq : 0 ≤ q) :
    criticalMu q - (4*q+7)/(6*(q+1)) = (207 + ((q - 4) * (496 + ((q - 4) * (149 + (12 * (q - 4))))))) / (120 + (q * (192 + (72 * q)))) := by
  unfold criticalMu
  field_simp (disch := positivity)
  ring

theorem critical_bridge_sharp (q : ℚ) (hq : 4 ≤ q) :
    (4*q+7)/(6*(q+1)) < criticalMu q := by
  have hq0 : 0 ≤ q := by linarith
  have hqx : 0 ≤ q-4 := by linarith
  have hp : 0 < criticalMu q - (4*q+7)/(6*(q+1)) := by
    rw [critical_bridge_sharp_residual q hq0]
    positivity
  linarith only [hp]

theorem critical_bridge_gt_one_residual (q : ℚ) (hq : 0 ≤ q) :
    criticalMu q - 1 = (144 + ((q - 5) * (562 + ((q - 5) * (161 + (12 * (q - 5))))))) / (120 + (q * (192 + (72 * q)))) := by
  unfold criticalMu
  field_simp (disch := positivity)
  ring

theorem critical_bridge_gt_one (q : ℚ) (hq : 5 ≤ q) :
    1 < criticalMu q := by
  have hq0 : 0 ≤ q := by linarith
  have hqx : 0 ≤ q-5 := by linarith
  have hp : 0 < criticalMu q - 1 := by
    rw [critical_bridge_gt_one_residual q hq0]
    positivity
  linarith only [hp]

theorem critical_two_step_residual (q : ℚ) (hq : 2 ≤ q) :
    recurrenceQm (q+3) (3*q+2) q * criticalMu q +
      recurrenceRm (q+3) (3*q+2) q - 1 =
        (3186 + ((q - 2) * (14133 + ((q - 2) * (12548 + ((q - 2) * (4599 + ((q - 2) * (766 + (48 * (q - 2))))))))))) / (900 + (q * (2400 + (q * (2316 + (q * (960 + (144 * q)))))))) := by
  rw [criticalBridgeStep3Q_eq q hq, criticalBridgeStep3R_eq q hq]
  have hq0 : 0 ≤ q := by linarith
  unfold criticalBridgeStep3Q criticalBridgeStep3R criticalMu
  field_simp (disch := positivity)
  ring

theorem critical_two_step_gt_one (q : ℚ) (hq : 2 ≤ q) :
    1 < recurrenceQm (q+3) (3*q+2) q * criticalMu q +
      recurrenceRm (q+3) (3*q+2) q := by
  have hq0 : 0 ≤ q := by linarith
  have hq2 : 0 ≤ q-2 := by linarith
  have hp : 0 < recurrenceQm (q+3) (3*q+2) q * criticalMu q +
      recurrenceRm (q+3) (3*q+2) q - 1 := by
    rw [critical_two_step_residual q hq]
    positivity
  linarith only [hp]

end SparsePaving
