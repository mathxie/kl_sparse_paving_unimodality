import SparsePaving.IndexRecurrenceData

namespace SparsePaving
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def normalizationRatioI (d i : ℚ) : ℚ :=
  (d-2*i-1)*(d-2*i-2)*(d-i+1)*signQuartic d (i+1)/
    ((i+1)*(i+3)*(d-i-3)*signQuartic d i)

theorem delta_succ_i (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+5 ≤ d) :
    delta d (i+1) = delta d i * normalizationRatioI d i := by
  rw [delta_eq_quartic d (i+1) (by omega) (by omega),delta_eq_quartic d i hi (by omega)]
  rw [choose_succ_bottom d i (by omega),show d-(i+1)=(d-i)-1 by omega,
    choose_pred_succ (d-i) (i+1) (by omega)]
  unfold normalizationRatioI
  have hQ := signQuartic_ne_zero d i hi (by omega)
  have hiq : (1:ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i:ℚ)+5 ≤ d := by exact_mod_cast hd
  push_cast [Nat.cast_sub (by omega : i ≤ d)]
  generalize hq : signQuartic (d:ℚ) i = q at *
  generalize hqnext : signQuartic (d:ℚ) (i+1) = qnext at *
  field_simp (disch := first | exact hQ | linarith only [hiq,hdq])
  ring

theorem uniformDifference_succ_i (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+5 ≤ d) :
    deltaI (uniformCoeff m d) (i+1) =
      ((i:ℚ)-d-m)/(i+2)*deltaI (uniformCoeff m d) i +
      differenceTransferI m d i*summandProduct m d i := by
  unfold deltaI
  rw [uniformCoeff_succ_i m d (i+1) (by omega) (by omega)]
  simp only [uniformCoeff_succ_i m d i hi (by omega),summandProduct_succ_i m d i hi (by omega)]
  unfold differenceTransferI indexBoundaryFactor
  have hiq : (1:ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i:ℚ)+5 ≤ d := by exact_mod_cast hd
  have hm0 : (0:ℚ) ≤ m := by positivity
  push_cast
  field_simp (disch := linarith only [hiq,hdq,hm0])
  ring

theorem transferI_Q (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+5 ≤ d) :
    (((i:ℚ)-d-m)/(i+2))/normalizationRatioI d i = recurrenceQi m d i := by
  have hiq : (1:ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i:ℚ)+5 ≤ d := by exact_mod_cast hd
  have hm0 : (0:ℚ) ≤ m := by positivity
  have hQ := signQuartic_ne_zero d i hi (by omega)
  have hQnext := signQuartic_ne_zero d (i+1) (by omega) (by omega)
  push_cast at hQnext
  have hden : recurrenceQiD m d i =
      ((i:ℚ)+2)*(d-2*i-2)*(d-2*i-1)*(d-i+1)*signQuartic d (i+1) := by
    unfold recurrenceQiD signQuartic
    ring
  unfold recurrenceQi
  rw [hden]
  unfold normalizationRatioI
  field_simp (disch := first | exact hQ | exact hQnext | linarith only [hiq,hdq,hm0])
  dsimp [recurrenceQiN,signQuartic]
  ring

theorem transferI_R (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+5 ≤ d) :
    differenceTransferI m d i * normalizedProduct m d i / normalizationRatioI d i =
      recurrenceRi m d i := by
  have hiq : (1:ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i:ℚ)+5 ≤ d := by exact_mod_cast hd
  have hm0 : (0:ℚ) ≤ m := by positivity
  have hQ := signQuartic_ne_zero d i hi (by omega)
  have hQnext := signQuartic_ne_zero d (i+1) (by omega) (by omega)
  push_cast at hQnext
  have hden : recurrenceRiD m d i =
      4*((d:ℚ)-2*i-2)*(d-2*i-1)*signQuartic d (i+1)*(i+m)*(i+m+1)*(i+m+2) := by
    unfold recurrenceRiD signQuartic
    ring
  unfold recurrenceRi
  rw [hden]
  unfold differenceTransferI normalizedProduct normalizationRatioI
  field_simp (disch := first | exact hQ | exact hQnext | linarith only [hiq,hdq,hm0])
  dsimp [recurrenceRiN,signQuartic]
  ring

theorem normalizedDifference_succ_i (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+5 ≤ d) :
    normalizedDifference m d (i+1) = recurrenceQi m d i * normalizedDifference m d i +
      recurrenceRi m d i := by
  have hL := ne_of_gt (lambdaMax_pos m d)
  have hD := delta_ne_zero d i hi (by omega)
  have hnext := delta_succ_i d i hi hd
  have hR : normalizationRatioI d i ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hnext
    exact delta_ne_zero d (i+1) (by omega) (by omega) hnext
  change deltaI (uniformCoeff m d) (i+1)/(lambdaMax m d*delta d (i+1)) = _
  rw [uniformDifference_succ_i m d i hi hd,normalizedDifference_mul m d i hi (by omega),
    summandProduct_eq_normalized m d i hi (by omega),hnext]
  calc
    _ = (((i:ℚ)-d-m)/(i+2))/normalizationRatioI d i * normalizedDifference m d i +
        differenceTransferI m d i * normalizedProduct m d i / normalizationRatioI d i := by field_simp
    _ = _ := by rw [transferI_Q m d i hi hd,transferI_R m d i hi hd]

end SparsePaving
