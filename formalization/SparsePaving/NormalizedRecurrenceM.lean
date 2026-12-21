import SparsePaving.Normalization
import SparsePaving.RecurrenceFactors

namespace SparsePaving

set_option maxRecDepth 16384

def differenceTransferM (m d i : ℚ) : ℚ :=
  recurrenceP3 m d i / (i*(d-i)*(i+1)*(d-i-1)*(i+m+2)*(d-i+m+1))

def normalizationRatioM (m d : ℚ) : ℚ :=
  (d+m+1)*(d+m+2)/((m+1)*(d+m+3))

set_option maxHeartbeats 2000000 in
theorem uniformDifference_succ_m (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    deltaI (uniformCoeff (m+1) d) i =
      ((d : ℚ)+m+2)/(d-i+m+1)*deltaI (uniformCoeff m d) i +
      differenceTransferM m d i * summandProduct m d i := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  unfold deltaI
  rw [uniformCoeff_succ_m_product m d (i+1) (by omega) (by omega),
    uniformCoeff_succ_m_product m d i hi (by omega)]
  simp only [uniformCoeff_succ_i m d i hi hd, summandProduct_succ_i m d i hi hd]
  unfold differenceTransferM indexBoundaryFactor
  push_cast
  field_simp (disch := linarith only [hiq, hdq, hm0])
  unfold recurrenceP3
  ring

theorem normalizedDifference_mul (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    deltaI (uniformCoeff m d) i = lambdaMax m d * delta d i * normalizedDifference m d i := by
  unfold normalizedDifference
  have hL := ne_of_gt (lambdaMax_pos m d)
  have hD := delta_ne_zero d i hi hd
  field_simp

theorem normalizationRatioM_pos (m d : ℕ) : 0 < normalizationRatioM m d := by
  unfold normalizationRatioM
  positivity

theorem transferM_Q (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    (((d : ℚ)+m+2)/(d-i+m+1))/normalizationRatioM m d = recurrenceQ3 m d i := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  unfold normalizationRatioM recurrenceQ3 recurrenceQ3N recurrenceQ3D
  field_simp (disch := linarith only [hiq, hdq, hm0])
  ring

theorem transferM_R (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    differenceTransferM m d i * normalizedProduct m d i / normalizationRatioM m d =
      recurrenceR3 m d i := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hQ := signQuartic_ne_zero d i hi hd
  rw [recurrenceR3_factored]
  unfold differenceTransferM normalizedProduct normalizationRatioM
  generalize hquartic : signQuartic (d : ℚ) i = q at *
  field_simp (disch := first | exact hQ | linarith only [hiq, hdq, hm0])
  ring

/-- The corank recurrence for b, using the coefficients in the proof of `prop:b-rec`. -/
theorem normalizedDifference_succ_m (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    normalizedDifference (m+1) d i = recurrenceQ3 m d i * normalizedDifference m d i +
      recurrenceR3 m d i := by
  have hL := ne_of_gt (lambdaMax_pos m d)
  have hD := delta_ne_zero d i hi hd
  have hR := ne_of_gt (normalizationRatioM_pos m d)
  have hnext : lambdaMax (m+1) d = lambdaMax m d * normalizationRatioM m d := by
    rw [lambdaMax_succ_m]
    unfold normalizationRatioM
    ring
  change deltaI (uniformCoeff (m+1) d) i / (lambdaMax (m+1) d * delta d i) = _
  rw [uniformDifference_succ_m m d i hi hd, normalizedDifference_mul m d i hi hd,
    summandProduct_eq_normalized m d i hi hd, hnext]
  calc
    _ = ((((d : ℚ)+m+2)/(d-i+m+1))/normalizationRatioM m d)*normalizedDifference m d i +
        differenceTransferM m d i * normalizedProduct m d i / normalizationRatioM m d := by
      field_simp
    _ = _ := by rw [transferM_Q m d i hi hd, transferM_R m d i hi hd]

end SparsePaving
