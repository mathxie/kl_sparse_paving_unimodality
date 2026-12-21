import SparsePaving.NormalizedRecurrenceM

namespace SparsePaving

set_option maxRecDepth 16384

theorem lambdaMax_succ_d (m d : ℕ) : lambdaMax m (d+1) =
    lambdaMax m d * ((d : ℚ)+m+1)*(d+m+2)/((d+1)*(d+m+3)) := by
  unfold lambdaMax
  have ht : m+(d+1) = (m+d)+1 := by omega
  rw [ht, choose_succ_top (m+d) m (by omega)]
  push_cast
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hd0 : (0 : ℚ) ≤ d := by positivity
  field_simp (disch := linarith only [hm0, hd0])
  ring

set_option maxHeartbeats 1000000 in
theorem delta_succ_d (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    delta (d+1) i = delta d i * ((d : ℚ)+1)*(d-i-2)*signQuartic (d+1) i /
      ((d-2*i)*(d-i+2)*signQuartic d i) := by
  rw [delta_eq_quartic (d+1) i hi (by omega), delta_eq_quartic d i hi hd]
  have hshift : d+1-i = (d-i)+1 := by omega
  rw [hshift, choose_succ_top d i (by omega), choose_succ_top (d-i) (i+1) (by omega)]
  have hQ := signQuartic_ne_zero d i hi hd
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  push_cast [Nat.cast_sub (by omega : i ≤ d)]
  field_simp (disch := first | exact hQ | linarith only [hiq, hdq])
  ring

def differenceTransferD (m d i : ℚ) : ℚ :=
  m*recurrencePd m d i / (i*(d-2*i)*(d-i)*(i+1)*(d-i-1)*(d-i+1)*(d-i+m+1))

def normalizationRatioD (m d i : ℚ) : ℚ :=
  (d+m+1)*(d+m+2)*(d-i-2)*signQuartic (d+1) i /
    ((d+m+3)*(d-2*i)*(d-i+2)*signQuartic d i)

set_option maxHeartbeats 2000000 in
theorem uniformDifference_succ_d (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    deltaI (uniformCoeff m (d+1)) i =
      ((d : ℚ)+m+2)/(d-i+m+1)*deltaI (uniformCoeff m d) i +
      differenceTransferD m d i * summandProduct m d i := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  unfold deltaI
  rw [uniformCoeff_succ_d m d (i+1) (by omega) (by omega),
    uniformCoeff_succ_d m d i hi (by omega)]
  simp only [uniformCoeff_succ_i m d i hi hd, summandProduct_succ_i m d i hi hd]
  unfold differenceTransferD indexBoundaryFactor rankBoundaryFactor
  push_cast
  field_simp (disch := linarith only [hiq, hdq, hm0])
  unfold recurrencePd
  ring

theorem normalization_succ_d (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    lambdaMax m (d+1)*delta (d+1) i = lambdaMax m d*delta d i*normalizationRatioD m d i := by
  rw [lambdaMax_succ_d, delta_succ_d d i hi hd]
  unfold normalizationRatioD
  have hQ := signQuartic_ne_zero d i hi hd
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  generalize hquartic : signQuartic (d : ℚ) i = q at *
  field_simp (disch := first | exact hQ | linarith only [hiq, hdq, hm0])

theorem transferD_Q (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    (((d : ℚ)+m+2)/(d-i+m+1))/normalizationRatioD m d i = recurrenceQd m d i := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hQ := signQuartic_ne_zero d i hi hd
  have hQnext := signQuartic_ne_zero (d+1) i hi (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one] at hQnext
  rw [recurrenceQd_factored]
  unfold normalizationRatioD
  generalize hquartic : signQuartic (d : ℚ) i = q at *
  generalize hquarticNext : signQuartic ((d : ℚ)+1) i = qnext at *
  field_simp (disch := first | exact hQ | exact hQnext | linarith only [hiq, hdq, hm0])

theorem transferD_R (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    differenceTransferD m d i * normalizedProduct m d i / normalizationRatioD m d i =
      recurrenceRd m d i := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hQ := signQuartic_ne_zero d i hi hd
  have hQnext := signQuartic_ne_zero (d+1) i hi (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one] at hQnext
  rw [recurrenceRd_factored]
  unfold differenceTransferD normalizedProduct normalizationRatioD
  generalize hquartic : signQuartic (d : ℚ) i = q at *
  generalize hquarticNext : signQuartic ((d : ℚ)+1) i = qnext at *
  field_simp (disch := first | exact hQ | exact hQnext | linarith only [hiq, hdq, hm0])
  ring

/-- The rank recurrence for b, using the coefficients in the proof of `prop:b-rec`. -/
theorem normalizedDifference_succ_d (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    normalizedDifference m (d+1) i = recurrenceQd m d i * normalizedDifference m d i +
      recurrenceRd m d i := by
  have hL := ne_of_gt (lambdaMax_pos m d)
  have hD := delta_ne_zero d i hi hd
  have hnext := normalization_succ_d m d i hi hd
  have hR : normalizationRatioD m d i ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hnext
    exact mul_ne_zero (ne_of_gt (lambdaMax_pos m (d+1)))
      (delta_ne_zero (d+1) i hi (by omega)) hnext
  change deltaI (uniformCoeff m (d+1)) i / (lambdaMax m (d+1)*delta (d+1) i) = _
  rw [uniformDifference_succ_d m d i hi hd, normalizedDifference_mul m d i hi hd,
    summandProduct_eq_normalized m d i hi hd, hnext]
  calc
    _ = ((((d : ℚ)+m+2)/(d-i+m+1))/normalizationRatioD m d i)*normalizedDifference m d i +
        differenceTransferD m d i * normalizedProduct m d i / normalizationRatioD m d i := by
      field_simp
    _ = _ := by rw [transferD_Q m d i hi hd, transferD_R m d i hi hd]

end SparsePaving
