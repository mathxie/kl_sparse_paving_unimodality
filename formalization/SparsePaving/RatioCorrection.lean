import SparsePaving.Basic

/-! The ratio in `eq:omega-ratio`, with j = d-i. Its three positive
factors are increasing in j. The two adjacent integer thresholds determine
the signs used in Lemma `lem:delta-sign`. -/
namespace SparsePaving

def correctionRatio (j i : ℚ) : ℚ :=
  (j^2-1)/(i*(i+2)) * (1-(i+1)/j) * (1-i/(j-2))

theorem correctionRatio_factors_pos (j i : ℚ) (hi : 1 ≤ i) (hj : i+3 ≤ j) :
    0 < (j^2-1)/(i*(i+2)) ∧ 0 < 1-(i+1)/j ∧ 0 < 1-i/(j-2) := by
  have hi0 : 0 < i := by linarith
  have hj0 : 0 < j := by linarith
  have hj2 : 0 < j-2 := by linarith
  refine ⟨div_pos (by nlinarith [sq_nonneg (j-1)]) (by positivity), ?_, ?_⟩
  · have h : (i+1)/j < 1 := (div_lt_one hj0).2 (by linarith)
    linarith
  · have h : i/(j-2) < 1 := (div_lt_one hj2).2 (by linarith)
    linarith

theorem correctionRatio_pos (j i : ℚ) (hi : 1 ≤ i) (hj : i+3 ≤ j) :
    0 < correctionRatio j i := by
  obtain ⟨h1,h2,h3⟩ := correctionRatio_factors_pos j i hi hj
  exact mul_pos (mul_pos h1 h2) h3

theorem correctionRatio_strictMono (i j k : ℚ) (hi : 1 ≤ i)
    (hj : i+3 ≤ j) (hjk : j < k) : correctionRatio j i < correctionRatio k i := by
  have hi0 : 0 < i := by linarith
  have hj0 : 0 < j := by linarith
  have hk0 : 0 < k := by linarith
  obtain ⟨hj1,hj2,hj3⟩ := correctionRatio_factors_pos j i hi hj
  obtain ⟨hk1,hk2,hk3⟩ := correctionRatio_factors_pos k i hi (by linarith)
  have h1 : (j^2-1)/(i*(i+2)) < (k^2-1)/(i*(i+2)) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith
  have h2 : 1-(i+1)/j < 1-(i+1)/k := by
    have h := div_lt_div_of_pos_left (by linarith : 0 < i+1) hj0 hjk
    linarith
  have h3 : 1-i/(j-2) < 1-i/(k-2) := by
    have h := div_lt_div_of_pos_left hi0 (by linarith : 0 < j-2)
      (by linarith : j-2 < k-2)
    linarith
  have h12 : (j^2-1)/(i*(i+2))*(1-(i+1)/j) <
      (k^2-1)/(i*(i+2))*(1-(i+1)/k) :=
    (mul_lt_mul_of_pos_right h1 hj2).trans (mul_lt_mul_of_pos_left h2 hk1)
  exact (mul_lt_mul_of_pos_right h12 hj3).trans
    (mul_lt_mul_of_pos_left h3 (mul_pos hk1 hk2))

theorem correctionRatio_mono (i j k : ℚ) (hi : 1 ≤ i)
    (hj : i+3 ≤ j) (hjk : j ≤ k) : correctionRatio j i ≤ correctionRatio k i := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  · exact (correctionRatio_strictMono i j k hi hj hlt).le

theorem correctionRatio_upper_boundary (i : ℚ) (hi : 1 ≤ i) :
    correctionRatio (2*i+2) i = (2*i+1)*(2*i+3)/(4*i*(i+2)) := by
  unfold correctionRatio
  field_simp (disch := linarith only [hi])
  ring

theorem correctionRatio_upper_boundary_gap (i : ℚ) (hi : 1 ≤ i) :
    correctionRatio (2*i+2) i = 1+3/(4*i*(i+2)) := by
  rw [correctionRatio_upper_boundary i hi]
  field_simp (disch := linarith only [hi])
  ring

theorem correctionRatio_lower_boundary (i : ℚ) (hi : 2 ≤ i) :
    correctionRatio (2*i+1) i = 4*i*(i^2-1)/((i+2)*(4*i^2-1)) := by
  unfold correctionRatio
  field_simp (disch := nlinarith only [hi, sq_nonneg i])
  ring

theorem correctionRatio_lower_boundary_gap (i : ℚ) (hi : 2 ≤ i) :
    correctionRatio (2*i+1) i = 1-(8*i^2+3*i-2)/((i+2)*(4*i^2-1)) := by
  rw [correctionRatio_lower_boundary i hi]
  field_simp (disch := nlinarith only [hi, sq_nonneg i])
  ring

theorem correctionRatio_gt_one (j i : ℚ) (hi : 1 ≤ i) (hj : 2*i+2 ≤ j) :
    1 < correctionRatio j i := by
  have hi0 : 0 < i := by linarith
  have hboundary : 1 < correctionRatio (2*i+2) i := by
    rw [correctionRatio_upper_boundary_gap i hi]
    have hgap : 0 < (3 : ℚ)/(4*i*(i+2)) := by positivity
    linarith
  exact hboundary.trans_le (correctionRatio_mono i (2*i+2) j hi (by linarith) hj)

theorem correctionRatio_lt_one (j i : ℚ) (hj : i+3 ≤ j) (hj' : j ≤ 2*i+1) :
    correctionRatio j i < 1 := by
  have hi : 2 ≤ i := by linarith
  have hi0 : 0 < i := by linarith
  have hboundary : correctionRatio (2*i+1) i < 1 := by
    rw [correctionRatio_lower_boundary_gap i hi]
    have hgap : 0 < (8*i^2+3*i-2)/((i+2)*(4*i^2-1)) := by
      apply div_pos
      · nlinarith [sq_nonneg i]
      · exact mul_pos (by linarith) (by nlinarith [sq_nonneg (i-2)])
    linarith
  exact (correctionRatio_mono i j (2*i+1) (by linarith) hj hj').trans_lt hboundary

end SparsePaving
