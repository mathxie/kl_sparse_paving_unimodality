import SparsePaving.Basic

/-! The ratio and monotonicity argument in Lemma `lem:m-one-mode`.
The three positive factors, two endpoint evaluations, and the separate
i=0 comparison give the signs without expanded regional certificates. -/
namespace SparsePaving

def corankOneRatio (d i : ℚ) : ℚ :=
  (d+1-i)*(d-2*i-1)*(d-2*i-2)/((d-i-1)*(i+1)*(i+2))

/-- The positive increasing factors used in the paper's corank-one proof. -/
theorem corankOneRatio_factored (d i : ℚ) (hi : 0 ≤ i) (hd : 2*i+3 ≤ d) :
    corankOneRatio d i =
      (d+1-i)*(d-2*i-1)*(1-(i+1)/(d-i-1))/((i+1)*(i+2)) := by
  unfold corankOneRatio
  field_simp (disch := linarith only [hi, hd])
  ring

theorem corankOneRatio_strictMono (i d e : ℚ) (hi : 0 ≤ i)
    (hd : 2*i+3 ≤ d) (hde : d < e) : corankOneRatio d i < corankOneRatio e i := by
  rw [corankOneRatio_factored d i hi hd,
    corankOneRatio_factored e i hi (by linarith)]
  have hden : 0 < (i+1)*(i+2) := by positivity
  apply div_lt_div_of_pos_right _ hden
  have hA : 0 < d+1-i := by linarith
  have hB : 0 < d-2*i-1 := by linarith
  have hAe : 0 < e+1-i := by linarith
  have hBe : 0 < e-2*i-1 := by linarith
  have hC : 0 < 1-(i+1)/(d-i-1) := by
    have h := (div_lt_one (by linarith : 0 < d-i-1)).2 (by linarith : i+1 < d-i-1)
    linarith
  have hAB : (d+1-i)*(d-2*i-1) < (e+1-i)*(e-2*i-1) :=
    (mul_lt_mul_of_pos_right (by linarith : d+1-i < e+1-i) hB).trans
      (mul_lt_mul_of_pos_left (by linarith : d-2*i-1 < e-2*i-1) hAe)
  have hCE : 1-(i+1)/(d-i-1) < 1-(i+1)/(e-i-1) := by
    have h := div_lt_div_of_pos_left (by linarith : 0 < i+1)
      (by linarith : 0 < d-i-1) (by linarith : d-i-1 < e-i-1)
    linarith
  exact (mul_lt_mul_of_pos_right hAB hC).trans
    (mul_lt_mul_of_pos_left hCE (mul_pos hAe hBe))

theorem corankOneRatio_mono (i d e : ℚ) (hi : 0 ≤ i)
    (hd : 2*i+3 ≤ d) (hde : d ≤ e) : corankOneRatio d i ≤ corankOneRatio e i := by
  rcases eq_or_lt_of_le hde with rfl | hlt
  · exact le_rfl
  · exact (corankOneRatio_strictMono i d e hi hd hlt).le

theorem corankOneRatio_upper_boundary (i : ℚ) (hi : 0 ≤ i) :
    corankOneRatio (3*i+3) i = (i+2)/(i+1) := by
  unfold corankOneRatio
  field_simp (disch := linarith only [hi])
  ring

theorem corankOneRatio_lower_boundary (i : ℚ) (hi : 1 ≤ i) :
    corankOneRatio (3*i+2) i = i*(2*i+3)/((i+2)*(2*i+1)) := by
  unfold corankOneRatio
  field_simp (disch := linarith only [hi])
  ring

theorem corankOneRatio_zero (d : ℚ) (hd : 3 ≤ d) :
    corankOneRatio d 0 = (d+1)*(d-2)/2 := by
  unfold corankOneRatio
  norm_num
  field_simp (disch := linarith only [hd])

theorem corankOneRatio_gt_one (d i : ℚ) (hi : 0 ≤ i) (hd : 3*i+3 ≤ d) :
    1 < corankOneRatio d i := by
  by_cases hi0 : i = 0
  · subst i
    rw [corankOneRatio_zero d (by linarith)]
    nlinarith [sq_nonneg (d-3)]
  · have hboundary : 1 < corankOneRatio (3*i+3) i := by
      rw [corankOneRatio_upper_boundary i hi]
      exact (one_lt_div (by linarith)).2 (by linarith)
    exact hboundary.trans_le (corankOneRatio_mono i (3*i+3) d hi (by linarith) hd)

theorem corankOneRatio_lt_one (d i : ℚ) (hd : 2*i+3 ≤ d) (hdi : d ≤ 3*i+2) :
    corankOneRatio d i < 1 := by
  have hi : 1 ≤ i := by linarith
  have hi0 : 0 ≤ i := by linarith
  have hboundary : corankOneRatio (3*i+2) i < 1 := by
    rw [corankOneRatio_lower_boundary i hi]
    apply (div_lt_one (by positivity)).2
    nlinarith
  exact (corankOneRatio_mono i d (3*i+2) hi0 hd hdi).trans_lt hboundary

end SparsePaving
