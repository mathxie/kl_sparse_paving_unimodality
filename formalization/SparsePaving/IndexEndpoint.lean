import SparsePaving.UniformRecurrences

/-! The coefficient-index recurrence at the top index in Section 2.
For d = 2i+1 or 2i+2 the new binomial coefficient vanishes. The same
two factors that force this vanishing also occur in the summand ratio,
so the telescoping certificate Y still applies. -/

namespace SparsePaving
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem uniformSummand_succ_i_full (m d i h : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    uniformSummand m d (i+1) h = uniformSummand m d i h *
      (((h : ℚ)+i)/i * (d+m-i)/(i+1) * (d-i)/(d-i-1) *
        (d-2*i-1)*(d-2*i-2)/((d+h-i)*(h+i+2))) := by
  by_cases hlarge : 2*i+3 ≤ d
  · exact uniformSummand_succ_i m d i h hi hlarge
  have hv : uniformSummand m d (i+1) h = 0 := by
    unfold uniformSummand
    rw [Nat.choose_eq_zero_of_lt (by omega : d+h-(i+1) < h+(i+1)+1)]
    simp
  rw [hv]
  rcases (show d = 2*i+1 ∨ d = 2*i+2 by omega) with rfl | rfl
  · have hz : ((↑(2*i+1) : ℚ)-2*i-1) = 0 := by push_cast; ring
    simp only [hz, mul_zero, zero_mul, zero_div]
  · have hz : ((↑(2*i+2) : ℚ)-2*i-2) = 0 := by push_cast; ring
    simp only [hz, mul_zero, zero_div]

theorem uniformSummand_index_telescopes_full (m d i h : ℕ)
    (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    uniformSummand m d (i+1) h - ((i : ℚ)-d-m)/(i+1)*uniformSummand m d i h =
      telescopingY m d i (h+1)-telescopingY m d i h := by
  rw [uniformSummand_succ_i_full m d i h hi hd]
  unfold telescopingY telescopingEll
  rw [uniformSummand_succ_h m d i h hi hd]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  have hh0 : (0 : ℚ) ≤ h := by positivity
  have hm0 : (0 : ℚ) ≤ m := by positivity
  push_cast
  field_simp (disch := linarith only [hiq,hdq,hh0,hm0])
  ring

theorem telescopingY_endpoint_full (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    telescopingY m d i m = indexBoundaryFactor m d i * summandProduct m d i := by
  unfold telescopingY telescopingEll indexBoundaryFactor
  rw [uniformSummand_endpoint m d i (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  field_simp (disch := linarith only [hiq,hdq,hm0])

/-- Equation eq:u-shift-i on the entire range of the manuscript. -/
theorem uniformCoeff_succ_i_full (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    uniformCoeff m d (i+1) = ((i : ℚ)-d-m)/(i+1)*uniformCoeff m d i +
      indexBoundaryFactor m d i * summandProduct m d i := by
  rw [add_comm (_ * uniformCoeff m d i), ← sub_eq_iff_eq_add]
  calc
    _ = ∑ h ∈ Finset.range m,
        (uniformSummand m d (i+1) h - ((i : ℚ)-d-m)/(i+1)*uniformSummand m d i h) := by
      rw [uniformCoeff_eq_sum_summands m d (i+1) (by omega),
        uniformCoeff_eq_sum_summands m d i hi, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ h ∈ Finset.range m, (telescopingY m d i (h+1)-telescopingY m d i h) := by
      apply Finset.sum_congr rfl
      intro h _
      exact uniformSummand_index_telescopes_full m d i h hi hd
    _ = telescopingY m d i m-telescopingY m d i 0 := Finset.sum_range_sub _ _
    _ = indexBoundaryFactor m d i * summandProduct m d i := by
      rw [telescopingY_endpoint_full m d i hi hd]
      simp [telescopingY]

end SparsePaving
