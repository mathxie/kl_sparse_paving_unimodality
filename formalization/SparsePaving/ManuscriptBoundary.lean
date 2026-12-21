import SparsePaving.ManuscriptBoundaryData
import SparsePaving.BaseCases

/-! The two cases in the proof of Lemma `lem:boundary-pairs`.
The left branch uses the quartic shape and its two endpoint values.  The
right branch uses the displayed translation of S_i.  We then propagate the
two affine barriers from corank two, changing branches exactly at m = d.
No fixed-rank replacement for the boundary argument is used. -/
namespace SparsePaving
set_option maxHeartbeats 2000000

theorem boundaryPhi_derivative_quotient_decreasing (i x y : ℚ)
    (hi : 2 ≤ i) (hx : 0 < x) (hxy : x < y) :
    ((boundaryQuarticPolynomial (boundaryP0 i) (boundaryP1 i) (boundaryP2 i)
      (boundaryP3 i) (boundaryP4 i)).derivative).eval y / y^2 <
    ((boundaryQuarticPolynomial (boundaryP0 i) (boundaryP1 i) (boundaryP2 i)
      (boundaryP3 i) (boundaryP4 i)).derivative).eval x / x^2 := by
  apply boundaryQuartic_derivative_quotient_decreasing
  · exact boundaryP1_pos i hi
  · exact boundaryP2_pos i hi
  · have h := boundaryP4_neg i hi
    linarith
  · exact hx
  · exact hxy

theorem boundaryPhi_pos (i m : ℚ) (hi : 2 ≤ i) (hm : 2 ≤ m) (hmi : m ≤ 3*i) :
    0 < boundaryPhi i m := by
  apply boundaryQuartic_pos_of_endpoints
    (boundaryP0 i) (boundaryP1 i) (boundaryP2 i) (boundaryP3 i) (boundaryP4 i)
    2 (3*i) m
  · exact (boundaryP1_pos i hi).le
  · exact (boundaryP2_pos i hi).le
  · have h := boundaryP4_neg i hi
    linarith
  · norm_num
  · exact hm
  · exact hmi
  · exact boundaryPhi_two_pos i hi
  · exact boundaryPhi_three_i_pos i hi

theorem boundaryS_pos (i m : ℚ) (hi : 2 ≤ i) (hm : 3*i+1 ≤ m) :
    0 < boundaryS i m := by
  have hy : 0 ≤ m-3*i-1 := by linarith
  have h0 := boundaryS0_pos i hi
  have h1 := boundaryS1_pos i hi
  have h2 := boundaryS2_pos i hi
  have h3 := boundaryS3_pos i hi
  have h4 := boundaryS4_pos i hi
  rw [show m = 3*i+1+(m-3*i-1) by ring, boundaryS_translate]
  positivity

theorem boundary_affine_left (i m : ℚ) (hi : 2 ≤ i) (hm : 2 ≤ m)
    (hmi : m ≤ 3*i) :
    boundaryThetaMinus (3*i+1) (m+1) <
      recurrenceQm m (3*i+1) i*boundaryThetaMinus (3*i+1) m + recurrenceRm m (3*i+1) i := by
  have hP := boundaryPhi_pos i m hi hm hmi
  have hD := boundaryLambda_pos i m hi hm
  have hres : 0 < (3*i+m+4)*boundaryPhi i m/((3*i+2)*boundaryLambda i m) := by
    apply div_pos
    · exact mul_pos (by linarith) hP
    · exact mul_pos (by linarith) hD
  rw [← boundary_residual_left i m hi hm] at hres
  linarith

theorem boundary_affine_right (i m : ℚ) (hi : 2 ≤ i) (hm : 3*i+1 ≤ m) :
    boundaryThetaPlus (3*i+1) (m+1) <
      recurrenceQm m (3*i+1) i*boundaryThetaPlus (3*i+1) m + recurrenceRm m (3*i+1) i := by
  have hm2 : 2 ≤ m := by linarith
  have hS := boundaryS_pos i m hi hm
  have hD := boundaryLambda_pos i m hi hm2
  have hres : 0 < (3*i+m+4)*boundaryS i m/((m+2)*boundaryLambda i m) := by
    apply div_pos
    · exact mul_pos (by linarith) hS
    · exact mul_pos (by linarith) hD
  rw [← boundary_residual_right i m hi hm2] at hres
  linarith

theorem boundaryQm_pos (i m : ℚ) (hi : 2 ≤ i) (hm : 2 ≤ m) :
    0 < recurrenceQm m (3*i+1) i := by
  unfold recurrenceQm recurrenceQmN recurrenceQmD
  apply div_pos
  · apply mul_pos <;> linarith
  · apply mul_pos <;> linarith

theorem normalizedDifference_boundary_left (i m : ℕ) (hi : 2 ≤ i) (hm : 2 ≤ m)
    (hmd : m ≤ 3*i+1) :
    boundaryThetaMinus (3*(i : ℚ)+1) m < normalizedDifference m (3*i+1) i := by
  have hiq : (2 : ℚ) ≤ i := by exact_mod_cast hi
  revert hmd
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    have hL : boundaryThetaMinus (3*(i : ℚ)+1) 2 < 1 := by
      unfold boundaryThetaMinus
      apply (div_lt_one (by linarith)).mpr
      linarith
    exact hL.trans (base_two_decreasing (3*i+1) i (by omega) (by omega))
  | succ m hm ih =>
    intro hmd
    have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hmi : (m : ℚ) ≤ 3*i := by exact_mod_cast (show m ≤ 3*i by omega)
    have hstep := boundary_affine_left (i : ℚ) m hiq hmq hmi
    have hmul := mul_lt_mul_of_pos_left (ih (by omega)) (boundaryQm_pos i m hiq hmq)
    rw [normalizedDifference_succ_m m (3*i+1) i (by omega) (by omega)]
    push_cast
    linarith only [hstep, hmul]

theorem normalizedDifference_boundary_right (i m : ℕ) (hi : 2 ≤ i)
    (hm : 3*i+1 ≤ m) :
    boundaryThetaPlus (3*(i : ℚ)+1) m < normalizedDifference m (3*i+1) i := by
  have hiq : (2 : ℚ) ≤ i := by exact_mod_cast hi
  induction m, hm using Nat.le_induction with
  | base =>
    have h := normalizedDifference_boundary_left i (3*i+1) hi (by omega) (by omega)
    simpa [boundaryThetaMinus, boundaryThetaPlus] using h
  | succ m hm ih =>
    have hmq : (3*(i : ℚ)+1) ≤ m := by exact_mod_cast hm
    have hm2 : (2 : ℚ) ≤ m := by linarith
    have hstep := boundary_affine_right (i : ℚ) m hiq hmq
    have hmul := mul_lt_mul_of_pos_left ih (boundaryQm_pos i m hiq hm2)
    rw [normalizedDifference_succ_m m (3*i+1) i (by omega) (by omega)]
    push_cast
    linarith only [hstep, hmul]

/-- The sharp barrier used in `eq:sharp-barrier`, in its two-branch form. -/
theorem normalizedDifference_boundary_sharp (m i : ℕ) (hm : 2 ≤ m) (hi : 2 ≤ i) :
    (((m : ℚ)+(3*i+1))/2+1)*min (1/((m : ℚ)+1)) (1/((3*(i : ℚ)+1)+1)) <
      normalizedDifference m (3*i+1) i := by
  by_cases hmd : m ≤ 3*i+1
  · calc
      _ ≤ (((m : ℚ)+(3*i+1))/2+1)*(1/((3*(i : ℚ)+1)+1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = boundaryThetaMinus (3*(i : ℚ)+1) m := by unfold boundaryThetaMinus; field_simp
      _ < _ := normalizedDifference_boundary_left i m hi hm hmd
  · calc
      _ ≤ (((m : ℚ)+(3*i+1))/2+1)*(1/((m : ℚ)+1)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = boundaryThetaPlus (3*(i : ℚ)+1) m := by unfold boundaryThetaPlus; field_simp
      _ < _ := normalizedDifference_boundary_right i m hi (by omega)

/-- The conclusion of Lemma `lem:boundary-pairs`, with theta written using max. -/
theorem normalizedDifference_boundary_gt (m i : ℕ) (hm : 2 ≤ m) (hi : 2 ≤ i) :
    ((m : ℚ)+(3*i+1)+2)/(2*((max m (3*i+1) : ℕ)+1 : ℚ)) <
      normalizedDifference m (3*i+1) i := by
  by_cases hmd : m ≤ 3*i+1
  · rw [max_eq_right hmd]
    simpa [boundaryThetaMinus] using normalizedDifference_boundary_left i m hi hm hmd
  · rw [max_eq_left (show 3*i+1 ≤ m by omega)]
    simpa [boundaryThetaPlus] using normalizedDifference_boundary_right i m hi (by omega)

theorem manuscript_boundary_factor (m i : ℕ) (lam : ℚ) (hm : 2 ≤ m) (hi : 2 ≤ i)
    (h : Admissible m (3*i+1) lam) :
    0 < lambdaMax m (3*i+1)*normalizedDifference m (3*i+1) i - lam := by
  have hb := normalizedDifference_boundary_sharp m i hm hi
  have hp := mul_lt_mul_of_pos_left hb (lambdaMax_pos m (3*i+1))
  have he : lambdaMax m (3*i+1) * (((m : ℚ)+(3*i+1))/2+1) =
      (Nat.choose (m+(3*i+1)) m : ℚ) := by
    unfold lambdaMax
    push_cast
    field_simp
  rw [← mul_assoc, he] at hp
  have hl := h.2
  push_cast at hl
  nlinarith only [hp, hl]

end SparsePaving
