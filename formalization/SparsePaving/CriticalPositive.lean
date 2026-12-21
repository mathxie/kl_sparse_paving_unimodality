import SparsePaving.CriticalNegative
import SparsePaving.ManuscriptInduction
import SparsePaving.SharpBounds

/-! Positivity from one fixed diagonal interval and two corank shifts. -/
namespace SparsePaving
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- One corank shift carries the lower endpoint -3/8 to L_i. -/
theorem critical_bridge_lower (q : ℕ) (hq : 2 ≤ q) :
    criticalBridgeLower q < normalizedDifference (q+3) (3*q+2) q := by
  have hz := (critical_negative_interval q hq).1
  have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hQ := recurrenceQ3_pos (q+2) (3*q+2) q (by omega)
  have hr := normalizedDifference_succ_m (q+2) (3*q+2) q (by omega) (by omega)
  push_cast at hQ hr
  rw [show q+2+1=q+3 by omega] at hr
  have hp := mul_lt_mul_of_pos_left hz hQ
  have he := critical_bridge_identity q hqq
  linarith only [hp,he,hr]

/-- L_i exceeds the sharp envelope on the first positive corank for i>=4. -/
theorem critical_diagonal_sharp (q : ℕ) (hq : 4 ≤ q) :
    (4*(q : ℚ)+7)/(6*(q+1)) < normalizedDifference (q+3) (3*q+2) q := by
  have hqq : (4 : ℚ) ≤ q := by exact_mod_cast hq
  exact lt_trans (critical_bridge_sharp q hqq) (critical_bridge_lower q (by omega))

/-- The second corank shift exceeds one for every i>=2, by the polynomial H. -/
theorem critical_two_step_positive (q : ℕ) (hq : 2 ≤ q) :
    1 < normalizedDifference (q+4) (3*q+2) q := by
  have hl := critical_bridge_lower q hq
  have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hQ := recurrenceQ3_pos (q+3) (3*q+2) q (by omega)
  have hr := normalizedDifference_succ_m (q+3) (3*q+2) q (by omega) (by omega)
  push_cast at hQ hr
  rw [show q+3+1=q+4 by omega] at hr
  have hp := mul_lt_mul_of_pos_left hl hQ
  have he := critical_two_step_gt_one q hqq
  linarith only [hp,he,hr]

/-- Propagation to every larger corank uses the existing global corank step. -/
theorem critical_positive_tail (m q : ℕ) (hq : 2 ≤ q) (hmq : q+4 ≤ m) :
    1 < normalizedDifference m (3*q+2) q := by
  apply normalizedDifference_induct_m (q+4) (3*q+2) q (by omega) (by omega)
    (critical_two_step_positive q hq) _ m hmq
  intro n hn
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    manuscript_m_step_critical n q (by omega) (by omega)

/-- The older >1 interface also follows from the same first corank shift. -/
theorem critical_positive (m q : ℕ) (hq : 5 ≤ q) (hmq : q+3 ≤ m) :
    1 < normalizedDifference m (3*q+2) q := by
  have hqq : (5 : ℚ) ≤ q := by exact_mod_cast hq
  have hb := lt_trans (critical_bridge_gt_one q hqq) (critical_bridge_lower q (by omega))
  apply normalizedDifference_induct_m (q+3) (3*q+2) q (by omega) (by omega) hb _ m hmq
  intro n hn
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    manuscript_m_step_critical n q (by omega) hn

/-- All positive comparisons beyond the two exceptional pairs are uniform in i. -/
theorem critical_coefficient_difference_pos (m q : ℕ) (lam : ℚ)
    (hq : 2 ≤ q) (hmq : q+3 ≤ m) (hlarge : 4 ≤ q ∨ q+4 ≤ m)
    (h : Admissible m (3*q+2) lam) : 0 < deltaI (coeff m (3*q+2) lam) q := by
  by_cases htail : q+4 ≤ m
  · exact difference_pos_of_normalized h (delta_critical_pos q (by omega))
      (critical_positive_tail m q hq htail)
  have hm : m = q+3 := by omega
  subst m
  have hq4 : 4 ≤ q := by omega
  have hb := critical_diagonal_sharp q hq4
  rw [difference_factorization (q+3) (3*q+2) q lam
    (ne_of_gt (delta_critical_pos q (by omega)))]
  apply mul_pos (delta_critical_pos q (by omega))
  apply normalized_factor_pos_of_sharp h
  push_cast
  calc
    _ ≤ (((q : ℚ)+3+(3*q+2))/2+1)*(1/((3*q+2)+1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = (4*(q : ℚ)+7)/(6*(q+1)) := by
      field_simp (disch := positivity)
      ring
    _ < _ := hb

end SparsePaving
