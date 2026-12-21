import SparsePaving.CriticalSandwich
import SparsePaving.InductiveRegions

namespace SparsePaving
set_option maxHeartbeats 4000000

theorem baseB2_critical (q : ℚ) (hq : 1 ≤ q) :
    baseB2 (3*q+2) q = -(2*q^3+4*q^2+3*q+3)/((q+1)*(q+3)) := by
  unfold baseB2 baseNumerator2 baseDenominator2
  rw [signQuartic_critical]
  field_simp (disch := linarith only [hq])
  ring

theorem base_two_critical_neg (q : ℕ) (hq : 1 ≤ q) :
    normalizedDifference 2 (3*q+2) q < 0 := by
  rw [normalizedDifference_two _ _ hq (by omega)]
  have hqq : (1 : ℚ) ≤ q := by exact_mod_cast hq
  push_cast
  rw [baseB2_critical q hqq]
  apply div_neg_of_neg_of_pos
  · have : (0 : ℚ) < 2*q^3+4*q^2+3*q+3 := by positivity
    linarith
  · positivity

theorem recurrenceRm_critical_neg (m q : ℕ) (hm : 1 ≤ m) (hmq : m ≤ q) :
    recurrenceRm m (3*q+2) q < 0 := by
  have hmq' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hqq : (m : ℚ) ≤ q := by exact_mod_cast hmq
  have hr : (0 : ℚ) ≤ q-m := by linarith
  have hp : (0 : ℚ) < 3*q^3-2*q^2*m+6*q^2-q*m^2-4*q*m+3*q-m := by
    have he : (3 : ℚ)*q^3-2*q^2*m+6*q^2-q*m^2-4*q*m+3*q-m =
        4*m^2*(q-m)+2*m^2+7*m*(q-m)^2+8*m*(q-m)+2*m+
          3*(q-m)^3+6*(q-m)^2+3*(q-m) := by ring
    rw [he]
    positivity
  have he : recurrenceRm m (3*q+2) q =
      -((q : ℚ)+2)*(2*q+3)*(m+1)*(3*q+m+5)*
        (3*q^3-2*q^2*m+6*q^2-q*m^2-4*q*m+3*q-m) /
      (3*(q+m)*(q+m+1)*(q+m+2)*(2*q+m+3)*(3*q+m+3)) := by
    rw [recurrenceRm_factored]
    rw [signQuartic_critical]
    unfold recurrencePm
    field_simp (disch := linarith only [hmq', hqq])
    ring
  rw [he]
  apply div_neg_of_neg_of_pos
  · have hpos : (0 : ℚ) < (q+2)*(2*q+3)*(m+1)*(3*q+m+5)*
        (3*q^3-2*q^2*m+6*q^2-q*m^2-4*q*m+3*q-m) := by positivity
    nlinarith only [hpos]
  · positivity

/-- The corank-one ratio at d=3q+2 is the negative-range starting point. -/
theorem critical_corank_one_ratio (q : ℕ) (hq : 1 ≤ q) :
    uniformCoeff 1 (3*q+2) (q+1) = uniformCoeff 1 (3*q+2) q *
      ((q : ℚ)*(2*q+3)/((q+2)*(2*q+1))) := by
  rw [uniformCoeff_corank_one (3*q+2) (q+1) (by omega),
    uniformCoeff_corank_one (3*q+2) q hq,
    choose_succ_bottom (3*q+2+1) q (by omega),
    show 3*q+2-(q+1)=(3*q+2-q)-1 by omega,
    choose_pred_succ (3*q+2-q) (q+1) (by omega)]
  have hqq : (1 : ℚ) ≤ q := by exact_mod_cast hq
  push_cast [Nat.cast_sub (by omega : q ≤ 3*q+2)]
  field_simp (disch := linarith only [hqq])
  ring

theorem base_one_critical_neg (q : ℕ) (hq : 2 ≤ q) :
    normalizedDifference 1 (3*q+2) q < 0 := by
  have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hu : 0 < uniformCoeff 1 (3*q+2) q := by
    rw [uniformCoeff_corank_one (3*q+2) q (by omega)]
    apply mul_pos
    · apply div_pos
      · exact_mod_cast Nat.choose_pos (by omega : q ≤ 3*q+2+1)
      · push_cast
        linarith
    · exact_mod_cast Nat.choose_pos (by omega : q+1 ≤ 3*q+2-q)
  have hratio : (q : ℚ)*(2*q+3)/((q+2)*(2*q+1)) < 1 := by
    apply (div_lt_one (by positivity)).2
    nlinarith
  unfold normalizedDifference deltaI
  apply div_neg_of_neg_of_pos
  · rw [critical_corank_one_ratio q (by omega)]
    nlinarith only [hu, hratio]
  · exact mul_pos (lambdaMax_pos _ _) (delta_pos hq (by omega))

/-- The manuscript propagates negativity from corank one to corank q+1. -/
theorem critical_negative_below_boundary_from_one (m q : ℕ)
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hmq : m ≤ q+1) :
    normalizedDifference m (3*q+2) q < 0 := by
  induction m, hm using Nat.le_induction with
  | base => exact base_one_critical_neg q hq
  | succ m hm ih =>
    have hqm : m ≤ q := by omega
    have hneg := ih (by omega)
    rw [normalizedDifference_succ_m m (3*q+2) q (by omega) (by omega)]
    exact add_neg (mul_neg_of_pos_of_neg (recurrenceQm_pos m (3*q+2) q (by omega)) hneg)
      (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        recurrenceRm_critical_neg m q hm hqm)

theorem critical_negative_below_boundary (m q : ℕ) (hm : 2 ≤ m) (hmq : m ≤ q+1) :
    normalizedDifference m (3*q+2) q < 0 := by
  by_cases hq2 : 2 ≤ q
  · exact critical_negative_below_boundary_from_one m q (by omega) hq2 hmq
  · have he : m = 2 := by omega
    subst m
    exact base_two_critical_neg q (by omega)

theorem delta_critical_pos (q : ℕ) (hq : 1 ≤ q) : 0 < delta (3*q+2) q := by
  by_cases hq1 : q = 1
  · subst q
    norm_num [delta, deltaI, correction, uniformCoeff, Finset.sum_range_succ, Nat.choose]
  · exact delta_pos (by omega) (by omega)

/-- The exact initial value displayed in the negative-diagonal proof. -/
theorem critical_negative_initial : normalizedDifference 4 8 2 = (-49 : ℚ)/135 := by
  norm_num [normalizedDifference, lambdaMax, delta, deltaI, correction, uniformCoeff,
    Finset.sum_range_succ, Nat.choose]

/-- The one diagonal recurrence preserves the fixed interval (-3/8,0). -/
theorem critical_negative_interval (q : ℕ) (hq : 2 ≤ q) :
    -(3 : ℚ)/8 < normalizedDifference (q+2) (3*q+2) q ∧
      normalizedDifference (q+2) (3*q+2) q < 0 := by
  induction q, hq using Nat.le_induction with
  | base =>
    change -(3 : ℚ)/8 < normalizedDifference 4 8 2 ∧ normalizedDifference 4 8 2 < 0
    rw [critical_negative_initial]
    norm_num
  | succ q hq ih =>
    rw [critical_negative_normalized_recurrence q hq]
    have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq
    have hf := diagonalf2_neg q (by positivity)
    have hupp := critical_negative_upper_residual_neg q hqq
    have hlow := critical_negative_lower_residual_pos q hqq
    constructor <;> nlinarith only [hf, hupp, hlow, ih.1, ih.2]

theorem critical_negative_boundary (q : ℕ) (hq : 1 ≤ q) :
    normalizedDifference (q+2) (3*q+2) q < 0 := by
  by_cases hq1 : q = 1
  · subst q
    norm_num [normalizedDifference, lambdaMax, delta, deltaI, correction, uniformCoeff,
      Finset.sum_range_succ, Nat.choose]
  · exact (critical_negative_interval q (by omega)).2

/-- Lemma critical-sign, including its stated corank-one endpoint. -/
theorem manuscript_critical_negative (m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hmq : m ≤ q+2) : normalizedDifference m (3*q+2) q < 0 := by
  by_cases hsmall : m ≤ q+1
  · exact critical_negative_below_boundary_from_one m q hm hq hsmall
  have he : m = q+2 := by omega
  rw [he]
  exact (critical_negative_interval q hq).2

theorem critical_negative (m q : ℕ) (hm : 2 ≤ m) (hq : 1 ≤ q) (hmq : m ≤ q+2) :
    normalizedDifference m (3*q+2) q < 0 := by
  by_cases hq2 : 2 ≤ q
  · exact manuscript_critical_negative m q (by omega) hq2 hmq
  by_cases hsmall : m ≤ q+1
  · exact critical_negative_below_boundary m q hm hsmall
  have he : m = q+2 := by omega
  rw [he]
  exact critical_negative_boundary q hq

theorem critical_coefficient_difference_neg (m q : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hq : 1 ≤ q) (hmq : m ≤ q+2) (hlam : 0 ≤ lam) :
    deltaI (coeff m (3*q+2) lam) q < 0 := by
  have hδ := delta_critical_pos q hq
  have hb := critical_negative m q hm hq hmq
  rw [difference_factorization m (3*q+2) q lam (ne_of_gt hδ)]
  apply mul_neg_of_pos_of_neg hδ
  have hprod := mul_neg_of_pos_of_neg (lambdaMax_pos m (3*q+2)) hb
  linarith

end SparsePaving
