import SparsePaving.FixedRanks
import SparsePaving.Cert_base_two_boundary
import SparsePaving.SecondCoefficient

namespace SparsePaving

theorem normalized_factor_pos_of_sharp {m d i : ℕ} {lam : ℚ}
    (h : Admissible m d lam)
    (hb : (((m : ℚ)+d)/2+1)*min (1/((m : ℚ)+1)) (1/((d : ℚ)+1)) <
      normalizedDifference m d i) :
    0 < lambdaMax m d * normalizedDifference m d i - lam := by
  have hp := mul_lt_mul_of_pos_left hb (lambdaMax_pos m d)
  have he : lambdaMax m d * (((m : ℚ)+d)/2+1) = (Nat.choose (m+d) m : ℚ) := by
    unfold lambdaMax
    field_simp
  rw [← mul_assoc, he] at hp
  have hl := h.2
  nlinarith only [hp, hl]

theorem base_two_boundary_factor (i : ℕ) (lam : ℚ) (hi : 1 ≤ i)
    (h : Admissible 2 (3*i+3) lam) :
    0 < lambdaMax 2 (3*i+3) * normalizedDifference 2 (3*i+3) i - lam := by
  apply normalized_factor_pos_of_sharp h
  rw [normalizedDifference_two (3*i+3) i hi (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have ht := certificate_base_two_boundary ((i : ℚ)-1) (by linarith)
  have he : (6 : ℚ)+3*(i-1) = 3*i+3 := by ring
  have he' : (1 : ℚ)+(i-1) = i := by ring
  rw [he, he'] at ht
  push_cast
  calc
    _ ≤ (((2 : ℚ)+(3*i+3))/2+1)*(1/((3*i+3)+1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ((3*(i : ℚ)+3)+4)/(2*((3*i+3)+1)) := by field_simp; ring
    _ < _ := ht

theorem secondCoeff_gt_first_small (m d : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 6 ≤ d) (hd8 : d ≤ 8) (h : Admissible m d lam) :
    0 < deltaI (coeff m d lam) 1 := by
  have hb : (((m : ℚ)+d)/2+1)*min (1/((m : ℚ)+1)) (1/((d : ℚ)+1)) <
      normalizedDifference m d 1 := by
    interval_cases d
    · exact normalizedDifference_fixed_6_1_sharp m hm
    · exact normalizedDifference_fixed_7_1_sharp m hm
    · exact normalizedDifference_fixed_8_1_sharp m hm
  rw [difference_factorization m d 1 lam (ne_of_gt (delta_one_pos d (by omega)))]
  exact mul_pos (delta_one_pos d (by omega)) (normalized_factor_pos_of_sharp h hb)

theorem boundary_pair_factor (m i : ℕ) (lam : ℚ) (hm : 4 ≤ m)
    (hi : 2 ≤ i) (hi5 : i ≤ 5) (h : Admissible m (3*i+1) lam) :
    0 < lambdaMax m (3*i+1)*normalizedDifference m (3*i+1) i - lam := by
  apply normalized_factor_pos_of_sharp h
  interval_cases i
  · exact normalizedDifference_fixed_7_2_sharp m hm
  · exact normalizedDifference_fixed_10_3_sharp m hm
  · exact normalizedDifference_fixed_13_4_sharp m hm
  · exact normalizedDifference_fixed_16_5_sharp m hm

end SparsePaving
