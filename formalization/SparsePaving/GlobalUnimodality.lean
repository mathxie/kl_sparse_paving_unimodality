import SparsePaving.ManuscriptInduction
import SparsePaving.ManuscriptBoundary
import SparsePaving.SharpBounds
import SparsePaving.Targets

/-! Assembly of the global coefficient theorem. All parameters remain unbounded. -/
namespace SparsePaving

theorem secondCoeff_gt_first (m d : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 6 ≤ d) (h : Admissible m d lam) :
    0 < deltaI (coeff m d lam) 1 := by
  by_cases hm2 : m = 2
  · subst m
    by_cases hd7 : 7 ≤ d
    · exact difference_pos_of_normalized h (delta_one_pos d (by omega))
        (base_two_increasing d 1 (by omega) (by omega))
    · have he : d = 6 := by omega
      subst d
      norm_num [Admissible, deltaI, coeff, uniformCoeff, Finset.sum_range_succ, Nat.choose] at h ⊢
      linarith [h.2]
  by_cases hm3 : m = 3
  · subst m
    exact difference_pos_of_normalized h (delta_one_pos d (by omega))
      (base_three_increasing d 1 (by omega) (by omega))
  have hm4 : 4 ≤ m := by omega
  by_cases hrange : 5 ≤ m ∨ 8 ≤ d
  · exact secondCoeff_gt_first_paper_large m d lam hm4 hd hrange h
  · have he : m = 4 := by omega
    subst m
    have hc : d = 6 ∨ d = 7 := by omega
    rcases hc with rfl | rfl <;>
      norm_num [Admissible, deltaI, coeff, uniformCoeff, Finset.sum_range_succ, Nat.choose] at h ⊢ <;>
      linarith [h.2]

theorem increasing_difference (m d i : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (hi : 1 ≤ i) (hir : 3*i+3 ≤ d)
    (h : Admissible m d lam) : 0 < deltaI (coeff m d lam) i := by
  by_cases hi1 : i = 1
  · subst i
    exact secondCoeff_gt_first m d lam hm (by omega) h
  have hi2 : 2 ≤ i := by omega
  have hδ := delta_pos hi2 (by omega : 3*i+2 ≤ d)
  by_cases hm2 : m = 2
  · subst m
    by_cases he : d = 3*i+3
    · subst d
      rw [difference_factorization 2 (3*i+3) i lam (ne_of_gt hδ)]
      exact mul_pos hδ (base_two_boundary_factor i lam hi h)
    · exact difference_pos_of_normalized h hδ (base_two_increasing d i hi (by omega))
  exact difference_pos_of_normalized h hδ
    (manuscript_increasing_region m d i (by omega) hi2 hir)

theorem decreasing_small_ranks (m d i : ℕ)
    (hm : 4 ≤ m) (hd : 5 ≤ d) (hd15 : d ≤ 15)
    (hi : d ≤ 3*i) (hend : 2*i+3 ≤ d) : 1 < normalizedDifference m d i := by
  have hi6 : i ≤ 6 := by omega
  interval_cases d <;> interval_cases i <;> first
    | omega
    | exact normalizedDifference_fixed_9_3_gt_one m hm
    | exact normalizedDifference_fixed_11_4_gt_one m hm
    | exact normalizedDifference_fixed_12_4_gt_one m hm
    | exact normalizedDifference_fixed_13_5_gt_one m hm
    | exact normalizedDifference_fixed_14_5_gt_one m hm
    | exact normalizedDifference_fixed_15_5_gt_one m hm
    | exact normalizedDifference_fixed_15_6_gt_one m hm

theorem decreasing_difference (m d i : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (hi : d ≤ 3*i+1) (hend : 2*i+3 ≤ d)
    (h : Admissible m d lam) : deltaI (coeff m d lam) i < 0 := by
  have hi2 : 2 ≤ i := by omega
  have hd7 : 7 ≤ d := by omega
  have hδ := delta_neg hd7 hi hend
  by_cases hline : d = 3*i+1
  · subst d
    rw [difference_factorization m (3*i+1) i lam (ne_of_lt hδ)]
    exact mul_neg_of_neg_of_pos hδ (manuscript_boundary_factor m i lam hm hi2 h)
  · apply difference_neg_of_normalized h hδ
    by_cases hm2 : m = 2
    · subst m
      exact base_two_decreasing d i hi hend
    · exact manuscript_decreasing_region m d i (by omega) hend (by omega)

theorem globalFirstDifferenceSigns : GlobalFirstDifferenceSignsTarget := by
  intro m d lam hm hd h
  constructor
  · intro i hi hir
    exact increasing_difference m d i lam hm hd hi (by omega) h
  · intro i hi hir
    unfold degreeBound at hir
    exact decreasing_difference m d i lam hm hd (by omega) (by omega) h

/-- The unconditional numerical theorem, for all coranks, ranks and admissible rational λ. -/
theorem globalUnimodality : GlobalUnimodalityTarget :=
  globalUnimodality_of_globalFirstDifferenceSigns globalFirstDifferenceSigns

end SparsePaving
