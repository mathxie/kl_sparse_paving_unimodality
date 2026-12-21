import SparsePaving

/-! Public theorem types, including the explicit literature-formula premises. -/

#check @SparsePaving.coefficientPolynomial_unimodal_all_parameters
#check @SparsePaving.coefficientPolynomial_strict_iff
#check @SparsePaving.ManuscriptModeException
#check @SparsePaving.modeException_iff_manuscript
#check @SparsePaving.coefficientPolynomial_mode_manuscript
#check @SparsePaving.coefficientPolynomial_exception_unique_mode_manuscript
#check @SparsePaving.corank_one_polynomial_unique_mode
#check @SparsePaving.nondegeneracy_classification
#check @SparsePaving.allCircuitHyperplanes_admissible
#check @SparsePaving.matroid_unimodal_all_ranks_of_formula
#check @SparsePaving.matroid_strict_iff_of_formula
#check @SparsePaving.matroid_mode_of_formula
#check @SparsePaving.matroid_exception_unique_mode_of_formula
#check @SparsePaving.matroid_nondegeneracy_of_formula

/-! Intermediate statements newly aligned with the authors' proof. -/
#check @SparsePaving.uniformSummand_rank_telescopes
#check @SparsePaving.uniformSummand_index_telescopes
#check @SparsePaving.delta_pos_iff_from_ratio
#check @SparsePaving.delta_neg_iff_from_ratio
#check @SparsePaving.manuscript_m_step_increasing
#check @SparsePaving.manuscript_m_step_decreasing
#check @SparsePaving.manuscript_m_step_critical
#check @SparsePaving.normalizedDifference_boundary_gt
#check @SparsePaving.boundary_affine_left
#check @SparsePaving.boundary_affine_right
#check @SparsePaving.manuscript_diagonal_recurrence2
#check @SparsePaving.critical_negative_interval
#check @SparsePaving.critical_negative_upper_residual
#check @SparsePaving.critical_negative_lower_residual
#check @SparsePaving.critical_bridge_lower
#check @SparsePaving.critical_bridge_identity
#check @SparsePaving.critical_diagonal_sharp
#check @SparsePaving.critical_bridge_sharp_residual
#check @SparsePaving.critical_two_step_positive
#check @SparsePaving.critical_two_step_residual
#check @SparsePaving.critical_positive_tail
#check @SparsePaving.critical_coefficient_difference_pos
#check @SparsePaving.uniformCoeff_fixed_rank_factorial_sum
#check @SparsePaving.boundaryQuarticReal_pos_of_endpoints
#check @SparsePaving.terminalG_forward_difference
#check @SparsePaving.terminalF_endpoints

#check @SparsePaving.manuscript_base_two_all
#check @SparsePaving.manuscript_base_three_all
#check @SparsePaving.manuscript_b2_boundary_formula
#check @SparsePaving.manuscript_b2_boundary_gap
#check @SparsePaving.manuscript_b2_boundary_interval
#check @SparsePaving.manuscript_b3_critical_formula

/-! Explicit mathematical hypotheses and final statements for the current paper. -/
#print SparsePaving.UniformFormula
#print SparsePaving.PaperInputs
#print SparsePaving.BooleanKLRecurrence
#print SparsePaving.IsSparsePaving
#print SparsePaving.Realizable
#print SparsePaving.PlateauParameters
#print SparsePaving.ManuscriptModeException
#print SparsePaving.predictedMode
#print SparsePaving.DegenerateParameters
#check @SparsePaving.coefficientPolynomial_of_literature
#check @SparsePaving.rank_one_no_circuitHyperplanes
#check @SparsePaving.boolean_eq_one_of_recurrence
#check @SparsePaving.rankFour_lower_bound
#check @SparsePaving.paper_nonzero
#check @SparsePaving.paper_unimodal
#check @SparsePaving.paper_strict_iff
#check @SparsePaving.paper_corank_one
#check @SparsePaving.paper_first_difference_signs
#check @SparsePaving.paper_mode_iff
#check @SparsePaving.paper_terminal_positive
#check @SparsePaving.paper_degenerate_iff
#check @SparsePaving.coefficientPolynomial_mode_iff_manuscript
#check @SparsePaving.stable_family_construction
#check @SparsePaving.separated_johnson_step
#check @SparsePaving.codeSize_complement
#check @SparsePaving.realizable_iff_le_codeSize
#check @SparsePaving.realizable_4_5_iff
#check @SparsePaving.realizable_5_5_iff
#check @SparsePaving.realizable_5_8
#check @SparsePaving.fourth_exception_iff
#check @SparsePaving.fourth_exception_range
#check @SparsePaving.plateau_realizable
#check @SparsePaving.degenerate_parameters_realizable
#check @SparsePaving.sparse_paving_count_lower
#check @SparsePaving.rank_le_one_count
#check @SparsePaving.paper_logarithmic_unimodality

#print SparsePaving.AllPlateauParameters
#print SparsePaving.RankThreePlateau
#check @SparsePaving.paper_strict_iff_all_ranks
#check @SparsePaving.paper_rank_three_plateau
#check @SparsePaving.paper_rank_five_plateau
#check @SparsePaving.all_plateau_realizable

#print SparsePaving.NoSteiner4517
#check @SparsePaving.steiner_completion
#check @SparsePaving.codeSize_16_5_le_335
#check @SparsePaving.codeSize_17_6_le_949
#check @SparsePaving.fourth_exception_range_sharp

/- Equations (2.7)-(2.9) and (2.28)-(2.30), in manuscript order. -/
#check @SparsePaving.uniformCoeff_succ_m
#check @SparsePaving.uniformCoeff_succ_d
#check @SparsePaving.uniformCoeff_succ_i_full
#check @SparsePaving.normalizedDifference_succ_d
#check @SparsePaving.normalizedDifference_succ_m
#check @SparsePaving.normalizedDifference_succ_i

/- The two boundary polynomials, the critical interval and the terminal ratio. -/
#check @SparsePaving.boundary_residual_left
#check @SparsePaving.boundary_residual_right
#check @SparsePaving.boundaryS_product
#check @SparsePaving.critical_negative_lower_factored
#check @SparsePaving.critical_bridge_identity
#check @SparsePaving.terminalTau_odd
#check @SparsePaving.terminalTau_even
#check @SparsePaving.terminalF_lt_ratio
