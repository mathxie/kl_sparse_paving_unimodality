import SparsePaving
import Lean.Util.FoldConsts

/-! Check the actual transitive project dependencies of the main numerical
proofs. Merely importing a module or declaring a companion theorem does not
satisfy a requirement: its constant must occur in a reachable proof/value body.
Private project auxiliaries are included through their user-facing names.

This is an environment inspection command, not a mathematical axiom or a
replacement for kernel checking. A successful run certifies the listed proof
routes, not every detail of the manuscript-to-Lean correspondence. -/

open Lean

private def isProjectConstant (name : Name) : Bool :=
  ((privateToUserName? name).getD name).toString.startsWith "SparsePaving."

private def projectProofClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    unless seen.contains name do
      seen := seen.insert name
      if let some info := env.find? name then
        if let some value := info.value? (allowOpaque := true) then
          for used in value.getUsedConstants do
            if isProjectConstant used then
              todo := todo.push used
  return seen

run_cmd do
  let env ← getEnv
  let oldSignRoutes : Array Name := #[
    `SparsePaving.increasing_region,
    `SparsePaving.decreasing_small_ranks,
    `SparsePaving.decreasing_at_3i1,
    `SparsePaving.boundary_pair_factor,
    `SparsePaving.boundaryQuartic_interpolation,
    `SparsePaving.manuscript_corank_decreasing_quartic]
  let oldTerminalRoutes : Array Name := #[
    `SparsePaving.certificate_even_terminal_low,
    `SparsePaving.certificate_even_terminal_high,
    `SparsePaving.terminalG_difference,
    `SparsePaving.terminalG_hasDerivAt,
    `SparsePaving.terminalG_mono_before_real,
    `SparsePaving.terminalG_antitone_after_real]
  let oldCriticalRoutes : Array Name := #[
    `SparsePaving.manuscript_diagonal_recurrence3,
    `SparsePaving.critical_normalized_recurrence,
    `SparsePaving.critical_sandwich,
    `SparsePaving.critical_positive_initial,
    `SparsePaving.critical_lower_residual,
    `SparsePaving.critical_upper_residual,
    `SparsePaving.certificate_critical_lower,
    `SparsePaving.certificate_critical_upper,
    `SparsePaving.diagonalf3,
    `SparsePaving.diagonalg3,
    `SparsePaving.critical_positive_small_ranks,
    `SparsePaving.normalizedDifference_fixed_8_2_sharp,
    `SparsePaving.normalizedDifference_fixed_11_3_sharp,
    `SparsePaving.normalizedDifference_fixed_14_4_sharp]
  let specs : Array (Name × Array Name × Array Name) := #[
    (``SparsePaving.uniformCoeff_succ_i_full,
      #[``SparsePaving.uniformSummand_index_telescopes_full,
        ``SparsePaving.telescopingY_endpoint_full], #[]),
    (``SparsePaving.paper_strict_iff_all_ranks,
      #[``SparsePaving.paper_strict_iff, ``SparsePaving.rankThree_one_iff,
        ``SparsePaving.rankFour_gt_one, ``SparsePaving.strict_iff_linear,
        ``SparsePaving.boolean_eq_one_of_recurrence], #[]),
    (``SparsePaving.all_plateau_realizable,
      #[``SparsePaving.plateau_realizable, ``SparsePaving.stable_family_construction], #[]),
    (``SparsePaving.fourth_exception_range_sharp,
      #[``SparsePaving.steiner_completion, ``SparsePaving.codeSize_17_6_le_949,
        ``SparsePaving.separated_johnson_step], #[]),
    (``SparsePaving.paper_unimodal,
      #[``SparsePaving.boolean_eq_one_of_recurrence,
        ``SparsePaving.boolean_characteristic_sum,
        ``SparsePaving.boolean_eq_one_of_reflect,
        ``SparsePaving.coefficientPolynomial_of_literature,
        ``SparsePaving.uniformCoeff_above_degree,
        ``SparsePaving.polynomial_unimodal_of_natDegree_le_one,
        ``SparsePaving.globalFirstDifferenceSigns], #[]),
    (``SparsePaving.paper_strict_iff,
      #[``SparsePaving.coefficientPolynomial_strict_iff,
        ``SparsePaving.globalFirstDifferenceSigns], #[]),
    (``SparsePaving.paper_mode_iff,
      #[``SparsePaving.coefficientPolynomial_plateau_modes,
        ``SparsePaving.coefficientPolynomial_strict,
        ``SparsePaving.coefficientPolynomial_exception_unique_mode_manuscript,
        ``SparsePaving.predicted_mode], #[]),
    (``SparsePaving.paper_corank_one,
      #[``SparsePaving.rank_one_no_circuitHyperplanes,
        ``SparsePaving.corank_one_sparse_strict], #[]),
    (``SparsePaving.paper_degenerate_iff,
      #[``SparsePaving.nondegeneracy_classification,
        ``SparsePaving.rankFour_lower_bound,
        ``SparsePaving.terminal_coefficient_pos], #[]),
    (``SparsePaving.plateau_realizable,
      #[``SparsePaving.stable_family_construction,
        ``SparsePaving.separated_base_exchange,
        ``SparsePaving.blocks_9_5_18,
        ``SparsePaving.blocks_10_5_36,
        ``SparsePaving.blocks_11_5_66,
        ``SparsePaving.separated_johnson_step], #[]),
    (``SparsePaving.realizable_5_8,
      #[``SparsePaving.stable_family_construction,
        ``SparsePaving.blocks_13_5_123,
        ``SparsePaving.separated_complements], #[]),
    (``SparsePaving.fourth_exception_iff,
      #[``SparsePaving.stable_family_construction,
        ``SparsePaving.codeSize_complement], #[]),
    (``SparsePaving.fourth_exception_range,
      #[``SparsePaving.allCircuitHyperplanes_le_952,
        ``SparsePaving.separated_johnson_step], #[]),
    (``SparsePaving.degenerate_parameters_realizable,
      #[``SparsePaving.stable_family_construction,
        ``SparsePaving.blocks_7_3_7], #[]),
    (``SparsePaving.paper_logarithmic_unimodality,
      #[``SparsePaving.paper_unimodal,
        ``SparsePaving.stable_family_construction,
        ``SparsePaving.residue_separation,
        ``SparsePaving.rank_le_one_count,
        ``SparsePaving.sparse_paving_count_lower,
        ``SparsePaving.log_sub_two_pow_div_log_tendsto_one], #[]),
    (``SparsePaving.globalFirstDifferenceSigns,
      #[``SparsePaving.manuscript_increasing_region,
        ``SparsePaving.manuscript_decreasing_region,
        ``SparsePaving.manuscript_m_step_increasing,
        ``SparsePaving.manuscript_m_step_decreasing,
        ``SparsePaving.manuscript_signQuartic_pos_from_delta,
        ``SparsePaving.manuscript_signQuartic_neg_from_delta,
        ``SparsePaving.manuscript_delta_signQuartic_factor_pos,
        ``SparsePaving.manuscript_boundary_factor,
        ``SparsePaving.normalizedDifference_boundary_sharp,
        ``SparsePaving.boundary_affine_left,
        ``SparsePaving.boundary_affine_right,
        ``SparsePaving.boundaryPhi_pos,
        ``SparsePaving.boundaryS_pos,
        ``SparsePaving.boundaryQuarticReal_pos_of_endpoints,
        ``SparsePaving.boundaryQuarticReal_hasDerivAt,
        ``SparsePaving.boundaryQuarticReal_derivative_quotient_antitone,
        ``SparsePaving.delta_eq_correction_ratio,
        ``SparsePaving.correction_succ_ratio,
        ``SparsePaving.correction_pos,
        ``SparsePaving.correctionRatio_strictMono,
        ``SparsePaving.correctionRatio_upper_boundary_gap,
        ``SparsePaving.correctionRatio_lower_boundary_gap,
        ``SparsePaving.uniformCoeff_succ_i,
        ``SparsePaving.uniformSummand_index_telescopes,
        ``SparsePaving.uniformCoeff_index_telescoping_sum],
      oldSignRoutes),
    (``SparsePaving.globalStrictUnimodality,
      #[``SparsePaving.globalFirstDifferenceSigns,
        ``SparsePaving.manuscript_critical_negative,
        ``SparsePaving.critical_negative_below_boundary_from_one,
        ``SparsePaving.critical_corank_one_ratio,
        ``SparsePaving.critical_negative_interval,
        ``SparsePaving.critical_negative_initial,
        ``SparsePaving.critical_negative_upper_residual,
        ``SparsePaving.critical_negative_lower_residual,
        ``SparsePaving.critical_negative_lower_factored,
        ``SparsePaving.criticalI_pos,
        ``SparsePaving.critical_bridge_lower,
        ``SparsePaving.critical_bridge_identity,
        ``SparsePaving.critical_diagonal_sharp,
        ``SparsePaving.critical_bridge_sharp_residual,
        ``SparsePaving.critical_two_step_positive,
        ``SparsePaving.critical_two_step_residual,
        ``SparsePaving.critical_positive_tail,
        ``SparsePaving.critical_coefficient_difference_pos,
        ``SparsePaving.manuscript_diagonal_recurrence2,
        ``SparsePaving.manuscript_m_step_critical,
        ``SparsePaving.uniformCoeff_succ_d,
        ``SparsePaving.uniformCoeff_succ_i,
        ``SparsePaving.uniformSummand_rank_telescopes,
        ``SparsePaving.uniformSummand_index_telescopes],
      oldSignRoutes ++ oldCriticalRoutes),
    (``SparsePaving.nondegeneracy_classification,
      #[``SparsePaving.terminal_coefficient_pos,
        ``SparsePaving.uniformCoeff_fixed_rank_sum,
        ``SparsePaving.fixed_rank_base_sum,
        ``SparsePaving.uniformCoeff_terminal_odd,
        ``SparsePaving.uniformCoeff_terminal_even,
        ``SparsePaving.uniformCoeff_succ_d,
        ``SparsePaving.uniformSummand_rank_telescopes,
        ``SparsePaving.uniformCoeff_rank_telescoping_sum,
        ``SparsePaving.terminalF_lt_ratio,
        ``SparsePaving.terminalF_endpoints,
        ``SparsePaving.evenTauOverC_gt_min,
        ``SparsePaving.terminalF_low,
        ``SparsePaving.terminalG_forward_difference,
        ``SparsePaving.terminalG_mono_before,
        ``SparsePaving.terminalG_antitone_after,
        ``SparsePaving.terminalF_two_gt,
        ``SparsePaving.terminalF_twice_gt,
        ``SparsePaving.terminalF_tail_mono,
        ``SparsePaving.terminal_fraction_one_mono,
        ``SparsePaving.terminal_fraction_two_mono],
      oldTerminalRoutes),
    (``SparsePaving.predicted_mode,
      #[``SparsePaving.globalFirstDifferenceSigns,
        ``SparsePaving.critical_negative_interval,
        ``SparsePaving.critical_negative_initial,
        ``SparsePaving.critical_negative_upper_residual,
        ``SparsePaving.critical_negative_lower_residual,
        ``SparsePaving.critical_negative_lower_factored,
        ``SparsePaving.criticalI_pos,
        ``SparsePaving.critical_bridge_lower,
        ``SparsePaving.critical_bridge_identity,
        ``SparsePaving.critical_diagonal_sharp,
        ``SparsePaving.critical_bridge_sharp_residual,
        ``SparsePaving.critical_two_step_positive,
        ``SparsePaving.critical_two_step_residual,
        ``SparsePaving.critical_positive_tail,
        ``SparsePaving.critical_coefficient_difference_pos,
        ``SparsePaving.manuscript_diagonal_recurrence2,
        ``SparsePaving.manuscript_m_step_critical],
      oldSignRoutes ++ oldCriticalRoutes),
    (``SparsePaving.corank_one_strict,
      #[``SparsePaving.corank_one_ratio,
        ``SparsePaving.corankOneRatio_strictMono,
        ``SparsePaving.corankOneRatio_gt_one,
        ``SparsePaving.corankOneRatio_lt_one,
        ``SparsePaving.corankOneRatio_upper_boundary,
        ``SparsePaving.corankOneRatio_lower_boundary,
        ``SparsePaving.corankOneRatio_zero],
      #[])]
  let mut union : NameSet := {}
  let mut requiredCount := 0
  let mut forbiddenCount := 0
  for (root, required, forbidden) in specs do
    unless env.contains root do
      throwError "Missing proof-route root {root}"
    let seen := projectProofClosure env root
    for name in required do
      unless seen.contains name do
        throwError "Missing manuscript proof dependency {name} from {root}"
      requiredCount := requiredCount + 1
      logInfo m!"PROOF_ROUTE_REQUIRED {root} -> {name}"
    for name in forbidden do
      if seen.contains name then
        throwError "Historical proof dependency {name} remains reachable from {root}"
      forbiddenCount := forbiddenCount + 1
    for name in seen.toList do
      let userName := ((privateToUserName? name).getD name).toString
      if userName.startsWith "SparsePaving.terminalBernstein" then
        throwError "Historical terminal Bernstein certificate {name} remains reachable from {root}"
      union := union.insert name
    logInfo m!"PROOF_ROUTE_ROOT_PASS {root} project_nodes={seen.toList.length} required={required.size} forbidden={forbidden.size}"
  logInfo m!"PROOF_ROUTE_AUDIT_PASS roots={specs.size} distinct_project_nodes={union.toList.length} required_checks={requiredCount} forbidden_checks={forbiddenCount}"
