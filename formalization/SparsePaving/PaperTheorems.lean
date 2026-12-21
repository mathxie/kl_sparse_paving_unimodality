import SparsePaving.Realizability
import SparsePaving.RankBoundary

/-! Theorems 1.1, 1.2 and 1.3. See AllRanks for the full strictness statement.

K and U denote the matroid and uniform polynomials, with scalars extended to ℚ.
The inputs below state the literature identities separately. They do not assume
any coefficient inequality, mode, counting bound or asymptotic conclusion. -/

namespace SparsePaving
open Finset Filter Topology
variable {α : Type*} [DecidableEq α]

theorem rank_one_no_circuitHyperplanes (M : Matroid α) (E : Finset α)
    (hl : M.Loopless) (hr : M.eRank = 1) : allCircuitHyperplanes M E = ∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro H hH
  unfold allCircuitHyperplanes at hH
  obtain ⟨_, hc, hk⟩ := mem_filter.mp hH
  have h1 := circuitHyperplane_card M H 1 (by simpa using hr) hc hk
  obtain ⟨e, rfl⟩ := card_eq_one.mp h1
  have ht := Matroid.loopless_iff_forall_isCircuit.mp hl _ hc
  rw [coe_singleton] at ht
  exact Set.not_nontrivial_singleton ht

/-- The uniform polynomial has the prescribed constant coefficient, degree bound,
and positive-index coefficients in the range of equation eq:u-def-sum. -/
def UniformFormula (U : ℕ → ℕ → Polynomial ℚ) : Prop :=
  ∀ m d, 1 ≤ m → 1 ≤ d → (U m d).coeff 0 = 1 ∧
    (U m d).natDegree ≤ degreeBound d ∧
    ∀ i, 1 ≤ i → i ≤ degreeBound d → (U m d).coeff i = uniformCoeff m d i

theorem uniformFormula_coeff {U : ℕ → ℕ → Polynomial ℚ} (hu : UniformFormula U)
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (i : ℕ) :
    (U m d).coeff i = uniformCoeff m d i := by
  obtain ⟨h0, hb, hi⟩ := hu m d hm hd
  by_cases h : i = 0
  · simp [h, h0]
  by_cases h' : i ≤ degreeBound d
  · exact hi i (by omega) h'
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (U m d).natDegree < i)]
  unfold degreeBound at h'
  exact (uniformCoeff_above_degree m d i (by omega) (by omega)).symm

/-- In particular this handles the top index when the polynomial of rank d-1
has smaller degree. -/
theorem coefficientPolynomial_of_literature {U : ℕ → ℕ → Polynomial ℚ}
    (hu : UniformFormula U) {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    {P : Polynomial ℚ} {lam : ℕ}
    (hs : P = U m d - (lam : ℚ) • (U 1 d - U 1 (d-1))) :
    P = coefficientPolynomial m d lam := by
  ext i
  rw [hs, Polynomial.coeff_sub, Polynomial.coeff_smul, Polynomial.coeff_sub, smul_eq_mul,
    uniformFormula_coeff hu hm (by omega : 1 ≤ d),
    uniformFormula_coeff hu le_rfl (by omega : 1 ≤ d),
    uniformFormula_coeff hu le_rfl (by omega : 1 ≤ d-1)]
  by_cases hi : i ≤ degreeBound d
  · rw [coefficientPolynomial_coeff _ _ _ _ hi]
    rfl
  rw [coefficientPolynomial_coeff_above _ _ _ _ (by omega)]
  unfold degreeBound at hi
  rw [uniformCoeff_above_degree m d i (by omega) (by omega),
    uniformCoeff_above_degree 1 d i (by omega) (by omega),
    uniformCoeff_above_degree 1 (d-1) i (by omega) (by omega)]
  ring

/-- The KL degree bound, specialized Boolean recursion and the two cited formulas.
Only the low ranks require the separate degree bound in this interface. -/
structure PaperInputs (K : Matroid α → Polynomial ℚ) (U : ℕ → ℕ → Polynomial ℚ) : Prop where
  uniform : UniformFormula U
  constant : ∀ M, M.Loopless → (K M).coeff 0 = 1
  low : ∀ (M : Matroid α) (d : ℕ), M.Loopless → M.eRank = d → d ≤ 4 →
    (K M).natDegree ≤ degreeBound d
  boolean : ∀ (M : Matroid α) (E : Finset α) (d : ℕ), (E : Set α) = M.E →
    M.eRank = d → E.card = d → 3 ≤ d → ∃ B, BooleanKLRecurrence B d ∧ K M = B d
  correction : ∀ (M : Matroid α) (E : Finset α) (m d : ℕ), M.Loopless →
    IsSparsePaving M → (E : Set α) = M.E → M.eRank = d → E.card = m+d →
    1 ≤ m → 2 ≤ d →
    K M = U m d - ((allCircuitHyperplanes M E).card : ℚ) • (U 1 d - U 1 (d-1))

variable {K : Matroid α → Polynomial ℚ} {U : ℕ → ℕ → Polynomial ℚ}
  (H : PaperInputs K U) (M : Matroid α) (E : Finset α) (m d : ℕ)
  (hl : M.Loopless) (hp : IsSparsePaving M) (hE : (E : Set α) = M.E)
  (hr : M.eRank = d) (hn : E.card = m+d)
include H hl hp hE hr hn

omit hp hE hr hn [DecidableEq α] in
theorem paper_nonzero : K M ≠ 0 := by
  intro h
  have hc := H.constant M hl
  simp [h] at hc

omit [DecidableEq α] in
theorem PaperInputs.formula (hm : 1 ≤ m) (hd : 2 ≤ d) :
    K M = coefficientPolynomial m d (allCircuitHyperplanes M E).card :=
  coefficientPolynomial_of_literature H.uniform hm hd (H.correction M E m d hl hp hE hr hn hm hd)

theorem paper_unimodal : Unimodal (K M).coeff (K M).natDegree := by
  apply matroid_unimodal_of_recurrence_and_formula M E m d _ hr hE hn (H.low M d hl hr)
  · intro hm hd
    exact H.boolean M E d hE hr (by omega) (by omega)
  · intro hm hd
    exact H.formula M E m d hl hp hE hr hn hm (by omega)

theorem paper_first_difference_signs (hm : 2 ≤ m) (hd : 5 ≤ d) :
    FirstDifferenceSigns (K M).coeff d := by
  have h := allCircuitHyperplanes_admissible M E m d (by omega) (by omega) hr hE hn
  have hs := globalFirstDifferenceSigns m d _ hm hd h
  rw [H.formula M E m d hl hp hE hr hn (by omega) (by omega)]
  constructor
  · intro i hi hib
    rw [deltaI, coefficientPolynomial_coeff _ _ _ _ (by unfold degreeBound; omega),
      coefficientPolynomial_coeff _ _ _ _ (by unfold degreeBound; omega)]
    exact hs.1 i hi hib
  · intro i hi hib
    rw [deltaI, coefficientPolynomial_coeff _ _ _ _ (by omega),
      coefficientPolynomial_coeff _ _ _ _ (by omega)]
    exact hs.2 i hi hib

theorem paper_terminal_positive (hm : 2 ≤ m) (hd : 5 ≤ d) :
    0 < (K M).coeff (degreeBound d) := by
  rw [H.formula M E m d hl hp hE hr hn (by omega) (by omega),
    coefficientPolynomial_coeff _ _ _ _ le_rfl]
  exact terminal_coefficient_pos m d _ hm hd
    (allCircuitHyperplanes_admissible M E m d (by omega) (by omega) hr hE hn)

/-- Lemma 2.1 includes rank one, outside the sparse paving correction formula. -/
theorem paper_corank_one (hm : m = 1) (hd : 1 ≤ d) :
    let lam := (allCircuitHyperplanes M E).card
    lam ≤ 1 ∧ StrictUnimodalAt (K M).coeff (K M).natDegree ((d-lam)/3) := by
  subst m
  by_cases hd1 : d = 1
  · subst d
    have he := rank_one_no_circuitHyperplanes M E hl (by simpa using hr)
    have hb := H.low M 1 hl hr (by decide)
    have hzero : (K M).natDegree = 0 := by unfold degreeBound at hb; omega
    simp [he, hzero, StrictUnimodalAt]
  · have h := allCircuitHyperplanes_admissible M E 1 d le_rfl hd hr hE hn
    rw [H.formula M E 1 d hl hp hE hr hn le_rfl (by omega)]
    refine ⟨?_, coefficientPolynomial_strictAt (corank_one_sparse_strict d _ hd h)⟩
    rcases corank_one_lambda d _ h with he | he <;> omega

theorem paper_strict_iff (hm : 1 ≤ m) (hd : 5 ≤ d) :
    StrictlyUnimodal (K M).coeff (K M).natDegree ↔
      ¬ PlateauParameters m d (allCircuitHyperplanes M E).card :=
  matroid_strict_iff_of_formula M E m d _ hm hd hr hE hn
    (H.formula M E m d hl hp hE hr hn hm (by omega))

theorem paper_mode_iff (hm : 2 ≤ m) (hd : 5 ≤ d) (j : ℕ) :
    let lam := (allCircuitHyperplanes M E).card
    IsMode (K M).coeff (K M).natDegree j ↔
      (PlateauParameters m d lam ∧ (j = 1 ∨ j = 2)) ∨
      (¬ PlateauParameters m d lam ∧
        ((ManuscriptModeException m d lam ∧ j = d / 3) ∨
         (¬ ManuscriptModeException m d lam ∧ j = predictedMode m d))) :=
  matroid_mode_iff_of_formula M E m d j _ hm hd hr hE hn
    (H.formula M E m d hl hp hE hr hn (by omega) (by omega))

theorem paper_degenerate_iff (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (K M).natDegree ≠ degreeBound d ↔ DegenerateParameters m d (allCircuitHyperplanes M E).card :=
  matroid_nondegeneracy_of_degree_and_formula M E m d _ hm hd hr hE hn
    (fun hd' => H.low M d hl hr (by omega))
    (fun hd' => H.formula M E m d hl hp hE hr hn hm (by omega))

omit H hl hp hE hr hn in
theorem paper_logarithmic_unimodality {P : Matroid ℕ → Polynomial ℚ}
    (h : PaperInputs P U)
    (hPV : Tendsto (fun n => Real.log (labelledMatroids n IsSparsePaving).card /
      Real.log (labelledMatroids n (fun _ => True)).card) atTop (𝓝 1)) :
    Tendsto (fun n => Real.log (labelledMatroids n
      (fun A => A.Loopless ∧ Unimodal (P A).coeff (P A).natDegree)).card /
      Real.log (labelledMatroids n (fun _ => True)).card) atTop (𝓝 1) := by
  apply logarithmic_unimodality_of_sparse_paving _ _ hPV
  intro n A hA hL hs
  have he := A.eRank_le_encard_ground
  rw [hA, Set.encard_coe_eq_coe_finsetCard, card_range] at he
  obtain ⟨r, hrank, hle⟩ := ENat.le_coe_iff.mp he
  exact paper_unimodal h A (range n) (n-r) r hL hs hA.symm hrank
    (by rw [card_range]; omega)

end SparsePaving
