import SparsePaving.Manuscript

/-! The complete set of modes in Theorem 1.2 and the paragraph following it. -/

namespace SparsePaving

/-- At each of the three plateaus the only modes are the two positive indices. -/
theorem coefficientPolynomial_plateau_modes (m d lam j : ℕ)
    (hm : 2 ≤ m) (h : Admissible m d lam) (hp : PlateauParameters m d lam) :
    IsMode (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree j ↔
      j = 1 ∨ j = 2 := by
  obtain ⟨rfl, ht⟩ := hp
  rw [coefficientPolynomial_nondegenerate m 5 lam hm le_rfl h]
  change IsMode (coefficientPolynomial m 5 lam).coeff 2 j ↔ j = 1 ∨ j = 2
  have hlt : (coefficientPolynomial m 5 lam).coeff 0 < (coefficientPolynomial m 5 lam).coeff 1 := by
    rw [coefficientPolynomial_coeff m 5 lam 0 (by decide), coeff_zero,
      coefficientPolynomial_coeff m 5 lam 1 (by decide)]
    exact firstCoeff_gt_one hm le_rfl h
  have heq : (coefficientPolynomial m 5 lam).coeff 1 = (coefficientPolynomial m 5 lam).coeff 2 := by
    rw [coefficientPolynomial_coeff m 5 lam 1 (by decide),
      coefficientPolynomial_coeff m 5 lam 2 (by decide)]
    apply (rankFive_plateau_iff hm h).mpr
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  constructor
  · intro hj
    have hjb := hj.1
    have hj0 : j ≠ 0 := by
      intro h0
      subst j
      exact (not_le_of_gt hlt) (hj.2 1 (by decide))
    omega
  · have h1 : IsMode (coefficientPolynomial m 5 lam).coeff 2 1 := by
      refine ⟨by decide, ?_⟩
      intro k hk
      interval_cases k
      · exact hlt.le
      · exact le_rfl
      · exact heq.ge
    rintro (rfl | rfl)
    · exact h1
    · exact ⟨le_rfl, fun k hk => (h1.2 k hk).trans heq.le⟩

/-- On the actual degree range, the modes are exactly the two plateau indices,
the shifted mode in the four exceptional families, or the unique predicted mode. -/
theorem coefficientPolynomial_mode_iff_manuscript (m d lam j : ℕ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam) :
    IsMode (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree j ↔
      (PlateauParameters m d lam ∧ (j = 1 ∨ j = 2)) ∨
      (¬ PlateauParameters m d lam ∧
        ((ManuscriptModeException m d lam ∧ j = d / 3) ∨
         (¬ ManuscriptModeException m d lam ∧ j = predictedMode m d))) := by
  by_cases hp : PlateauParameters m d lam
  · simpa [hp] using coefficientPolynomial_plateau_modes m d lam j hm h hp
  by_cases he : ManuscriptModeException m d lam
  · obtain ⟨hmode, hu⟩ := coefficientPolynomial_exception_unique_mode_manuscript m d lam hm hd h he
    simp [hp, he]
    exact ⟨hu j, by rintro rfl; exact hmode⟩
  · have hmode := coefficientPolynomial_mode_manuscript m d lam hm hd h he
    obtain ⟨r, hr⟩ := coefficientPolynomial_strict m d lam (by omega) hd h hp
    have hu := hr.unique_mode.2
    simp [hp, he]
    exact ⟨fun hj => (hu j hj).trans (hu _ hmode).symm, by rintro rfl; exact hmode⟩

/-- Transfer the exact mode classification to a matroid using the published
coefficient formula and the proved bound for its circuit-hyperplanes. -/
theorem matroid_mode_iff_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d j : ℕ) (P : Polynomial ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m + d)
    (hformula : P = coefficientPolynomial m d (allCircuitHyperplanes M E).card) :
    let lam := (allCircuitHyperplanes M E).card
    IsMode P.coeff P.natDegree j ↔
      (PlateauParameters m d lam ∧ (j = 1 ∨ j = 2)) ∨
      (¬ PlateauParameters m d lam ∧
        ((ManuscriptModeException m d lam ∧ j = d / 3) ∨
         (¬ ManuscriptModeException m d lam ∧ j = predictedMode m d))) := by
  rw [hformula]
  exact coefficientPolynomial_mode_iff_manuscript m d _ j hm hd
    (allCircuitHyperplanes_admissible M E m d (by omega) (by omega) hrank hE hn)

end SparsePaving
