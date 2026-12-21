import SparsePaving.MainTheorems

/-! Interfaces for the manuscript received on 2026-09-30.

The numerical theorems below concern the explicit coefficient polynomial.  The
matroid transfer theorems retain `hformula`: the identification with the KL
polynomial has not been derived here from the abstract KL recursion.  In the
manuscript that published formula is applied to loopless sparse paving matroids.
It must not be supplied for matroids with loops merely by invoking an extension
of the KL invariant to such matroids.  The trivial rank/corank cases instead use
the separate hypothesis `htrivial` that their polynomial is 1.

The earlier proofs remain valid.  In particular, their intermediate upper
cutoffs in `ModeException` are consequences of `Admissible`, not claims that
every count up to those cutoffs is realizable.  The new predicate below gives
exactly the four lower thresholds displayed in the current manuscript.
-/

namespace SparsePaving

/-- The four exceptional families as stated in the current mode theorem. -/
def ManuscriptModeException (m d lam : ℕ) : Prop :=
  (m = 4 ∧ d = 5 ∧ 4 ≤ lam) ∨
  (m = 5 ∧ d = 5 ∧ 26 ≤ lam) ∨
  (m = 5 ∧ d = 8 ∧ 83 ≤ lam) ∨
  (m = 6 ∧ d = 11 ∧ 940 ≤ lam)

/-- The old upper cutoffs are redundant on the numerical admissible domain. -/
theorem modeException_iff_manuscript (m d lam : ℕ) (h : Admissible m d lam) :
    ModeException m d lam ↔ ManuscriptModeException m d lam := by
  constructor
  · unfold ModeException ManuscriptModeException
    omega
  · rintro (⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩)
    · exact Or.inl ⟨rfl, rfl, hl, admissible_bound_45 lam h⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, hl, admissible_bound_55 lam h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hl, admissible_bound_58 lam h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hl, admissible_bound_611 lam h⟩))

/-- Every sequence with at most two terms is unimodal. -/
theorem unimodal_of_length_le_one (c : ℕ → ℚ) (s : ℕ) (hs : s ≤ 1) :
    Unimodal c s := by
  by_cases hs0 : s = 0
  · subst s
    exact ⟨0, le_rfl, by intro i hi; omega, by intro i hi his; omega⟩
  have hs1 : s = 1 := by omega
  subst s
  by_cases hc : c 0 ≤ c 1
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      simpa only [hi0] using hc
    · intro i hi his
      omega
  · refine ⟨0, by omega, ?_, ?_⟩
    · intro i hi
      omega
    · intro i hi his
      have hi0 : i = 0 := by omega
      simpa only [hi0] using (le_of_not_ge hc)

theorem polynomial_unimodal_of_natDegree_le_one (P : Polynomial ℚ)
    (hP : P.natDegree ≤ 1) : Unimodal P.coeff P.natDegree :=
  unimodal_of_length_le_one P.coeff P.natDegree hP

/-- This includes rank zero and all ranks at most four, with actual degree. -/
theorem coefficientPolynomial_unimodal_low_rank (m d : ℕ) (lam : ℚ) (hd : d ≤ 4) :
    Unimodal (coefficientPolynomial m d lam).coeff
      (coefficientPolynomial m d lam).natDegree := by
  apply polynomial_unimodal_of_natDegree_le_one
  have hb := coefficientPolynomial_degree_le m d lam
  unfold degreeBound at hb
  omega

/-- The numerical polynomial for a free matroid is constant. -/
theorem coefficientPolynomial_zero_corank (d : ℕ) :
    coefficientPolynomial 0 d 0 = 1 := by
  ext j
  by_cases hj : j ≤ degreeBound d
  · rw [coefficientPolynomial_coeff 0 d 0 j hj]
    by_cases hj0 : j = 0
    · subst j
      simp
    · simp [coeff, uniformCoeff, Polynomial.coeff_one, hj0]
  · rw [coefficientPolynomial_coeff_above 0 d 0 j (by omega)]
    have hj0 : j ≠ 0 := by omega
    simp [Polynomial.coeff_one, hj0]

/-- Ordinary unimodality for every rank and corank of the numerical model.
The integrality of `lam` makes admissibility force `lam = 0` when `m = 0`
and `d > 0`; low ranks have at most two coefficients without any sign premise. -/
theorem coefficientPolynomial_unimodal_all_parameters (m d lam : ℕ)
    (h : Admissible m d lam) :
    Unimodal (coefficientPolynomial m d lam).coeff
      (coefficientPolynomial m d lam).natDegree := by
  by_cases hd : d ≤ 4
  · exact coefficientPolynomial_unimodal_low_rank m d lam hd
  have hd5 : 5 ≤ d := by omega
  by_cases hm0 : m = 0
  · subst m
    have hb : (lam : ℚ) ≤ 1 / ((d : ℚ) + 1) := by
      have hh := h.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      simpa only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one] using hh
    have hdq : (5 : ℚ) ≤ d := by exact_mod_cast hd5
    have hlt : (1 : ℚ) / ((d : ℚ) + 1) < 1 :=
      (div_lt_one (by positivity)).2 (by linarith)
    have hl : lam < 1 := by exact_mod_cast (hb.trans_lt hlt)
    have hl0 : lam = 0 := by omega
    subst lam
    rw [Nat.cast_zero, coefficientPolynomial_zero_corank]
    exact polynomial_unimodal_of_natDegree_le_one 1 (by simp)
  · exact coefficientPolynomial_unimodal_all_coranks m d lam (by omega) hd5 h

theorem coefficientPolynomial_mode_manuscript (m d lam : ℕ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam)
    (hex : ¬ ManuscriptModeException m d lam) :
    IsMode (coefficientPolynomial m d lam).coeff
      (coefficientPolynomial m d lam).natDegree (predictedMode m d) :=
  coefficientPolynomial_mode m d lam hm hd h
    (fun hold => hex ((modeException_iff_manuscript m d lam h).mp hold))

theorem coefficientPolynomial_exception_unique_mode_manuscript (m d lam : ℕ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam)
    (hex : ManuscriptModeException m d lam) :
    IsMode (coefficientPolynomial m d lam).coeff
      (coefficientPolynomial m d lam).natDegree (d / 3) ∧
      ∀ j, IsMode (coefficientPolynomial m d lam).coeff
        (coefficientPolynomial m d lam).natDegree j → j = d / 3 :=
  coefficientPolynomial_exception_unique_mode m d lam hm hd h
    ((modeException_iff_manuscript m d lam h).mpr hex)

/-- The positive-corank transfer now covers every rank and uses actual degree.
As with all `_of_formula` theorems, the published KL identification is an input. -/
theorem matroid_unimodal_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hm : 1 ≤ m) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m + d)
    (hformula : P = coefficientPolynomial m d (allCircuitHyperplanes M E).card) :
    Unimodal P.coeff P.natDegree := by
  rw [hformula]
  by_cases hd : d ≤ 4
  · exact coefficientPolynomial_unimodal_low_rank m d _ hd
  · exact coefficientPolynomial_unimodal_all_parameters m d _
      (allCircuitHyperplanes_admissible M E m d hm (by omega) hrank hE hn)

/-- All rank/corank cases in the manuscript's ordinary unimodality theorem.
For rank or corank zero, `htrivial` supplies the separately established `P = 1`;
the published nontrivial coefficient formula is required only for positive
rank and corank.  No abstract KL recursion is introduced by this interface. -/
theorem matroid_unimodal_all_ranks_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hrank : M.eRank = d) (hE : (E : Set α) = M.E) (hn : E.card = m + d)
    (htrivial : m = 0 ∨ d = 0 → P = 1)
    (hformula : 1 ≤ m → 1 ≤ d →
      P = coefficientPolynomial m d (allCircuitHyperplanes M E).card) :
    Unimodal P.coeff P.natDegree := by
  by_cases ht : m = 0 ∨ d = 0
  · rw [htrivial ht]
    exact polynomial_unimodal_of_natDegree_le_one 1 (by simp)
  · have hm : 1 ≤ m := by omega
    have hd : 1 ≤ d := by omega
    exact matroid_unimodal_of_formula M E m d P hm hrank hE hn (hformula hm hd)

/-- Strictness is equivalent to exclusion of exactly the three plateaux. -/
theorem matroid_strict_iff_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hm : 1 ≤ m) (hd : 5 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m + d)
    (hformula : P = coefficientPolynomial m d (allCircuitHyperplanes M E).card) :
    StrictlyUnimodal P.coeff P.natDegree ↔
      ¬ PlateauParameters m d (allCircuitHyperplanes M E).card := by
  rw [hformula]
  exact coefficientPolynomial_strict_iff m d _ hm hd
    (allCircuitHyperplanes_admissible M E m d hm (by omega) hrank hE hn)

theorem matroid_mode_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m + d)
    (hformula : P = coefficientPolynomial m d (allCircuitHyperplanes M E).card)
    (hex : ¬ ManuscriptModeException m d (allCircuitHyperplanes M E).card) :
    IsMode P.coeff P.natDegree (predictedMode m d) := by
  rw [hformula]
  exact coefficientPolynomial_mode_manuscript m d _ hm hd
    (allCircuitHyperplanes_admissible M E m d (by omega) (by omega) hrank hE hn) hex

theorem matroid_exception_unique_mode_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m + d)
    (hformula : P = coefficientPolynomial m d (allCircuitHyperplanes M E).card)
    (hex : ManuscriptModeException m d (allCircuitHyperplanes M E).card) :
    IsMode P.coeff P.natDegree (d / 3) ∧
      ∀ j, IsMode P.coeff P.natDegree j → j = d / 3 := by
  rw [hformula]
  exact coefficientPolynomial_exception_unique_mode_manuscript m d _ hm hd
    (allCircuitHyperplanes_admissible M E m d (by omega) (by omega) hrank hE hn) hex

end SparsePaving
