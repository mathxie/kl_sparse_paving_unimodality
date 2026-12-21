import SparsePaving.FirstCoefficientBounds

/-! Statements of the global numerical goals. `GlobalUnimodality.lean` proves
both propositions without additional mathematical hypotheses. -/

namespace SparsePaving

/-- The numerical unimodality statement for every admissible rational parameter.
This is stronger than requiring an integer, realizable circuit-hyperplane count.
The proof is `globalUnimodality` in `GlobalUnimodality.lean`. -/
def GlobalUnimodalityTarget : Prop :=
  ∀ (m d : ℕ) (lam : ℚ), 2 ≤ m → 5 ≤ d → Admissible m d lam →
    Unimodal (coeff m d lam) (degreeBound d)

/-- The global interior sign statement, exactly as in Section 3. -/
def GlobalFirstDifferenceSignsTarget : Prop :=
  ∀ (m d : ℕ) (lam : ℚ), 2 ≤ m → 5 ≤ d → Admissible m d lam →
    FirstDifferenceSigns (coeff m d lam) d

/-- Reduction from the global sign statement to unimodality. -/
theorem globalUnimodality_of_globalFirstDifferenceSigns
    (h : GlobalFirstDifferenceSignsTarget) : GlobalUnimodalityTarget := by
  intro m d lam hm hd hlam
  exact coeff_unimodal_of_firstDifferenceSigns hm hd hlam (h m d lam hm hd hlam)

end SparsePaving
