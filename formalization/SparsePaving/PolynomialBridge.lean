import SparsePaving.GlobalUnimodality
import SparsePaving.CircuitHyperplanes
import Mathlib.Algebra.Polynomial.Coeff

namespace SparsePaving
open Polynomial

/-- The polynomial given by the explicit coefficients in the manuscript. -/
noncomputable def coefficientPolynomial (m d : ℕ) (lam : ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (degreeBound d+1), Polynomial.monomial i (coeff m d lam i)

theorem coefficientPolynomial_coeff (m d : ℕ) (lam : ℚ) (i : ℕ)
    (hi : i ≤ degreeBound d) : (coefficientPolynomial m d lam).coeff i = coeff m d lam i := by
  classical
  simp [coefficientPolynomial, Polynomial.coeff_monomial,
    show i < degreeBound d+1 by omega]

theorem coefficientPolynomial_coeff_above (m d : ℕ) (lam : ℚ) (i : ℕ)
    (hi : degreeBound d < i) : (coefficientPolynomial m d lam).coeff i = 0 := by
  classical
  simp [coefficientPolynomial, Polynomial.coeff_monomial,
    show ¬ i < degreeBound d+1 by omega]

theorem unimodal_of_coefficient_formula (m d : ℕ) (lam : ℚ) (P : Polynomial ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam)
    (hcoeff : ∀ i, i ≤ degreeBound d → P.coeff i = coeff m d lam i) :
    Unimodal P.coeff (degreeBound d) := by
  obtain ⟨r,hr,hinc,hdec⟩ := globalUnimodality m d lam hm hd h
  refine ⟨r,hr,?_,?_⟩
  · intro i hi
    rw [hcoeff i (by omega), hcoeff (i+1) (by omega)]
    exact hinc i hi
  · intro i hi his
    rw [hcoeff i (by omega), hcoeff (i+1) (by omega)]
    exact hdec i hi his

theorem coefficientPolynomial_unimodal (m d : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam) :
    Unimodal (coefficientPolynomial m d lam).coeff (degreeBound d) :=
  unimodal_of_coefficient_formula m d lam _ hm hd h (coefficientPolynomial_coeff m d lam)

/-- Application to an actual matroid. The only additional input is the published
coefficient formula; admissibility of its actual circuit-hyperplane count is proved.
This does not assert that the formula has been derived from the KL recursion. -/
theorem matroid_polynomial_unimodal_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m+d)
    (hcoeff : ∀ i, i ≤ degreeBound d →
      P.coeff i = coeff m d (allCircuitHyperplanes M E).card i) :
    Unimodal P.coeff (degreeBound d) :=
  unimodal_of_coefficient_formula m d _ P hm hd
    (allCircuitHyperplanes_admissible M E m d (by omega) (by omega) hrank hE hn) hcoeff

end SparsePaving
