import SparsePaving.Manuscript
import Mathlib.Algebra.Polynomial.Reverse

/-! Boundary cases in Theorems 1.1 and 1.3.

For Boolean matroids the KL recursion is written as a sum over all subsets,
with the rank of the contraction and the characteristic polynomial of the
restriction already substituted.  The specialization to this recursion is
an input, as are the cited formulas for positive corank in the ranges below.
-/

namespace SparsePaving

open Polynomial

/-- The reduced Boolean equation and the KL degree bound determine the polynomial.
For each allowed index, the coefficient on the reflected side vanishes. -/
theorem boolean_eq_one_of_reflect (d : ℕ) (P : Polynomial ℚ) (hd : 1 ≤ d)
    (hdeg : P.natDegree ≤ degreeBound d)
    (hrec : reflect d P = P + X ^ d - 1) : P = 1 := by
  unfold degreeBound at hdeg
  ext i
  by_cases hi : i ≤ P.natDegree
  · have h := congrArg (fun Q : Polynomial ℚ => Q.coeff i) hrec
    simp only [coeff_reflect, revAt_le (by omega : i ≤ d),
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < d - i),
      coeff_sub, coeff_add, coeff_X_pow, if_neg (by omega : i ≠ d), add_zero] at h
    exact sub_eq_zero.mp h.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
    simp [Polynomial.coeff_one, show i ≠ 0 by omega]

/-- The rank-zero value, degree bound and Boolean recursion through rank `d`. -/
def BooleanKLRecurrence (B : ℕ → Polynomial ℚ) (d : ℕ) : Prop :=
  B 0 = 1 ∧ ∀ n, 1 ≤ n → n ≤ d →
    (B n).natDegree ≤ degreeBound n ∧
    reflect n (B n) =
      ∑ F ∈ (Finset.range n).powerset, (X - 1) ^ F.card * B (n - F.card)

/-- Sum of the characteristic polynomials of all Boolean restrictions. -/
theorem boolean_characteristic_sum (n : ℕ) :
    (∑ F ∈ (Finset.range n).powerset, (X - 1 : Polynomial ℚ) ^ F.card) = X ^ n := by
  have h := (Finset.prod_add_one (f := fun _ : ℕ => (X - 1 : Polynomial ℚ)) (Finset.range n)).symm
  simpa [Finset.prod_const] using h

theorem booleanKLRecurrence_one (d : ℕ) : BooleanKLRecurrence (fun _ => 1) d := by
  refine ⟨rfl, ?_⟩
  intro n _ _
  refine ⟨by simp, ?_⟩
  simp only [mul_one, boolean_characteristic_sum, reflect_one]

/-- Induction on the Boolean rank.  The empty flat contributes `B n`;
all other contractions have smaller rank. -/
theorem boolean_eq_one_of_recurrence (B : ℕ → Polynomial ℚ) (d : ℕ)
    (hB : BooleanKLRecurrence B d) : B d = 1 := by
  suffices h : ∀ n, n ≤ d → B n = 1 from h d le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnd
    by_cases hn : n = 0
    · exact hn.symm ▸ hB.1
    obtain ⟨hdeg, hrec⟩ := hB.2 n (by omega) hnd
    apply boolean_eq_one_of_reflect n (B n) (by omega) hdeg
    have hsum := boolean_characteristic_sum n
    have hem := Finset.empty_mem_powerset (Finset.range n)
    rw [hrec, ← Finset.add_sum_erase _ _ hem, ← hsum, ← Finset.add_sum_erase _ _ hem]
    simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero]
    have hs : (∑ F ∈ (Finset.range n).powerset.erase ∅, (X - 1) ^ F.card * B (n - F.card)) =
        ∑ F ∈ (Finset.range n).powerset.erase ∅, (X - 1 : Polynomial ℚ) ^ F.card := by
      refine Finset.sum_congr rfl ?_
      intro F hF
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hF).1)
      rw [ih (n - F.card) (by omega) (by omega), mul_one]
    rw [hs]
    abel

/-- For ranks up to four the KL degree bound suffices. In higher rank
the two cases use the Boolean recursion or the published coefficient formula,
according to whether the corank is zero or positive. -/
theorem matroid_unimodal_of_recurrence_and_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hrank : M.eRank = d) (hE : (E : Set α) = M.E) (hn : E.card = m + d)
    (hdeg : d ≤ 4 → P.natDegree ≤ degreeBound d)
    (hboolean : m = 0 → 5 ≤ d → ∃ B, BooleanKLRecurrence B d ∧ P = B d)
    (hformula : 1 ≤ m → 5 ≤ d →
      P = coefficientPolynomial m d (allCircuitHyperplanes M E).card) :
    Unimodal P.coeff P.natDegree := by
  by_cases hlow : d ≤ 4
  · apply polynomial_unimodal_of_natDegree_le_one
    have hb := hdeg hlow
    unfold degreeBound at hb
    omega
  by_cases hz : m = 0
  · obtain ⟨B, hB, hP⟩ := hboolean hz (by omega)
    rw [hP, boolean_eq_one_of_recurrence B d hB]
    exact polynomial_unimodal_of_natDegree_le_one 1 (by simp)
  · exact matroid_unimodal_of_formula M E m d P (by omega) hrank hE hn
      (hformula (by omega) (by omega))

/-- In ranks one and two the degree bound is zero.  No coefficient
identification is needed there for the degree classification. -/
theorem matroid_nondegeneracy_of_degree_and_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m + d)
    (hdeg : d ≤ 2 → P.natDegree ≤ degreeBound d)
    (hformula : 3 ≤ d → P = coefficientPolynomial m d (allCircuitHyperplanes M E).card) :
    P.natDegree ≠ degreeBound d ↔ DegenerateParameters m d (allCircuitHyperplanes M E).card := by
  by_cases hlow : d ≤ 2
  · have he : P.natDegree = degreeBound d := by
      have hb := hdeg hlow
      unfold degreeBound at hb ⊢
      omega
    simp only [he, ne_eq, not_true_eq_false, false_iff]
    rintro (⟨_, hd', _, _⟩ | ⟨_, hd', _⟩) <;> omega
  · have hf := hformula (by omega)
    have hb : P.natDegree ≤ degreeBound d := by
      rw [hf]
      exact coefficientPolynomial_degree_le m d _
    rw [← matroid_nondegeneracy_of_formula M E m d P hm hd hrank hE hn hf]
    omega

end SparsePaving
