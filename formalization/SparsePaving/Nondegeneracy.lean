import SparsePaving.CorankOne
import SparsePaving.LowRanks
import SparsePaving.PolynomialBridge
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace SparsePaving

def DegenerateParameters (m d lam : ℕ) : Prop :=
  (m = 1 ∧ 3 ≤ d ∧ d % 2 = 1 ∧ lam = 1) ∨ (m = 4 ∧ d = 3 ∧ lam = 7)

theorem corank_one_terminal_zero_iff (d lam : ℕ) (hd : 1 ≤ d) (h : Admissible 1 d lam) :
    coeff 1 d lam (degreeBound d) = 0 ↔ 3 ≤ d ∧ d % 2 = 1 ∧ lam = 1 := by
  by_cases hd2 : d ≤ 2
  · have he : degreeBound d = 0 := by unfold degreeBound; omega
    simp only [he,coeff_zero,one_ne_zero,false_iff]
    omega
  rcases corank_one_lambda d lam h with rfl | rfl
  · simp only [Nat.cast_zero,coeff_lambda_zero]
    have hp := uniformCoeff_corank_one_pos d (degreeBound d) (by unfold degreeBound; omega)
    constructor
    · intro hz
      exact False.elim ((ne_of_gt hp) hz)
    · rintro ⟨_,_,he⟩
      omega
  · simp only [Nat.cast_one,coeff_corank_one_lambda_one,and_true]
    by_cases hodd : d % 2 = 1
    · constructor
      · intro _
        exact ⟨by omega,hodd⟩
      · intro _
        exact uniformCoeff_above_degree 1 (d-1) (degreeBound d)
          (by unfold degreeBound; omega) (by unfold degreeBound; omega)
    · have hp := uniformCoeff_corank_one_pos (d-1) (degreeBound d) (by unfold degreeBound; omega)
      constructor
      · intro hz
        exact False.elim ((ne_of_gt hp) hz)
      · rintro ⟨_,he⟩
        contradiction

theorem terminal_zero_iff (m d lam : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (h : Admissible m d lam) :
    coeff m d lam (degreeBound d) = 0 ↔ DegenerateParameters m d lam := by
  by_cases hm1 : m = 1
  · subst m
    rw [corank_one_terminal_zero_iff d lam hd h]
    simp only [DegenerateParameters,true_and,show ¬ (1:ℕ)=4 by omega,false_and,or_false]
  by_cases hd5 : 5 ≤ d
  · have hp := terminal_coefficient_pos m d lam (by omega) hd5 h
    constructor
    · intro hz
      exact False.elim ((ne_of_gt hp) hz)
    · intro he
      rcases he with ⟨he,_,_,_⟩ | ⟨_,he,_⟩ <;> omega
  by_cases hd3 : d = 3
  · subst d
    rw [show degreeBound 3 = 1 by rfl,rankThree_zero_iff m lam (by omega) h]
    simp only [DegenerateParameters,hm1,false_and,false_or,true_and]
  by_cases hd4 : d = 4
  · subst d
    have hp := rankFour_pos m lam (by omega) h
    change coeff m 4 lam 1 = 0 ↔ DegenerateParameters m 4 lam
    constructor
    · intro hz
      exact False.elim ((ne_of_gt hp) hz)
    · intro he
      rcases he with ⟨he,_,_,_⟩ | ⟨_,he,_⟩ <;> omega
  · have he : degreeBound d = 0 := by unfold degreeBound; omega
    rw [he,coeff_zero]
    constructor
    · norm_num
    · intro he
      rcases he with ⟨_,he,_,_⟩ | ⟨_,he,_⟩ <;> omega

theorem coefficientPolynomial_degree_le (m d : ℕ) (lam : ℚ) :
    (coefficientPolynomial m d lam).natDegree ≤ degreeBound d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  exact coefficientPolynomial_coeff_above m d lam

theorem coefficientPolynomial_nondegenerate (m d : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam) :
    (coefficientPolynomial m d lam).natDegree = degreeBound d := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (coefficientPolynomial_degree_le m d lam)
  rw [coefficientPolynomial_coeff m d lam _ le_rfl]
  exact ne_of_gt (terminal_coefficient_pos m d lam hm hd h)

theorem polynomial_degree_drop_iff (m d : ℕ) (lam : ℚ) :
    (coefficientPolynomial m d lam).natDegree < degreeBound d ↔
      coeff m d lam (degreeBound d) = 0 := by
  have hb := coefficientPolynomial_degree_le m d lam
  constructor
  · intro hd
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt hd
    rwa [coefficientPolynomial_coeff m d lam _ le_rfl] at hc
  · intro hz
    by_contra hnot
    have he : (coefficientPolynomial m d lam).natDegree = degreeBound d := by omega
    have hn : coefficientPolynomial m d lam ≠ 0 := by
      intro hez
      have hc := coefficientPolynomial_coeff m d lam 0 (by omega)
      rw [hez,Polynomial.coeff_zero,coeff_zero] at hc
      norm_num at hc
    have hc : (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hn
    rw [he,coefficientPolynomial_coeff m d lam _ le_rfl,hz] at hc
    exact hc rfl

theorem nondegeneracy_classification (m d lam : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (h : Admissible m d lam) :
    (coefficientPolynomial m d lam).natDegree < degreeBound d ↔ DegenerateParameters m d lam := by
  rw [polynomial_degree_drop_iff,terminal_zero_iff m d lam hm hd h]

end SparsePaving
