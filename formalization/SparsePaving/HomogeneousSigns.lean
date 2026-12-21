import SparsePaving.ManuscriptInduction
import SparsePaving.IndexRecurrenceData

/-! The signs added to Proposition `prop:b-rec` follow from the same
correction-difference sign lemma as in its manuscript proof. -/
namespace SparsePaving

private theorem classifySigns (x : ℚ) (P : Prop)
    (hpos : P → 0 < x) (hneg : ¬P → x < 0) :
    (0 < x ↔ P) ∧ (x < 0 ↔ ¬P) := by
  constructor
  · constructor
    · intro hx
      by_contra hP
      exact lt_asymm hx (hneg hP)
    · exact hpos
  · constructor
    · intro hx hP
      exact lt_asymm (hpos hP) hx
    · exact hneg

/-- `Qd` changes sign only on `d = 3*i+1`, on its full manuscript domain. -/
theorem homogeneousQd_signs (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    (0 < recurrenceQd m d i ↔ d ≠ 3*i+1) ∧
    (recurrenceQd m d i < 0 ↔ d = 3*i+1) := by
  have hiQ : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdQ : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hmQ : (0 : ℚ) ≤ m := by positivity
  let A : ℚ := ((d : ℚ)-2*i)*(d-i+2)*(d+m+3)
  let B : ℚ := ((d : ℚ)-i-2)*(d+m+1)*(d-i+m+1)
  have hA : 0 < A := by
    have h1 : 0 < (d : ℚ)-2*i := by linarith
    have h2 : 0 < (d : ℚ)-i+2 := by linarith
    dsimp [A]
    positivity
  have hB : 0 < B := by
    have h1 : 0 < (d : ℚ)-i-2 := by linarith
    have h2 : 0 < (d : ℚ)-i+m+1 := by linarith
    dsimp [B]
    positivity
  have hformula : recurrenceQd m d i =
      A * signQuartic d i / (B * signQuartic ((d : ℚ)+1) i) := by
    rw [recurrenceQd_factored]
    dsimp [A, B]
    congr 1 <;> ring
  have hclassified := classifySigns (recurrenceQd m d i) (d ≠ 3*i+1) (by
    intro hcrit
    rw [hformula]
    by_cases hlow : d ≤ 3*i
    · have hQ := manuscript_signQuartic_neg_from_delta d i hd (by omega)
      have hnext := manuscript_signQuartic_neg_from_delta (d+1) i
        (by omega) (by omega)
      push_cast at hnext
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hA hQ)
        (mul_neg_of_pos_of_neg hB hnext)
    · have hQ := manuscript_signQuartic_pos_from_delta d i hi (by omega)
      have hnext := manuscript_signQuartic_pos_from_delta (d+1) i hi (by omega)
      push_cast at hnext
      exact div_pos (mul_pos hA hQ) (mul_pos hB hnext)) (by
    intro hcrit
    have he : d = 3*i+1 := by simpa using hcrit
    have hQ := manuscript_signQuartic_neg_from_delta d i hd (by omega)
    have hnext := manuscript_signQuartic_pos_from_delta (d+1) i hi (by omega)
    push_cast at hnext
    rw [hformula]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA hQ) (mul_pos hB hnext))
  simpa only [not_not] using hclassified

/-- The displayed factorization of `Qi`; no recurrence is assumed here. -/
theorem homogeneousQi_factored (m d i : ℚ) : recurrenceQi m d i =
    -((i+1)*(i+3)*(d-i-3)*(d+m-i)*signQuartic d i) /
      ((i+2)*(d-2*i-2)*(d-2*i-1)*(d-i+1)*signQuartic d (i+1)) := by
  unfold recurrenceQi recurrenceQiN recurrenceQiD signQuartic
  congr 1 <;> ring

/-- `Qi` is positive only on the three stated diagonals, restricted to
the coefficient-index recurrence domain. -/
theorem homogeneousQi_signs (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+5 ≤ d) :
    (0 < recurrenceQi m d i ↔ 3*i+2 ≤ d ∧ d ≤ 3*i+4) ∧
    (recurrenceQi m d i < 0 ↔ d < 3*i+2 ∨ 3*i+4 < d) := by
  have hiQ : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdQ : 2*(i : ℚ)+5 ≤ d := by exact_mod_cast hd
  have hmQ : (0 : ℚ) ≤ m := by positivity
  let A : ℚ := ((i : ℚ)+1)*(i+3)*(d-i-3)*(d+m-i)
  let B : ℚ := ((i : ℚ)+2)*(d-2*i-2)*(d-2*i-1)*(d-i+1)
  have hA : 0 < A := by
    have h1 : 0 < (d : ℚ)-i-3 := by linarith
    have h2 : 0 < (d : ℚ)+m-i := by linarith
    dsimp [A]
    positivity
  have hB : 0 < B := by
    have h1 : 0 < (d : ℚ)-2*i-2 := by linarith
    have h2 : 0 < (d : ℚ)-2*i-1 := by linarith
    have h3 : 0 < (d : ℚ)-i+1 := by linarith
    dsimp [B]
    positivity
  have hformula : recurrenceQi m d i =
      -(A * signQuartic d i) / (B * signQuartic d ((i : ℚ)+1)) := by
    rw [homogeneousQi_factored]
  have hclassified := classifySigns (recurrenceQi m d i)
      (3*i+2 ≤ d ∧ d ≤ 3*i+4) (by
    intro hcrit
    have hQ := manuscript_signQuartic_pos_from_delta d i hi hcrit.1
    have hnext := manuscript_signQuartic_neg_from_delta d (i+1) (by omega) (by omega)
    push_cast at hnext
    rw [hformula]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos hA hQ))
      (mul_neg_of_pos_of_neg hB hnext)) (by
    intro hcrit
    rw [hformula]
    by_cases hlow : d < 3*i+2
    · have hQ := manuscript_signQuartic_neg_from_delta d i (by omega) (by omega)
      have hnext := manuscript_signQuartic_neg_from_delta d (i+1) (by omega) (by omega)
      push_cast at hnext
      exact div_neg_of_pos_of_neg (neg_pos.mpr (mul_neg_of_pos_of_neg hA hQ))
        (mul_neg_of_pos_of_neg hB hnext)
    · have hQ := manuscript_signQuartic_pos_from_delta d i hi (by omega)
      have hnext := manuscript_signQuartic_pos_from_delta d (i+1) (by omega) (by omega)
      push_cast at hnext
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hA hQ)) (mul_pos hB hnext))
  have he : ¬(3*i+2 ≤ d ∧ d ≤ 3*i+4) ↔ d < 3*i+2 ∨ 3*i+4 < d := by omega
  exact ⟨hclassified.1, hclassified.2.trans he⟩

end SparsePaving
