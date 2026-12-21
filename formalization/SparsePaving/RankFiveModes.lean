import SparsePaving.RankFive

/-! Complete rank-five comparison, including the three plateau triples. -/

namespace SparsePaving

theorem rankFive_middle_difference (m : ℕ) (lam : ℚ) :
    deltaI (coeff m 5 lam) 1 = (m : ℚ)*(m+5)*(m^2+m-18)/24-lam := by
  simp only [deltaI, show (1 : ℕ)+1 = 2 by rfl, coeff_rankFive_two, coeff_rankFive_one]
  ring

theorem rankFive_middle_pos {m : ℕ} {lam : ℚ} (hm : 7 ≤ m)
    (h : Admissible m 5 lam) : 0 < deltaI (coeff m 5 lam) 1 := by
  rw [rankFive_middle_difference]
  have hm' : (7 : ℚ) ≤ m := by exact_mod_cast hm
  have hB : (0 : ℚ) ≤ Nat.choose (m+5) m := by positivity
  have hl : lam ≤ (Nat.choose (m+5) m : ℚ)/(m+1) := by
    calc
      lam ≤ _ := h.2
      _ ≤ 1/((m : ℚ)+1) * (Nat.choose (m+5) m : ℚ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hB
      _ = _ := by ring
  rw [rankFive_choose] at hl
  have hne : (m : ℚ)+1 ≠ 0 := by positivity
  have he : (((m : ℚ)+1)*(m+2)*(m+3)*(m+4)*(m+5)/120)/(m+1) =
      ((m : ℚ)+2)*(m+3)*(m+4)*(m+5)/120 := by field_simp
  rw [he] at hl
  have hx : 0 ≤ (m : ℚ)-7 := by linarith
  have hp : 0 < ((m : ℚ)+5)*((m-7)^3+20*(m-7)^2+104*(m-7)+85) := by positivity
  nlinarith

theorem rankFive_plateau_iff {m : ℕ} {lam : ℚ} (hm : 2 ≤ m)
    (h : Admissible m 5 lam) :
    coeff m 5 lam 1 = coeff m 5 lam 2 ↔
      (m = 4 ∧ lam = 3) ∨ (m = 5 ∧ lam = 25) ∨ (m = 6 ∧ lam = 66) := by
  constructor
  · intro heq
    have hz : deltaI (coeff m 5 lam) 1 = 0 := by simp [deltaI, ← heq]
    by_cases hm7 : 7 ≤ m
    · have hp := rankFive_middle_pos hm7 h
      linarith
    · rw [rankFive_middle_difference] at hz
      interval_cases m <;> norm_num at hz ⊢ <;> simp_all <;> linarith [h.1]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num [coeff_rankFive_one, coeff_rankFive_two]

theorem rankFive_strict_of_ne {m : ℕ} {lam : ℚ} (hm : 2 ≤ m)
    (h : Admissible m 5 lam) (hne : coeff m 5 lam 1 ≠ coeff m 5 lam 2) :
    StrictUnimodalAt (coeff m 5 lam) (degreeBound 5) 1 ∨
      StrictUnimodalAt (coeff m 5 lam) (degreeBound 5) 2 := by
  have hf : coeff m 5 lam 0 < coeff m 5 lam 1 := by
    simpa using rankFive_first_gt_one hm h
  rcases lt_or_gt_of_ne hne with hl | hl
  · right
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> assumption
    · intro i hi hs
      norm_num [degreeBound] at hs
      omega
  · left
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      simpa [this] using hf
    · intro i hi hs
      have : i = 1 := by norm_num [degreeBound] at hs; omega
      simpa [this] using hl

theorem plateau_453 : coeff 4 5 3 0 = 1 ∧ coeff 4 5 3 1 = 105 ∧ coeff 4 5 3 2 = 105 := by
  norm_num [coeff_rankFive_one, coeff_rankFive_two]

theorem plateau_555 : coeff 5 5 25 0 = 1 ∧ coeff 5 5 25 1 = 100 ∧ coeff 5 5 25 2 = 100 := by
  norm_num [coeff_rankFive_one, coeff_rankFive_two]

theorem plateau_6566 : coeff 6 5 66 0 = 1 ∧ coeff 6 5 66 1 = 55 ∧ coeff 6 5 66 2 = 55 := by
  norm_num [coeff_rankFive_one, coeff_rankFive_two]

end SparsePaving
