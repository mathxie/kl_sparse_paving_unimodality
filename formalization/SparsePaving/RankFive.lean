import SparsePaving.Shape
import Mathlib.Data.Nat.Choose.Cast

/-! The actual finite-sum coefficients in rank five, for every corank.
No recurrence or sign oracle is used in this file. -/

namespace SparsePaving

private theorem rankFive_summand (h : ℕ) :
    (Nat.choose (5+h-1) (h+1+1) : ℚ) = ((h : ℚ)+4)*(h+3)/2 := by
  rw [Nat.choose_symm_of_eq_add (b := 2) (by omega), Nat.cast_choose_two]
  have ht : 5+h-1 = h+4 := by omega
  rw [ht]
  push_cast
  ring

private theorem rankFive_sum (m : ℕ) :
    (∑ h ∈ Finset.range m, (Nat.choose (5+h-1) (h+1+1) : ℚ)) =
      (m : ℚ)*(m^2+9*m+26)/6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, rankFive_summand]
    push_cast
    ring

theorem uniformCoeff_rankFive_one (m : ℕ) :
    uniformCoeff m 5 1 = (m : ℚ)*(m+5)*(m^2+9*m+26)/24 := by
  simp only [uniformCoeff, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
    Nat.choose_one_right, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul]
  rw [rankFive_sum]
  push_cast
  ring

private theorem sum_successors (m : ℕ) :
    (∑ h ∈ Finset.range m, ((h : ℚ)+1)) = (m : ℚ)*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem uniformCoeff_rankFive_two (m : ℕ) :
    uniformCoeff m 5 2 = (m : ℚ)*(m+1)*(m+4)*(m+5)/12 := by
  have ht (h : ℕ) : 5+h-2 = h+2+1 := by omega
  have hu (h : ℕ) : h+2-1 = h+1 := by omega
  simp only [uniformCoeff, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, ht,
    hu, Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_succ_self_right,
    Nat.cast_add, Nat.cast_one]
  rw [sum_successors, Nat.cast_choose_two]
  push_cast
  ring

theorem coeff_rankFive_one (m : ℕ) (lam : ℚ) :
    coeff m 5 lam 1 = (m : ℚ)*(m+5)*(m^2+9*m+26)/24 - 4*lam := by
  rw [coeff, uniformCoeff_rankFive_one]
  norm_num [uniformCoeff, Finset.sum_range_succ, Nat.choose]
  ring

theorem coeff_rankFive_two (m : ℕ) (lam : ℚ) :
    coeff m 5 lam 2 = (m : ℚ)*(m+1)*(m+4)*(m+5)/12 - 5*lam := by
  rw [coeff, uniformCoeff_rankFive_two]
  norm_num [uniformCoeff, Finset.sum_range_succ, Nat.choose]
  ring

theorem rankFive_choose (m : ℕ) :
    (Nat.choose (m+5) m : ℚ) =
      ((m : ℚ)+1)*(m+2)*(m+3)*(m+4)*(m+5)/120 := by
  rw [Nat.choose_symm_add]
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.ascFactorial_eq_factorial_mul_choose m 5)
  norm_num [Nat.ascFactorial_succ, Nat.factorial] at h
  linarith

theorem rankFive_first_gt_one {m : ℕ} {lam : ℚ} (hm : 2 ≤ m)
    (h : Admissible m 5 lam) : 1 < coeff m 5 lam 1 := by
  rw [coeff_rankFive_one]
  have hl := h.2
  by_cases hm5 : 5 ≤ m
  · have hmq : (5 : ℚ) ≤ m := by exact_mod_cast hm5
    have hB : (0 : ℚ) ≤ Nat.choose (m+5) m := by positivity
    have hbound : lam ≤ (Nat.choose (m+5) m : ℚ) / ((m : ℚ)+1) := by
      calc
        lam ≤ _ := hl
        _ ≤ 1 / ((m : ℚ)+1) * (Nat.choose (m+5) m : ℚ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hB
        _ = _ := by ring
    rw [rankFive_choose] at hbound
    have hne : (m : ℚ)+1 ≠ 0 := by positivity
    have he : (((m : ℚ)+1)*(m+2)*(m+3)*(m+4)*(m+5)/120) / (m+1) =
        ((m : ℚ)+2)*(m+3)*(m+4)*(m+5)/120 := by field_simp
    rw [he] at hbound
    have hp : 0 < (m : ℚ)^4+14*m^3+71*m^2-86*m := by
      have hx : 0 ≤ (m : ℚ)-5 := by linarith
      have heq : (m : ℚ)^4+14*m^3+71*m^2-86*m =
          (m-5)^4+34*(m-5)^3+431*(m-5)^2+2174*(m-5)+3720 := by ring
      rw [heq]
      positivity
    nlinarith
  · interval_cases m <;> norm_num [Admissible, Nat.choose] at h ⊢ <;> linarith [h.2]

/-- Unconditional in all coranks `m ≥ 2`, for `eq:a-coeff`. -/
theorem rankFive_unimodal {m : ℕ} {lam : ℚ} (hm : 2 ≤ m)
    (h : Admissible m 5 lam) : Unimodal (coeff m 5 lam) (degreeBound 5) := by
  apply unimodal_of_firstDifferenceSigns (by decide)
  · simpa using rankFive_first_gt_one hm h
  · constructor
    · intro i hi hi'
      norm_num at hi'
      omega
    · intro i hi hi'
      norm_num [degreeBound] at hi hi'
      omega

end SparsePaving
