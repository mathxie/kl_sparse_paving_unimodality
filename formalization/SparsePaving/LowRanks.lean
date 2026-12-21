import SparsePaving.TerminalPositive
import SparsePaving.FirstCoefficient

namespace SparsePaving

theorem rankThree_choose (m : ℕ) :
    (Nat.choose (m+3) m : ℚ) = ((m:ℚ)+1)*(m+2)*(m+3)/6 := by
  rw [Nat.choose_symm_add]
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.ascFactorial_eq_factorial_mul_choose m 3)
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at h
  linarith

theorem rankFour_choose (m : ℕ) :
    (Nat.choose (m+4) m : ℚ) = ((m:ℚ)+1)*(m+2)*(m+3)*(m+4)/24 := by
  rw [Nat.choose_symm_add]
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.ascFactorial_eq_factorial_mul_choose m 4)
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at h
  linarith

theorem coeff_rankThree (m : ℕ) (lam : ℚ) :
    coeff m 3 lam 1 = (m:ℚ)*(m+3)/2-2*lam := by
  change uniformCoeff m 3 1-lam*correction 3 1 = _
  have hc : correction 3 1 = 2 := by norm_num [correction,uniformCoeff,Finset.sum_range_succ,Nat.choose]
  rw [hc,uniformCoeff_one m 3 (by omega),rankThree_choose]
  have hm : (m:ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem coeff_rankFour (m : ℕ) (lam : ℚ) :
    coeff m 4 lam 1 = (m:ℚ)*(m+4)*(m+5)/6-3*lam := by
  rw [coeff_one m 4 lam (by omega),rankFour_choose]
  have hm : (m:ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem admissible_left (m d : ℕ) (lam : ℚ) (h : Admissible m d lam) :
    lam ≤ (Nat.choose (m+d) m : ℚ)/((m:ℚ)+1) := by
  have hh := h.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hh

theorem rankThree_bound (m : ℕ) (lam : ℚ) (h : Admissible m 3 lam) :
    lam ≤ ((m:ℚ)+2)*(m+3)/6 := by
  have hb := admissible_left m 3 lam h
  rw [rankThree_choose] at hb
  have hm : (m:ℚ)+1 ≠ 0 := by positivity
  have he : (((m:ℚ)+1)*(m+2)*(m+3)/6)/(m+1) = ((m:ℚ)+2)*(m+3)/6 := by field_simp
  rwa [he] at hb

theorem rankThree_pos_large (m : ℕ) (lam : ℚ) (hm : 5 ≤ m) (h : Admissible m 3 lam) :
    0 < coeff m 3 lam 1 := by
  rw [coeff_rankThree]
  have hb := rankThree_bound m lam h
  have hmq : (5:ℚ) ≤ m := by exact_mod_cast hm
  have hp : 0 < ((m:ℚ)-4)*(m+3) := mul_pos (by linarith) (by positivity)
  nlinarith

theorem rankThree_zero_iff (m lam : ℕ) (hm : 2 ≤ m) (h : Admissible m 3 lam) :
    coeff m 3 lam 1 = 0 ↔ m = 4 ∧ lam = 7 := by
  constructor
  · intro hz
    by_cases hm5 : 5 ≤ m
    · exact False.elim ((ne_of_gt (rankThree_pos_large m lam hm5 h)) hz)
    rw [coeff_rankThree] at hz
    interval_cases m
    · norm_num at hz
      have he : 2*lam = 5 := by exact_mod_cast (show (2:ℚ)*lam=5 by linarith)
      omega
    · norm_num at hz
      have he : 2*lam = 9 := by exact_mod_cast (show (2:ℚ)*lam=9 by linarith)
      omega
    · refine ⟨rfl,?_⟩
      exact_mod_cast (show (lam:ℚ)=7 by norm_num at hz; linarith)
  · rintro ⟨rfl,rfl⟩
    norm_num [coeff_rankThree]

theorem rankFour_lower_bound (m : ℕ) (lam : ℚ) (h : Admissible m 4 lam) :
    ((m:ℚ)+4)*(m^2+5*m-18)/24 ≤ coeff m 4 lam 1 := by
  have hb := admissible_left m 4 lam h
  rw [rankFour_choose] at hb
  have hm0 : (m:ℚ)+1 ≠ 0 := by positivity
  have he : (((m:ℚ)+1)*(m+2)*(m+3)*(m+4)/24)/(m+1) = ((m:ℚ)+2)*(m+3)*(m+4)/24 := by field_simp
  rw [he] at hb
  rw [coeff_rankFour]
  linarith

theorem rankFour_pos (m : ℕ) (lam : ℚ) (hm : 2 ≤ m) (h : Admissible m 4 lam) :
    0 < coeff m 4 lam 1 := by
  by_cases hm3 : 3 ≤ m
  · have hmq : (3:ℚ) ≤ m := by exact_mod_cast hm3
    have hf : 0 < (m:ℚ)^2+5*m-18 := by nlinarith [sq_nonneg ((m:ℚ)-3)]
    exact lt_of_lt_of_le (div_pos (mul_pos (by positivity) hf) (by norm_num))
      (rankFour_lower_bound m lam h)
  · have hm2 : m = 2 := by omega
    subst m
    norm_num [Admissible,Nat.choose] at h
    have hb : 5 ≤ coeff 2 4 lam 1 := by norm_num [coeff_rankFour]; linarith [h.2]
    exact lt_of_lt_of_le (by norm_num) hb

end SparsePaving
