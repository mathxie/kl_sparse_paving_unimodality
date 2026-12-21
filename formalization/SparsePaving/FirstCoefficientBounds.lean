import SparsePaving.FirstCoefficient

/-! Lemma `lem:a1-positive`, over the entire parameter range. -/

namespace SparsePaving

theorem firstCoeff_lower_bound {m d : ℕ} {lam : ℚ} (hd : 5 ≤ d)
    (h : Admissible m d lam) :
    (Nat.choose (m+d) m : ℚ) / (m+1) - (m+d) ≤ coeff m d lam 1 := by
  have hB : (0 : ℚ) ≤ Nat.choose (m+d) m := by positivity
  have hlam : lam ≤ (Nat.choose (m+d) m : ℚ) / (m+1) := by
    calc
      lam ≤ _ := h.2
      _ ≤ 1/((m : ℚ)+1) * (Nat.choose (m+d) m : ℚ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hB
      _ = _ := by ring
  have hd' : (5 : ℚ) ≤ d := by exact_mod_cast hd
  have hh := mul_le_mul_of_nonneg_right hlam (by linarith : (0 : ℚ) ≤ d-1)
  rw [coeff_one m d lam (by omega)]
  calc
    _ = (d : ℚ)/(m+1) * (Nat.choose (m+d) m : ℚ) - (m+d) -
      ((Nat.choose (m+d) m : ℚ)/(m+1))*(d-1) := by ring
    _ ≤ _ := by linarith

private theorem choose_add_three (n : ℕ) :
    (Nat.choose (n+3) 3 : ℚ) = ((n : ℚ)+1)*(n+2)*(n+3)/6 := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.ascFactorial_eq_factorial_mul_choose n 3)
  norm_num [Nat.ascFactorial_succ, Nat.factorial] at h
  linarith

private theorem choose_five_div (m : ℕ) :
    (Nat.choose (m+5) m : ℚ) / (m+1) = ((m : ℚ)+2)*(m+3)*(m+4)*(m+5)/120 := by
  rw [rankFive_choose]
  have hm : (m : ℚ)+1 ≠ 0 := by positivity
  field_simp

private theorem choose_five_gt {m : ℕ} (hm : 5 ≤ m) :
    2*(m : ℚ)+1 < (Nat.choose (m+5) m : ℚ)/(m+1) := by
  rw [choose_five_div]
  have hx : 0 ≤ (m : ℚ)-5 := by exact_mod_cast (by omega : (0 : ℤ) ≤ m-5)
  have hp : 0 < ((m : ℚ)-5)^4+34*(m-5)^3+431*(m-5)^2+2174*(m-5)+3720 := by positivity
  nlinarith

private theorem choose_row_mono_left {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n/2) :
    Nat.choose n a ≤ Nat.choose n b := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ b hab ih =>
    intro hb
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Symmetry and monotonicity up to the middle of a binomial row give the
lower bound used in the current proof of Lemma `lem:a1-positive`. -/
private theorem choose_four_le_of_middle {n k : ℕ} (hn : 8 ≤ n)
    (hk : 4 ≤ k) (hkn : k ≤ n-4) : Nat.choose n 4 ≤ Nat.choose n k := by
  by_cases hhalf : k ≤ n/2
  · exact choose_row_mono_left hk hhalf
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose_row_mono_left (by omega) (by omega)

private theorem choose_first_ratio (m d : ℕ) (hd : 1 ≤ d) :
    (Nat.choose (m+d) m : ℚ)/(m+1) = (Nat.choose (m+d) (d-1) : ℚ)/d := by
  have he := Nat.choose_succ_right_eq (m+d) (d-1)
  rw [Nat.sub_add_cancel hd, show m+d-(d-1) = m+1 by omega,
    Nat.choose_symm_of_eq_add (show m+d = d+m by omega)] at he
  have hq := congrArg (fun n : ℕ => (n : ℚ)) he
  push_cast at hq
  apply (div_eq_div_iff (by positivity) (by exact_mod_cast (by omega : d ≠ 0))).mpr
  exact hq

private theorem cast_choose_four (n : ℕ) (hn : 4 ≤ n) :
    (Nat.choose n 4 : ℚ) = (n : ℚ)*(n-1)*(n-2)*(n-3)/24 := by
  have h := congrArg (fun k : ℕ => (k : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose n 4)
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  push_cast [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n)] at h
  nlinarith only [h]

theorem firstCoeff_gt_one {m d : ℕ} {lam : ℚ} (hm : 2 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) : 1 < coeff m d lam 1 := by
  have hdq : (5 : ℚ) ≤ d := by exact_mod_cast hd
  by_cases hm2 : m = 2
  · subst m
    have hB : (0 : ℚ) ≤ Nat.choose (2+d) 2 := by positivity
    have hlam : lam ≤ (Nat.choose (2+d) 2 : ℚ)/(d+1) := by
      calc
        lam ≤ _ := h.2
        _ ≤ 1/((d : ℚ)+1) * (Nat.choose (2+d) 2 : ℚ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hB
        _ = _ := by ring
    rw [Nat.cast_choose_two] at hlam
    push_cast at hlam
    have hlam' : lam ≤ ((d : ℚ)+2)/2 := by
      have he : ((2+(d : ℚ))*(2+d-1)/2)/(d+1) = (d+2)/2 := by field_simp; ring
      rwa [he] at hlam
    have hh := mul_le_mul_of_nonneg_right hlam' (by linarith : (0 : ℚ) ≤ d-1)
    have hbound : ((d : ℚ)+2)*(d-3)*(d+1)/6 ≤ coeff 2 d lam 1 := by
      rw [coeff_one 2 d lam (by omega), Nat.cast_choose_two]
      push_cast
      norm_num
      nlinarith only [hh]
    have hx : 0 ≤ (d : ℚ)-5 := by linarith
    have hp : 0 ≤ ((d : ℚ)-5)^3+15*(d-5)^2+68*(d-5) := by positivity
    have h14 : (14 : ℚ) ≤ ((d : ℚ)+2)*(d-3)*(d+1)/6 := by nlinarith only [hp]
    linarith only [hbound, h14]
  · have hm3 : 3 ≤ m := by omega
    let n := m+d
    have hn : 8 ≤ n := by dsimp [n]; omega
    have hnq : (8 : ℚ) ≤ n := by exact_mod_cast hn
    have hd0 : (0 : ℚ) < d := by linarith
    have hmq : (3 : ℚ) ≤ m := by exact_mod_cast hm3
    have hdn : (d : ℚ) ≤ n-3 := by dsimp [n]; push_cast; linarith only [hmq]
    have lower : (Nat.choose n m : ℚ)/(m+1)-(n : ℚ) ≤ coeff m d lam 1 := by
      simpa [n] using firstCoeff_lower_bound hd h
    have hrow : (Nat.choose n 4 : ℚ) ≤ Nat.choose n (d-1) := by
      exact_mod_cast choose_four_le_of_middle hn (by omega : 4 ≤ d-1)
        (by dsimp [n]; omega : d-1 ≤ n-4)
    have hdiv := div_le_div_of_nonneg_right hrow hd0.le
    have hden := div_le_div_of_nonneg_left
      (show (0 : ℚ) ≤ Nat.choose n 4 by positivity) hd0 hdn
    have hratio : (Nat.choose n m : ℚ)/(m+1) = (Nat.choose n (d-1) : ℚ)/d :=
      choose_first_ratio m d (by omega)
    have hbound : (n : ℚ)*(((n : ℚ)-1)*(n-2)/24-1) ≤ coeff m d lam 1 := by
      calc
        _ = (Nat.choose n 4 : ℚ)/((n : ℚ)-3)-n := by
          rw [cast_choose_four n (by omega)]
          field_simp (disch := linarith only [hnq])
        _ ≤ (Nat.choose n (d-1) : ℚ)/d-n :=
          sub_le_sub_right (hden.trans hdiv) n
        _ = (Nat.choose n m : ℚ)/(m+1)-n := by rw [hratio]
        _ ≤ _ := lower
    have hprod : (42 : ℚ) ≤ ((n : ℚ)-1)*(n-2) := by
      nlinarith [sq_nonneg ((n : ℚ)-8)]
    have hscalar : (3 : ℚ)/4 ≤ ((n : ℚ)-1)*(n-2)/24-1 := by linarith only [hprod]
    have hmul := mul_le_mul_of_nonneg_left hscalar (show (0 : ℚ) ≤ n by positivity)
    have h6 : (6 : ℚ) ≤ 3*(n : ℚ)/4 := by linarith only [hnq]
    nlinarith only [hbound, hmul, h6]

/-- The global conclusion of Section 3, conditional only on its interior sign theorem. -/
theorem coeff_unimodal_of_firstDifferenceSigns {m d : ℕ} {lam : ℚ}
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam)
    (hsigns : FirstDifferenceSigns (coeff m d lam) d) :
    Unimodal (coeff m d lam) (degreeBound d) := by
  apply unimodal_of_firstDifferenceSigns hd _ hsigns
  simpa using firstCoeff_gt_one hm hd h

end SparsePaving
