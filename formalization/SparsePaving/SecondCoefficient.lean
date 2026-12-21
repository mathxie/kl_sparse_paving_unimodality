import SparsePaving.FirstCoefficient
import SparsePaving.Normalization

namespace SparsePaving

theorem uniformDifference_one (m d : ℕ) (hd : 5 ≤ d) :
    deltaI (uniformCoeff m d) 1 =
      ((m : ℚ)+d)*(m+d+1)/2 +
      (Nat.choose (m+d) m : ℚ)*d*(-2*(d+1)+(d^2-5*d+2)*m)/(2*(m+1)*(m+2)) := by
  unfold deltaI
  rw [uniformCoeff_succ_i m d 1 (by omega) (by omega), uniformCoeff_one m d (by omega),
    summandProduct_normalization m d 1 (by omega) (by omega)]
  simp only [binomialFactor, Nat.choose_one_right, Nat.cast_one, Nat.reduceAdd]
  rw [Nat.cast_choose_two]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
  unfold indexBoundaryFactor
  have hmq : (0 : ℚ) ≤ m := by positivity
  have hdq : (5 : ℚ) ≤ d := by exact_mod_cast hd
  norm_num
  field_simp (disch := linarith only [hmq, hdq])
  ring

theorem delta_one (d : ℕ) (hd : 5 ≤ d) :
    delta d 1 = ((d : ℚ)^3-6*d^2+5*d+3)/3 := by
  rw [delta_eq_quartic d 1 (by omega) (by omega)]
  simp only [Nat.choose_one_right, Nat.cast_one, Nat.reduceAdd]
  rw [Nat.cast_choose_two]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
  have hdq : (5 : ℚ) ≤ d := by exact_mod_cast hd
  field_simp (disch := linarith only [hdq])
  unfold signQuartic
  ring

theorem delta_one_pos (d : ℕ) (hd : 5 ≤ d) : 0 < delta d 1 := by
  exact delta_pos_from_ratio (by omega) (by omega)

/-- The polynomial ν(m,d) in the comparison of the first two positive indices. -/
def secondNu (m d : ℚ) : ℚ :=
  d^3*m-4*d^3-3*d^2*m+18*d^2-4*d*m-26*d-6*m-12

theorem secondCoeff_gt_first_paper_large (m d : ℕ) (lam : ℚ)
    (hm : 4 ≤ m) (hd : 6 ≤ d) (hrange : 5 ≤ m ∨ 8 ≤ d) (hlam : Admissible m d lam) :
    0 < deltaI (coeff m d lam) 1 := by
  rw [coeff_difference, uniformDifference_one m d (by omega)]
  have hmq : (4 : ℚ) ≤ m := by exact_mod_cast hm
  have hdq : (6 : ℚ) ≤ d := by exact_mod_cast hd
  have hC : (0 : ℚ) < Nat.choose (m+d) m := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m+d)
  have hbound : lam ≤ (Nat.choose (m+d) m : ℚ)/((m : ℚ)+1) := by
    apply hlam.2.trans
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right (min_le_left (1/((m : ℚ)+1)) (1/((d : ℚ)+1))) hC.le
  have hδ := delta_one_pos d (by omega)
  have hpoly : 0 < secondNu m d := by
    unfold secondNu
    by_cases hm5 : 5 ≤ m
    · have hh : (5 : ℚ) ≤ m := by exact_mod_cast hm5
      have ha : 0 ≤ (m : ℚ)-5 := by linarith
      have hc : 0 ≤ (d : ℚ)-6 := by linarith
      have he : (d : ℚ)^3*m-4*d^3-3*d^2*m+18*d^2-4*d*m-26*d-6*m-12 =
          (m-5)*((d-6)^3+15*(d-6)^2+68*(d-6)+78)+
            (d-6)^3+21*(d-6)^2+98*(d-6)+6 := by ring
      rw [he]
      positivity
    · have hm4 : m = 4 := by omega
      have hd8 : (8 : ℚ) ≤ d := by exact_mod_cast (by omega : 8 ≤ d)
      have hc : 0 ≤ (d : ℚ)-8 := by linarith
      subst m
      have he : (d : ℚ)^3*4-4*d^3-3*d^2*4+18*d^2-4*d*4-26*d-6*4-12 =
          6*((d-8)^2+9*(d-8)+2) := by ring
      have hp : (0 : ℚ) < 6*((d-8)^2+9*(d-8)+2) := by positivity
      norm_num only [Nat.cast_ofNat] at *
      nlinarith only [he,hp]
  have hf : delta d 1/((m : ℚ)+1) <
      (d : ℚ)*(-2*(d+1)+(d^2-5*d+2)*m)/(2*(m+1)*(m+2)) := by
    rw [delta_one d (by omega)]
    apply (sub_pos).1
    have he : (d : ℚ)*(-2*(d+1)+(d^2-5*d+2)*m)/(2*(m+1)*(m+2)) -
        ((d^3-6*d^2+5*d+3)/3)/(m+1) =
        secondNu m d/(6*(m+1)*(m+2)) := by
      unfold secondNu
      field_simp (disch := linarith only [hmq])
      ring
    rw [he]
    exact div_pos hpoly (by positivity)
  have hmul := mul_lt_mul_of_pos_left hf hC
  have hlamδ := mul_le_mul_of_nonneg_right hbound hδ.le
  have hterm : (0 : ℚ) < (m+d)*(m+d+1)/2 := by positivity
  have he : (Nat.choose (m+d) m : ℚ)*(delta d 1/((m : ℚ)+1)) =
      (Nat.choose (m+d) m : ℚ)/((m : ℚ)+1)*delta d 1 := by ring
  rw [he] at hmul
  have he' : (Nat.choose (m+d) m : ℚ)*
      ((d : ℚ)*(-2*(d+1)+(d^2-5*d+2)*m)/(2*(m+1)*(m+2))) =
      (Nat.choose (m+d) m : ℚ)*d*(-2*(d+1)+(d^2-5*d+2)*m)/(2*(m+1)*(m+2)) := by ring
  rw [he'] at hmul
  linarith only [hmul, hlamδ, hterm]

/-- Compatibility entry; the proof uses the manuscript's larger domain. -/
theorem secondCoeff_gt_first_large (m d : ℕ) (lam : ℚ)
    (hm : 4 ≤ m) (hd : 9 ≤ d) (h : Admissible m d lam) :
    0 < deltaI (coeff m d lam) 1 :=
  secondCoeff_gt_first_paper_large m d lam hm (by omega) (Or.inr (by omega)) h

end SparsePaving
