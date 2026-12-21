import SparsePaving.RecurrenceM

namespace SparsePaving

/-- The three binomial factors in the inhomogeneous terms of Section 2. -/
def summandProduct (m d i : ℕ) : ℚ :=
  (Nat.choose (i+m-1) m : ℚ) * Nat.choose (d+m) i * Nat.choose (d-i+m) (i+m+1)

theorem choose_pred_succ (n k : ℕ) (hk : k+1 ≤ n) :
    (Nat.choose (n-1) (k+1) : ℚ) =
      (Nat.choose n k : ℚ)*(n-k)*(n-k-1)/(n*(k+1)) := by
  rw [choose_succ_bottom (n-1) k (by omega), choose_pred_top n k (by omega) (by omega)]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  have hn : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp
  ring

theorem summandProduct_succ_m (m d i : ℕ) (hi : 1 ≤ i) (hd : i < d) :
    summandProduct (m+1) d i = summandProduct m d i *
      ((i : ℚ)+m)*(d+m+1)/((m+1)*(i+m+2)) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : (i : ℚ) < d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hA : i+(m+1)-1 = (i+m-1)+1 := by omega
  have hB : d+(m+1) = (d+m)+1 := by omega
  have hC : d-i+(m+1) = (d-i+m)+1 := by omega
  have hD : i+(m+1)+1 = (i+m+1)+1 := by omega
  unfold summandProduct
  rw [hA, hB, hC, hD, choose_succ_both (i+m-1) m,
    choose_succ_top (d+m) i (by omega), choose_succ_both (d-i+m) (i+m+1)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ i+m), Nat.cast_sub (by omega : i ≤ d)]
  field_simp (disch := linarith only [hiq, hdq, hm0])
  ring

theorem summandProduct_succ_d (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    summandProduct m (d+1) i = summandProduct m d i * ((d : ℚ)+m+1)/(d-2*i) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hB : (d+1)+m = (d+m)+1 := by omega
  have hC : d+1-i+m = (d-i+m)+1 := by omega
  unfold summandProduct
  rw [hB, hC, choose_succ_top (d+m) i (by omega),
    choose_succ_top (d-i+m) (i+m+1) (by omega)]
  push_cast [Nat.cast_sub (by omega : i ≤ d)]
  field_simp (disch := linarith only [hiq, hdq, hm0])
  ring

theorem summandProduct_succ_i (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    summandProduct m d (i+1) = summandProduct m d i *
      ((i : ℚ)+m)*(d-2*i-1)*(d-2*i-2)/(i*(i+1)*(i+m+2)) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hA : i+1+m-1 = (i+m-1)+1 := by omega
  have hC : d-(i+1)+m = (d-i+m)-1 := by omega
  have hD : i+1+m+1 = (i+m+1)+1 := by omega
  unfold summandProduct
  rw [hA, hC, hD, choose_succ_top (i+m-1) m (by omega),
    choose_succ_bottom (d+m) i (by omega),
    choose_pred_succ (d-i+m) (i+m+1) (by omega)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ i+m), Nat.cast_sub (by omega : i ≤ d)]
  field_simp (disch := linarith only [hiq, hdq, hm0])
  ring

theorem uniformCoeff_succ_m_product (m d i : ℕ) (hi : 1 ≤ i) (hd : i < d) :
    uniformCoeff (m+1) d i = ((d : ℚ)+m+1)/(d-i+m+1) * uniformCoeff m d i +
      summandProduct m d i * (d+m+1)/((d-i)*(d-i+m+1)) := by
  rw [uniformCoeff_succ_m m d i hi hd]
  unfold summandProduct
  rw [choose_succ_top (d+m) i (by omega)]
  push_cast
  have hiq : (i : ℚ) < d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  field_simp (disch := linarith only [hiq, hm0])
  ring

end SparsePaving
