import SparsePaving.Delta

/-! The corank recurrence `eq:u-shift-m`, proved directly by splitting the sum. -/

namespace SparsePaving

theorem uniformCoeff_succ_m (m d i : ℕ) (hi : 1 ≤ i) (hid : i < d) :
    uniformCoeff (m+1) d i =
      ((d : ℚ)+m+1)/(d-i+m+1) * uniformCoeff m d i +
      1/((d : ℚ)-i) * Nat.choose (i+m-1) m * Nat.choose (d+m+1) i *
        Nat.choose (d-i+m) (i+m+1) := by
  have hiq : (i : ℚ) < d := by exact_mod_cast hid
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have htop : d+(m+1) = (d+m)+1 := by omega
  have hidx1 : m+i-1 = i+m-1 := by omega
  have hidx2 : d+m-i = d-i+m := by omega
  have hidx3 : m+i+1 = i+m+1 := by omega
  simp only [uniformCoeff, show i ≠ 0 by omega, ↓reduceIte, Finset.sum_range_succ]
  rw [htop, choose_succ_top (d+m) i (by omega), hidx1, hidx2, hidx3]
  push_cast
  field_simp (disch := linarith)
  ring

end SparsePaving
