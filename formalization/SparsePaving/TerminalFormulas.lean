import SparsePaving.ManuscriptTerminalSum

namespace SparsePaving
set_option maxHeartbeats 2000000

theorem uniformCoeff_above_degree (m d i : ℕ) (hi : 1 ≤ i) (hd : d ≤ 2*i) :
    uniformCoeff m d i = 0 := by
  unfold uniformCoeff
  simp only [show i ≠ 0 by omega, ↓reduceIte]
  have hs : ∑ h ∈ Finset.range m,
      (Nat.choose (h+i-1) h : ℚ)*Nat.choose (d+h-i) (h+i+1) = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    rw [Nat.choose_eq_zero_of_lt (by omega : d+h-i < h+i+1)]
    simp
  rw [hs,mul_zero]

/-- The odd terminal value is the one-term case of the fixed-rank sum. -/
theorem uniformCoeff_terminal_odd (m k : ℕ) (hk : 1 ≤ k) :
    uniformCoeff m (2*k+1) k = summandProduct m (2*k+1) k * m/((k : ℚ)*(k+1)) := by
  by_cases hm : m = 0
  · subst m
    simp [uniformCoeff,show k ≠ 0 by omega]
  have hm' : 1 ≤ m := by omega
  rw [uniformCoeff_fixed_rank_sum m (2*k+1) k hm' hk (by omega)]
  simp only [Finset.sum_Ico_succ_top (by omega : 2*k ≤ 2*k), Finset.Ico_self,
    Finset.sum_empty, zero_add]
  unfold fixedRankSummand summandProduct
  rw [show 2*k-k+m=k+m by omega, show 2*k+1-k+m=k+m+1 by omega,
    Nat.choose_self, Nat.choose_self]
  have hc := choose_succ_bottom (k+m-1) (m-1) (by omega)
  rw [Nat.sub_add_cancel hm'] at hc
  push_cast [Nat.cast_sub (by omega : 1 ≤ k+m), Nat.cast_sub hm'] at hc
  rw [hc]
  push_cast
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm'
  field_simp (disch := linarith only [hkq,hmq])
  ring

/-- The even terminal value is the two-term case of the same finite sum. -/
theorem uniformCoeff_terminal_even (m k : ℕ) (hk : 1 ≤ k) :
    uniformCoeff m (2*k+2) k = summandProduct m (2*k+2) k *
      m*(k*m+k^2+2*k+2)/((k : ℚ)*(k+1)*(k+2)*(m+k+2)) := by
  by_cases hm : m = 0
  · subst m
    simp [uniformCoeff,show k ≠ 0 by omega]
  have hm' : 1 ≤ m := by omega
  rw [uniformCoeff_fixed_rank_sum m (2*k+2) k hm' hk (by omega)]
  rw [show 2*k+2=(2*k+1)+1 by omega,
    Finset.sum_Ico_succ_top (by omega : 2*k ≤ 2*k+1),
    Finset.sum_Ico_succ_top (by omega : 2*k ≤ 2*k)]
  simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
  unfold fixedRankSummand summandProduct
  rw [show 2*k-k+m=k+m by omega, Nat.choose_self,
    show 2*k+1-k+m=(k+m)+1 by omega, Nat.choose_succ_self_right,
    show 2*k+1+1-k+m=(k+m+1)+1 by omega, Nat.choose_succ_self_right]
  have hc := choose_succ_bottom (k+m-1) (m-1) (by omega)
  rw [Nat.sub_add_cancel hm'] at hc
  push_cast [Nat.cast_sub (by omega : 1 ≤ k+m), Nat.cast_sub hm'] at hc
  rw [hc]
  push_cast
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm'
  field_simp (disch := linarith only [hkq,hmq])
  ring

theorem correction_terminal_odd (k : ℕ) (hk : 1 ≤ k) :
    correction (2*k+1) k = 2*binomialFactor (2*k+1) k/((k : ℚ)+2) := by
  unfold correction
  rw [show 2*k+1-1=2*k by omega, uniformCoeff_above_degree 1 (2*k) k hk (by omega),
    sub_zero, uniformCoeff_terminal_odd 1 k hk,
    summandProduct_normalization 1 (2*k+1) k hk (by omega)]
  simp only [Nat.choose_one_right]
  push_cast
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  field_simp (disch := linarith only [hkq])
  ring

theorem correction_terminal_even (k : ℕ) (hk : 1 ≤ k) :
    correction (2*k+2) k = 2*k*binomialFactor (2*k+2) k/(((k : ℚ)+1)*(k+3)) := by
  unfold correction
  rw [show 2*k+2-1=2*k+1 by omega, uniformCoeff_corank_one (2*k+2) k hk,
    uniformCoeff_corank_one (2*k+1) k hk]
  unfold binomialFactor
  rw [show 2*k+2-k=k+2 by omega, show 2*k+1-k=k+1 by omega]
  rw [Nat.choose_self, show k+2=(k+1)+1 by omega, Nat.choose_succ_self_right]
  rw [choose_succ_top (2*k+2) k (by omega)]
  push_cast
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  field_simp (disch := linarith only [hkq])
  ring

def oddTerminalRatio (m k : ℚ) : ℚ := m*(k+2)/(2*(k+m)*(k+m+1))

def evenTerminalRatio (m k : ℚ) : ℚ :=
  k*m*(k+2)*(k^2+k*m-m+1)/(2*(k-1)*(k+1)*(k+m-1)*(k+m)*(k+m+1))

theorem terminal_odd_factor (m k : ℕ) (hk : 1 ≤ k) :
    uniformCoeff m (2*k+1) k =
      (Nat.choose (m+(2*k+1)) m : ℚ)*correction (2*k+1) k*oddTerminalRatio m k := by
  rw [uniformCoeff_terminal_odd m k hk, summandProduct_normalization m (2*k+1) k hk (by omega),
    correction_terminal_odd k hk]
  unfold oddTerminalRatio
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hmq : (0 : ℚ) ≤ m := by positivity
  field_simp (disch := linarith only [hkq,hmq])

theorem terminal_even_factor (m k : ℕ) (hk : 1 ≤ k) :
    uniformCoeff m (2*k+2) k =
      (Nat.choose (m+(2*k+2)) m : ℚ)*correction (2*k+2) k*evenTerminalRatio m (k+1) := by
  rw [uniformCoeff_terminal_even m k hk, summandProduct_normalization m (2*k+2) k hk (by omega),
    correction_terminal_even k hk]
  unfold evenTerminalRatio
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hmq : (0 : ℚ) ≤ m := by positivity
  field_simp (disch := linarith only [hkq,hmq])
  ring

theorem correction_terminal_odd_pos (k : ℕ) (hk : 1 ≤ k) : 0 < correction (2*k+1) k := by
  rw [correction_terminal_odd k hk]
  have hF := binomialFactor_pos (2*k+1) k (by omega)
  positivity

theorem correction_terminal_even_pos (k : ℕ) (hk : 1 ≤ k) : 0 < correction (2*k+2) k := by
  rw [correction_terminal_even k hk]
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hF := binomialFactor_pos (2*k+2) k (by omega)
  positivity

end SparsePaving
