import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The logarithmic asymptotic in Section 4. We use the counting inequalities
from the manuscript and the logarithmic limit of Pendavingh and van der Pol
as hypotheses. The indices are natural numbers and the counts are viewed in ℝ.
-/

open Filter Topology

namespace SparsePaving

/-- The third binomial coefficient already suffices to bound the exponent
in the lower estimate for the number of sparse paving matroids. -/
theorem middle_choose_div_ge_twice (n : ℕ) (hn : 15 ≤ n) :
    2 * (n : ℝ) ≤ (n.choose (n / 2) : ℝ) / n := by
  have hx : (15 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 := congrArg (fun a : ℕ => (a : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  norm_num [Nat.descFactorial_succ, Nat.factorial,
    Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)] at h3
  have hp : 12 * (n : ℝ) ≤ (n - 1 : ℝ) * (n - 2) := by
    nlinarith [sq_nonneg ((n : ℝ) - 15)]
  apply (le_div_iff₀ (by linarith : 0 < (n : ℝ))).mpr
  apply le_trans _ (show (n.choose 3 : ℝ) ≤ n.choose (n / 2) by
    exact_mod_cast Nat.choose_le_middle 3 n)
  nlinarith only [h3, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)]

/-- Eventually the counting bound is at least the square of `2^n`. -/
theorem eventually_square_two_pow_le (s : ℕ → ℝ)
    (hs : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n.choose (n / 2) : ℝ) / n) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ n * 2 ^ n ≤ s n := by
  filter_upwards [hs, eventually_ge_atTop 15] with n h hn
  apply le_trans _ h
  rw [← pow_add, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  rw [Nat.cast_add, ← two_mul]
  exact middle_choose_div_ge_twice n hn

/-- Relative to the sparse paving count, the possible loss of all matroids
of rank at most one tends to zero. -/
theorem two_pow_div_tendsto_zero (s : ℕ → ℝ)
    (hs : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n.choose (n / 2) : ℝ) / n) ≤ s n) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n / s n) atTop (𝓝 0) := by
  have hs' := eventually_square_two_pow_le s hs
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hs'] with n h
    exact div_nonneg (by positivity) (le_trans (by positivity) h)
  · filter_upwards [hs'] with n h
    have hp : 0 < s n := lt_of_lt_of_le (by positivity) h
    rw [div_pow, one_pow, div_le_div_iff₀ hp (by positivity), one_mul]
    exact h

/-- Removing up to `2^n` matroids does not change the logarithmic scale. -/
theorem log_sub_two_pow_div_log_tendsto_one (s : ℕ → ℝ)
    (hs : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n.choose (n / 2) : ℝ) / n) ≤ s n) :
    Tendsto (fun n : ℕ => Real.log (s n - 2 ^ n) / Real.log (s n)) atTop (𝓝 1) := by
  have htop : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    filter_upwards [eventually_square_two_pow_le s hs] with n h
    exact le_trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) h
  have hrest : Tendsto (fun n : ℕ => 1 - (2 : ℝ) ^ n / s n) atTop (𝓝 1) := by
    simpa using (two_pow_div_tendsto_zero s hs).const_sub 1
  have hcorr := (hrest.log one_ne_zero).div_atTop (Real.tendsto_log_atTop.comp htop)
  have hsum := hcorr.const_add 1
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [htop.eventually_gt_atTop 1, hrest.eventually_const_lt zero_lt_one] with n hn hr
  have hpos : 0 < s n := lt_trans zero_lt_one hn
  have he : s n - 2 ^ n = s n * (1 - 2 ^ n / s n) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
  rw [Function.comp_apply, he, Real.log_mul hpos.ne' hr.ne', add_div, div_self (Real.log_pos hn).ne']

/-- Corollary `cor:asymptotic`, given the counting inequalities and the
logarithmic asymptotic for all sparse paving matroids. -/
theorem logarithmic_unimodality_of_counts (s k N : ℕ → ℝ)
    (hPV : Tendsto (fun n => Real.log (s n) / Real.log (N n)) atTop (𝓝 1))
    (hs : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n.choose (n / 2) : ℝ) / n) ≤ s n)
    (hlow : ∀ᶠ n : ℕ in atTop, s n - 2 ^ n ≤ k n)
    (hhigh : ∀ᶠ n : ℕ in atTop, k n ≤ N n) :
    Tendsto (fun n => Real.log (k n) / Real.log (N n)) atTop (𝓝 1) := by
  have hgt : ∀ᶠ n : ℕ in atTop, 1 < s n - 2 ^ n ∧ 1 < s n := by
    filter_upwards [eventually_square_two_pow_le s hs, eventually_ge_atTop 1] with n h hn
    have hp : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ (by norm_num) (by omega)
    constructor <;> nlinarith [sq_nonneg ((2 : ℝ) ^ n - 2)]
  have hlim : Tendsto (fun n : ℕ => Real.log (s n - 2 ^ n) / Real.log (N n)) atTop (𝓝 1) := by
    have h := (log_sub_two_pow_div_log_tendsto_one s hs).mul hPV
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [hgt] with n hn
    exact div_mul_div_cancel₀ (Real.log_pos hn.2).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hgt, hlow, hhigh] with n hn hk hN
    have hp := Real.log_pos (hn.1.trans_le (hk.trans hN))
    exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans hn.1) hk) hp.le
  · filter_upwards [hgt, hlow, hhigh] with n hn hk hN
    have hp := hn.1.trans_le hk
    exact (div_le_one (Real.log_pos (hp.trans_le hN))).mpr
      (Real.log_le_log (zero_lt_one.trans hp) hN)

end SparsePaving
