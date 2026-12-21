import SparsePaving.Cert_base_two_increasing
import SparsePaving.Cert_base_three_increasing
import SparsePaving.Cert_base_two_decreasing
import SparsePaving.Cert_base_three_decreasing

/-! The initial coranks, connected to the finite-sum coefficient definition. -/
namespace SparsePaving

theorem normalizedDifference_zero (d i : ℕ) (hi : 1 ≤ i) :
    normalizedDifference 0 d i = 0 := by
  simp [normalizedDifference, deltaI, uniformCoeff, show i ≠ 0 by omega]

theorem normalizedDifference_one (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    normalizedDifference 1 d i = baseB1 d i := by
  rw [show (1 : ℕ) = 0+1 by rfl, normalizedDifference_succ_m 0 d i hi hd,
    normalizedDifference_zero d i hi]
  exact (baseB1_recurrence d i (by exact_mod_cast hi) (by exact_mod_cast hd)
    (signQuartic_ne_zero d i hi hd)).symm

theorem normalizedDifference_two (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    normalizedDifference 2 d i = baseB2 d i := by
  rw [show (2 : ℕ) = 1+1 by rfl, normalizedDifference_succ_m 1 d i hi hd,
    normalizedDifference_one d i hi hd]
  exact (baseB2_recurrence d i (by exact_mod_cast hi) (by exact_mod_cast hd)
    (signQuartic_ne_zero d i hi hd)).symm

theorem normalizedDifference_three (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    normalizedDifference 3 d i = baseB3 d i := by
  rw [show (3 : ℕ) = 2+1 by rfl, normalizedDifference_succ_m 2 d i hi hd,
    normalizedDifference_two d i hi hd]
  exact (baseB3_recurrence d i (by exact_mod_cast hi) (by exact_mod_cast hd)
    (signQuartic_ne_zero d i hi hd)).symm

theorem base_two_increasing (d i : ℕ) (hi : 1 ≤ i) (hd : 3*i+4 ≤ d) :
    1 < normalizedDifference 2 d i := by
  rw [normalizedDifference_two d i hi (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 3*(i : ℚ)+4 ≤ d := by exact_mod_cast hd
  have h := certificate_base_two_increasing ((i : ℚ)-1) ((d : ℚ)-3*i-4)
    (by linarith) (by linarith)
  convert h using 1
  congr 1 <;> ring

theorem base_three_increasing (d i : ℕ) (hi : 1 ≤ i) (hd : 3*i+3 ≤ d) :
    1 < normalizedDifference 3 d i := by
  rw [normalizedDifference_three d i hi (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 3*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have h := certificate_base_three_increasing ((i : ℚ)-1) ((d : ℚ)-3*i-3)
    (by linarith) (by linarith)
  convert h using 1
  congr 1 <;> ring

theorem base_two_decreasing (d i : ℕ) (hi : d ≤ 3*i+1) (hd : 2*i+3 ≤ d) :
    1 < normalizedDifference 2 d i := by
  rw [normalizedDifference_two d i (by omega) hd]
  have hiq : (d : ℚ) ≤ 3*i+1 := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have h := certificate_base_two_decreasing (3*(i : ℚ)+1-d) ((d : ℚ)-2*i-2)
    (by linarith) (by linarith)
  convert h using 1
  congr 1 <;> ring

theorem base_three_decreasing (d i : ℕ) (hi : d ≤ 3*i+1) (hd : 2*i+3 ≤ d) :
    1 < normalizedDifference 3 d i := by
  rw [normalizedDifference_three d i (by omega) hd]
  have hiq : (d : ℚ) ≤ 3*i+1 := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have h := certificate_base_three_decreasing (3*(i : ℚ)+1-d) ((d : ℚ)-2*i-2)
    (by linarith) (by linarith)
  convert h using 1
  congr 1 <;> ring

end SparsePaving
