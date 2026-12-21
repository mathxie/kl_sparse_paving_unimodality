import SparsePaving.BaseCases
import SparsePaving.NormalizedRecurrenceD
import SparsePaving.RecurrenceCertificates

/-! Induction on the unbounded regions in Lemma `lem:b-inductive`. -/
namespace SparsePaving

theorem recurrenceQm_pos (m d i : ℕ) (hi : i ≤ d) : 0 < recurrenceQm m d i := by
  have hid : (i : ℚ) ≤ d := by exact_mod_cast hi
  have hm : (0 : ℚ) ≤ m := by positivity
  unfold recurrenceQm recurrenceQmN recurrenceQmD
  apply div_pos
  · positivity
  · exact mul_pos (by positivity) (by linarith)

theorem normalizedDifference_step_m (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d)
    (h : 1 < normalizedDifference m d i)
    (hc : 1 < recurrenceQm m d i + recurrenceRm m d i) :
    1 < normalizedDifference (m+1) d i := by
  rw [normalizedDifference_succ_m m d i hi hd]
  exact affine_step_gt_one h.le (recurrenceQm_pos m d i (by omega)) hc

theorem normalizedDifference_induct_m (m₀ d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d)
    (hbase : 1 < normalizedDifference m₀ d i)
    (hstep : ∀ m, m₀ ≤ m → 1 < recurrenceQm m d i + recurrenceRm m d i) :
    ∀ m, m₀ ≤ m → 1 < normalizedDifference m d i := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih => exact normalizedDifference_step_m m d i hi hd ih (hstep m hm)

theorem recurrenceQd_pos_increasing (m d i : ℕ)
    (hm : 4 ≤ m) (hi : 2 ≤ i) (hd : 3*i+3 ≤ d) : 0 < recurrenceQd m d i := by
  have hmq : (4 : ℚ) ≤ m := by exact_mod_cast hm
  have hiq : (2 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 3*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have h := certificate_q1_increasing ((m : ℚ)-4) ((i : ℚ)-2) ((d : ℚ)-3*i-3)
    (by linarith) (by linarith) (by linarith)
  convert h using 1
  congr 2 <;> ring

theorem normalizedDifference_step_d (m d i : ℕ)
    (hm : 4 ≤ m) (hi : 2 ≤ i) (hd : 3*i+3 ≤ d)
    (h : 1 < normalizedDifference m d i)
    (hc : 1 < recurrenceQd m d i + recurrenceRd m d i) :
    1 < normalizedDifference m (d+1) i := by
  rw [normalizedDifference_succ_d m d i (by omega) (by omega)]
  exact affine_step_gt_one h.le (recurrenceQd_pos_increasing m d i hm hi hd) hc

theorem increasing_at_i_two (m d : ℕ) (hm : 3 ≤ m) (hd : 10 ≤ d) :
    1 < normalizedDifference m d 2 := by
  by_cases hm3 : m = 3
  · subst m
    exact base_three_increasing d 2 (by omega) (by omega)
  have hm4 : 4 ≤ m := by omega
  have hbase : 1 < normalizedDifference m 10 2 := by
    apply normalizedDifference_induct_m 3 10 2 (by omega) (by omega)
      (base_three_increasing 10 2 (by omega) (by omega)) _ m hm
    intro n hn
    have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
    have h := certificate_m_at_10_2 ((n : ℚ)-3) (by linarith)
    convert h using 1
    congr 2 <;> ring
  induction d, hd using Nat.le_induction with
  | base => exact hbase
  | succ d hd ih =>
    apply normalizedDifference_step_d m d 2 hm4 (by omega) (by omega) ih
    have hmq : (4 : ℚ) ≤ m := by exact_mod_cast hm4
    have hdq : (10 : ℚ) ≤ d := by exact_mod_cast hd
    have h := certificate_d_at_i2 ((m : ℚ)-4) ((d : ℚ)-10) (by linarith) (by linarith)
    convert h using 1
    congr 2 <;> ring

theorem increasing_at_3i3 (m i : ℕ) (hm : 3 ≤ m) (hi : 3 ≤ i) :
    1 < normalizedDifference m (3*i+3) i := by
  apply normalizedDifference_induct_m 3 (3*i+3) i (by omega) (by omega)
    (base_three_increasing _ _ (by omega) (by omega)) _ m hm
  intro n hn
  have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
  have hiq : (3 : ℚ) ≤ i := by exact_mod_cast hi
  have h := certificate_m_at_3i3 ((n : ℚ)-3) ((i : ℚ)-3) (by linarith) (by linarith)
  push_cast
  convert h using 1
  congr 2 <;> ring

theorem increasing_region (m d i : ℕ) (hm : 3 ≤ m) (hi : 3 ≤ i) (hd : 3*i+3 ≤ d) :
    1 < normalizedDifference m d i := by
  by_cases hm3 : m = 3
  · subst m
    exact base_three_increasing d i (by omega) hd
  have hm4 : 4 ≤ m := by omega
  have hiq : (3 : ℚ) ≤ i := by exact_mod_cast hi
  have hmq : (4 : ℚ) ≤ m := by exact_mod_cast hm4
  induction d, hd using Nat.le_induction with
  | base => exact increasing_at_3i3 m i hm hi
  | succ d hd ih =>
    apply normalizedDifference_step_d m d i hm4 (by omega) hd ih
    have hdq : 3*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
    by_cases he : d = 3*i+3
    · have heq : (d : ℚ) = 3*(i : ℚ)+3 := by exact_mod_cast he
      have h := certificate_d_at_3i3 ((m : ℚ)-4) ((i : ℚ)-3) (by linarith) (by linarith)
      convert h using 1
      congr 2 <;> linarith
    · have hdx : 3*(i : ℚ)+4 ≤ d := by exact_mod_cast (by omega : 3*i+4 ≤ d)
      have h := certificate_d_increasing ((m : ℚ)-4) ((i : ℚ)-3) ((d : ℚ)-3*i-4)
        (by linarith) (by linarith) (by linarith)
      convert h using 1
      congr 2 <;> ring

theorem decreasing_at_3i1 (m i : ℕ) (hm : 3 ≤ m) (hi : 6 ≤ i) :
    1 < normalizedDifference m (3*i+1) i := by
  apply normalizedDifference_induct_m 3 (3*i+1) i (by omega) (by omega)
    (base_three_decreasing _ _ (by omega) (by omega)) _ m hm
  intro n hn
  have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
  have hiq : (6 : ℚ) ≤ i := by exact_mod_cast hi
  have h := certificate_m_at_3i1 ((n : ℚ)-3) ((i : ℚ)-6) (by linarith) (by linarith)
  push_cast
  convert h using 1
  congr 2 <;> ring

theorem decreasing_affine_bound (m d i : ℕ)
    (hm : 3 ≤ m) (hd16 : 16 ≤ d) (hi : d ≤ 3*i) (hd : 2*i+3 ≤ d) :
    1 < recurrenceQm m d i + recurrenceRm m d i := by
  have hmq : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hiq : (d : ℚ) ≤ 3*i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  by_cases hmain : 2*i+6 ≤ d
  · have hmainq : 2*(i : ℚ)+6 ≤ d := by exact_mod_cast hmain
    have h := certificate_m_decreasing ((m : ℚ)-3) (3*(i : ℚ)-d) ((d : ℚ)-2*i-6)
      (by linarith) (by linarith) (by linarith)
    convert h using 1
    congr 2 <;> ring
  · have hcases : d = 2*i+5 ∨ d = 2*i+4 ∨ d = 2*i+3 := by omega
    rcases hcases with he | he | he
    · have heq : (d : ℚ) = 2*(i : ℚ)+5 := by exact_mod_cast he
      have hix : (6 : ℚ) ≤ i := by exact_mod_cast (by omega : 6 ≤ i)
      have h := certificate_m_strip1 ((m : ℚ)-3) ((i : ℚ)-6) (by linarith) (by linarith)
      convert h using 1
      congr 2 <;> linarith
    · have heq : (d : ℚ) = 2*(i : ℚ)+4 := by exact_mod_cast he
      have hix : (6 : ℚ) ≤ i := by exact_mod_cast (by omega : 6 ≤ i)
      have h := certificate_m_strip2 ((m : ℚ)-3) ((i : ℚ)-6) (by linarith) (by linarith)
      convert h using 1
      congr 2 <;> linarith
    · have heq : (d : ℚ) = 2*(i : ℚ)+3 := by exact_mod_cast he
      have hix : (7 : ℚ) ≤ i := by exact_mod_cast (by omega : 7 ≤ i)
      have h := certificate_m_strip3 ((m : ℚ)-3) ((i : ℚ)-7) (by linarith) (by linarith)
      convert h using 1
      congr 2 <;> linarith

theorem decreasing_region (m d i : ℕ)
    (hm : 3 ≤ m) (hd16 : 16 ≤ d) (hi : d ≤ 3*i) (hd : 2*i+3 ≤ d) :
    1 < normalizedDifference m d i := by
  apply normalizedDifference_induct_m 3 d i (by omega) hd
    (base_three_decreasing _ _ (by omega) hd) _ m hm
  intro n hn
  exact decreasing_affine_bound n d i hn hd16 hi hd

end SparsePaving
