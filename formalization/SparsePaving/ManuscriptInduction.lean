import SparsePaving.ManuscriptInductionData
import SparsePaving.InductiveRegions

/-! The current manuscript's two corank induction polynomials. -/
namespace SparsePaving
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The positive denominator in `eq:delta-quartic` transfers the correction
difference's sign to `Q`, as used in the manuscript's corank induction. -/
theorem manuscript_delta_signQuartic_factor_pos (d i : ℕ)
    (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    0 < 2 * (Nat.choose d i : ℚ) * Nat.choose (d-i) (i+1) /
      (((d : ℚ)-i)*(i+2)*(d-i-2)*(d-i-1)*(d-i+1)) := by
  have hiQ : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdQ : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hB := binomialFactor_pos d i (by omega)
  unfold binomialFactor at hB
  have hnum : 0 < 2 * (Nat.choose d i : ℚ) * Nat.choose (d-i) (i+1) := by
    nlinarith only [hB]
  apply div_pos hnum
  have h0 : 0 < (d : ℚ)-i := by linarith
  have h1 : 0 < (d : ℚ)-i-2 := by linarith
  have h2 : 0 < (d : ℚ)-i-1 := by linarith
  have h3 : 0 < (d : ℚ)-i+1 := by linarith
  positivity

theorem manuscript_signQuartic_pos_from_delta (d i : ℕ)
    (hi : 1 ≤ i) (hd : 3*i+2 ≤ d) : 0 < signQuartic d i := by
  have hδ := delta_pos_from_ratio hi hd
  rw [delta_eq_quartic d i hi (by omega)] at hδ
  have hfactor := manuscript_delta_signQuartic_factor_pos d i hi (by omega)
  have he : 2 * (Nat.choose d i : ℚ) * Nat.choose (d-i) (i+1) * signQuartic d i /
      (((d : ℚ)-i)*(i+2)*(d-i-2)*(d-i-1)*(d-i+1)) =
      (2 * (Nat.choose d i : ℚ) * Nat.choose (d-i) (i+1) /
        (((d : ℚ)-i)*(i+2)*(d-i-2)*(d-i-1)*(d-i+1))) * signQuartic d i := by ring
  rw [he] at hδ
  exact (mul_pos_iff_of_pos_left hfactor).mp hδ

theorem manuscript_signQuartic_neg_from_delta (d i : ℕ)
    (hd : 2*i+3 ≤ d) (hi : d ≤ 3*i+1) : signQuartic d i < 0 := by
  have hi1 : 1 ≤ i := by omega
  have hδ := delta_neg (by omega : 7 ≤ d) hi hd
  rw [delta_eq_quartic d i hi1 hd] at hδ
  have hfactor := manuscript_delta_signQuartic_factor_pos d i hi1 hd
  have he : 2 * (Nat.choose d i : ℚ) * Nat.choose (d-i) (i+1) * signQuartic d i /
      (((d : ℚ)-i)*(i+2)*(d-i-2)*(d-i-1)*(d-i+1)) =
      (2 * (Nat.choose d i : ℚ) * Nat.choose (d-i) (i+1) /
        (((d : ℚ)-i)*(i+2)*(d-i-2)*(d-i-1)*(d-i+1))) * signQuartic d i := by ring
  rw [he] at hδ
  by_contra hQ
  have hprod := mul_nonneg hfactor.le (le_of_not_gt hQ)
  linarith only [hδ, hprod]

theorem manuscript_m_step_increasing (m d i : ℕ)
    (hm : 3 ≤ m) (hi : 2 ≤ i) (hd : 3*i+3 ≤ d) :
    1 < recurrenceQ3 m d i + recurrenceR3 m d i := by
  have hmQ : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hiQ : (2 : ℚ) ≤ i := by exact_mod_cast hi
  have hdQ : 3*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hn := manuscript_corank_increasing_numerator ((m : ℚ)-3) ((i : ℚ)-2)
    ((d : ℚ)-3*i-3) (by linarith) (by linarith) (by linarith)
  have hN : 0 < manuscriptCorankN m d i := by
    convert hn using 1
    congr 2 <;> ring
  have hQ := manuscript_signQuartic_pos_from_delta d i (by omega) (by omega)
  have he := manuscript_corank_residual m d i (by positivity) (by linarith)
    (by linarith) (ne_of_gt hQ)
  have hden : 0 < 4*((i : ℚ)+m)*(i+m+1)*(i+m+2)*(m+d+1)*(m+d-i+1)*signQuartic d i := by
    have ht : 0 < (m : ℚ)+d-i+1 := by linarith
    positivity
  have hp := div_pos hN hden
  linarith only [he,hp]

theorem manuscript_m_step_decreasing (m d i : ℕ)
    (hm : 3 ≤ m) (hd : 2*i+3 ≤ d) (hi : d ≤ 3*i) :
    1 < recurrenceQ3 m d i + recurrenceR3 m d i := by
  have hmQ : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hdQ : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hiQ : (d : ℚ) ≤ 3*i := by exact_mod_cast hi
  have hi3 : (3 : ℚ) ≤ i := by linarith
  have hn := manuscript_corank_decreasing_numerator ((m : ℚ)-3) (3*(i : ℚ)-d)
    ((d : ℚ)-2*i-3) (by linarith) (by linarith) (by linarith)
  have hN : 0 < -manuscriptCorankN m d i := by
    convert hn using 1
    congr 2 <;> ring
  have hQ := manuscript_signQuartic_neg_from_delta d i hd (by omega)
  have he := manuscript_corank_residual m d i (by positivity) (by linarith) hdQ (ne_of_lt hQ)
  have hden : 4*((i : ℚ)+m)*(i+m+1)*(i+m+2)*(m+d+1)*(m+d-i+1)*signQuartic d i < 0 := by
    apply mul_neg_of_pos_of_neg _ hQ
    have ht : 0 < (m : ℚ)+d-i+1 := by linarith
    positivity
  have hp := div_pos_of_neg_of_neg (show manuscriptCorankN m d i < 0 by linarith) hden
  linarith only [he,hp]

theorem manuscript_m_step_critical (m i : ℕ) (hi : 1 ≤ i) (hm : i+3 ≤ m) :
    1 < recurrenceQ3 m (3*i+2) i + recurrenceR3 m (3*i+2) i := by
  have hiQ : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hmQ : (i : ℚ)+3 ≤ m := by exact_mod_cast hm
  have h := manuscript_corank_critical_certificate ((i : ℚ)-1) ((m : ℚ)-i-3)
    (by linarith) (by linarith)
  convert h using 1
  congr 2 <;> ring

theorem manuscript_increasing_region (m d i : ℕ)
    (hm : 3 ≤ m) (hi : 2 ≤ i) (hd : 3*i+3 ≤ d) :
    1 < normalizedDifference m d i := by
  apply normalizedDifference_induct_m 3 d i (by omega) (by omega)
    (base_three_increasing d i (by omega) hd) _ m hm
  intro n hn
  exact manuscript_m_step_increasing n d i hn hi hd

theorem manuscript_decreasing_region (m d i : ℕ)
    (hm : 3 ≤ m) (hd : 2*i+3 ≤ d) (hi : d ≤ 3*i) :
    1 < normalizedDifference m d i := by
  apply normalizedDifference_induct_m 3 d i (by omega) hd
    (base_three_decreasing d i (by omega) hd) _ m hm
  intro n hn
  exact manuscript_m_step_decreasing n d i hn hd hi

end SparsePaving
