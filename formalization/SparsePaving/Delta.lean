import SparsePaving.Quartic
import SparsePaving.RatioCorrection
import Mathlib.Data.Nat.Choose.Cast

namespace SparsePaving

theorem choose_pred_top (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    (Nat.choose (n-1) k : ℚ) = (Nat.choose n k : ℚ) * (n-k) / n := by
  have h := Nat.choose_mul_succ_eq (n-1) k
  rw [Nat.sub_add_cancel hn] at h
  have hq := congrArg (fun n : ℕ => (n : ℚ)) h
  push_cast [Nat.cast_sub hk] at hq
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  apply (eq_div_iff hnq).2
  exact hq

theorem choose_succ_bottom (n k : ℕ) (hk : k ≤ n) :
    (Nat.choose n (k+1) : ℚ) = (Nat.choose n k : ℚ)*(n-k)/(k+1) := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub hk] at h
  exact (eq_div_iff (by positivity : (k : ℚ)+1 ≠ 0)).2 h

theorem choose_succ_both (n k : ℕ) :
    (Nat.choose (n+1) (k+1) : ℚ) = (Nat.choose n k : ℚ)*(n+1)/(k+1) := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.add_one_mul_choose_eq n k)
  push_cast at h
  apply (eq_div_iff (by positivity : (k : ℚ)+1 ≠ 0)).2
  linarith

theorem choose_succ_top (n k : ℕ) (hk : k ≤ n) :
    (Nat.choose (n+1) k : ℚ) = (Nat.choose n k : ℚ)*(n+1)/(n-k+1) := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.choose_mul_succ_eq n k)
  have hkn : k ≤ n+1 := by omega
  push_cast [Nat.cast_sub hkn] at h
  have hnk : (k : ℚ) ≤ n := by exact_mod_cast hk
  apply (eq_div_iff (by linarith : (n : ℚ)-k+1 ≠ 0)).2
  nlinarith

theorem uniformCoeff_corank_one (d i : ℕ) (hi : 1 ≤ i) :
    uniformCoeff 1 d i = (Nat.choose (d+1) i : ℚ)/(d-i) * Nat.choose (d-i) (i+1) := by
  simp [uniformCoeff, show i ≠ 0 by omega]

/-- The positive correction formula `eq:delta-d-u1`, in binomial form. -/
theorem correction_eq_binomial (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    correction d i = 2*(i : ℚ)*(Nat.choose d i : ℚ)*Nat.choose (d-i) (i+1) /
      (((d : ℚ)-i-1)*(d-i+1)) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  unfold correction
  rw [uniformCoeff_corank_one d i hi, uniformCoeff_corank_one (d-1) i hi,
    show d-1+1=d by omega, show d-1-i=(d-i)-1 by omega,
    choose_succ_top d i (by omega), choose_pred_top (d-i) (i+1) (by omega) (by omega)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : i ≤ d)]
  field_simp (disch := linarith only [hiq, hdq])
  ring

theorem correction_pos (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    0 < correction d i := by
  rw [correction_eq_binomial d i hi hd]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  have hi0 : (0 : ℚ) < i := by linarith
  have hC : (0 : ℚ) < Nat.choose d i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ d)
  have hB : (0 : ℚ) < Nat.choose (d-i) (i+1) := by
    exact_mod_cast Nat.choose_pos (by omega : i+1 ≤ d-i)
  exact div_pos (by positivity) (mul_pos (by linarith) (by linarith))

/-- Multiplicative form of the adjacent correction ratio. -/
theorem correction_succ_ratio (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    correction d (i+1) = correction d i * correctionRatio ((d : ℚ)-i) i := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have B := choose_pred_top (d-i) (i+1) (by omega) (by omega)
  have E := choose_succ_bottom ((d-i)-1) (i+1) (by omega)
  rw [B] at E
  push_cast [Nat.cast_sub (by omega : i ≤ d),
    Nat.cast_sub (by omega : 1 ≤ d-i)] at E
  rw [correction_eq_binomial d (i+1) (by omega) (by omega),
    correction_eq_binomial d i hi (by omega), choose_succ_bottom d i (by omega),
    show d-(i+1)=(d-i)-1 by omega, E]
  unfold correctionRatio
  push_cast
  field_simp (disch := linarith only [hiq, hdq])
  ring

/-- Exactly the ratio used in `eq:omega-ratio`, with j = d-i. -/
theorem correction_ratio (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    correction d (i+1) / correction d i = correctionRatio ((d : ℚ)-i) i := by
  rw [correction_succ_ratio d i hi hd]
  exact mul_div_cancel_left₀ _ (ne_of_gt (correction_pos d i hi (by omega)))

theorem delta_eq_correction_ratio (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    delta d i = correction d i * (correctionRatio ((d : ℚ)-i) i-1) := by
  unfold delta deltaI
  rw [correction_succ_ratio d i hi hd]
  ring

set_option maxHeartbeats 1000000 in
/-- A regular factorization, valid also at the last difference in odd rank.
The binomial product is the form of `eq:delta-quartic` used for normalization.
The identity is proved from Pascal-type identities, not a CAS. -/
theorem delta_eq_quartic (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    delta d i =
      2 * (Nat.choose d i : ℚ) * Nat.choose (d-i) (i+1) * signQuartic d i /
        (((d : ℚ)-i)*(i+2)*(d-i-2)*(d-i-1)*(d-i+1)) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hdi : i ≤ d := by omega
  have hsub : d-1+1 = d := by omega
  have hsub1 : d-1-i = (d-i)-1 := by omega
  have hsub2 : d-(i+1) = (d-i)-1 := by omega
  have hsub3 : d-1-(i+1) = (d-i)-2 := by omega
  have hsub4 : (d-i)-1-1 = (d-i)-2 := by omega
  have B := choose_pred_top (d-i) (i+1) (by omega) (by omega)
  have E := choose_succ_bottom ((d-i)-1) (i+1) (by omega)
  have F := choose_pred_top ((d-i)-1) (i+1+1) (by omega) (by omega)
  rw [hsub4] at F
  rw [B] at E
  rw [E] at F
  push_cast [Nat.cast_sub (by omega : i ≤ d),
    Nat.cast_sub (by omega : 1 ≤ d-i)] at B E F
  unfold delta deltaI correction
  rw [uniformCoeff_corank_one _ _ (by omega), uniformCoeff_corank_one _ _ (by omega),
    uniformCoeff_corank_one _ _ (by omega), uniformCoeff_corank_one _ _ (by omega)]
  rw [hsub, hsub1, hsub2, hsub3, choose_succ_top d i hdi,
    choose_succ_both d i, choose_succ_bottom d i hdi, B, E, F]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
  unfold signQuartic
  have hn0 : (d : ℚ)-i ≠ 0 := by linarith
  have hn1 : (d : ℚ)-i-1 ≠ 0 := by linarith
  have hn2 : (d : ℚ)-i-2 ≠ 0 := by linarith
  have hn3 : (d : ℚ)-i+1 ≠ 0 := by linarith
  have hn4 : (i : ℚ)+1 ≠ 0 := by linarith
  have hn5 : (i : ℚ)+2 ≠ 0 := by linarith
  field_simp (disch := linarith only [hiq, hdq])
  ring

theorem delta_pos {d i : ℕ} (hi : 2 ≤ i) (hd : 3*i+2 ≤ d) : 0 < delta d i := by
  rw [delta_eq_correction_ratio d i (by omega) (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hdq : 3*(i : ℚ)+2 ≤ d := by exact_mod_cast hd
  have hr := correctionRatio_gt_one ((d : ℚ)-i) i hiq (by linarith)
  exact mul_pos (correction_pos d i (by omega) (by omega)) (sub_pos.mpr hr)

/-- The increasing side includes i=1,d=5, the boundary case in the paper. -/
theorem delta_pos_from_ratio {d i : ℕ} (hi : 1 ≤ i) (hd : 3*i+2 ≤ d) :
    0 < delta d i := by
  rw [delta_eq_correction_ratio d i hi (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 3*(i : ℚ)+2 ≤ d := by exact_mod_cast hd
  have hr := correctionRatio_gt_one ((d : ℚ)-i) i hiq (by linarith)
  exact mul_pos (correction_pos d i hi (by omega)) (sub_pos.mpr hr)

theorem delta_neg {d i : ℕ} (_hd : 7 ≤ d) (hi : d ≤ 3*i+1)
    (hend : 2*i+3 ≤ d) : delta d i < 0 := by
  have hi1 : 1 ≤ i := by omega
  rw [delta_eq_correction_ratio d i hi1 hend]
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hend
  have hiq : (d : ℚ) ≤ 3*i+1 := by exact_mod_cast hi
  have hr := correctionRatio_lt_one ((d : ℚ)-i) i (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg (correction_pos d i hi1 (by omega)) (sub_neg.mpr hr)

/-- The full positive equivalence of Lemma `lem:delta-sign`. -/
theorem delta_pos_iff_from_ratio (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    0 < delta d i ↔ 3*i+2 ≤ d := by
  constructor
  · intro hpos
    by_contra hlt
    have hneg := delta_neg (by omega : 7 ≤ d) (by omega : d ≤ 3*i+1) hd
    linarith
  · exact delta_pos_from_ratio hi

/-- The full negative equivalence follows from the adjacent integer thresholds. -/
theorem delta_neg_iff_from_ratio (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    delta d i < 0 ↔ d ≤ 3*i+1 := by
  constructor
  · intro hneg
    by_contra hgt
    have hpos := delta_pos_from_ratio hi (by omega : 3*i+2 ≤ d)
    linarith
  · intro hle
    exact delta_neg (by omega) hle hd

theorem delta_ne_zero_from_ratio (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    delta d i ≠ 0 := by
  by_cases hcrit : 3*i+2 ≤ d
  · exact ne_of_gt (delta_pos_from_ratio hi hcrit)
  · exact ne_of_lt (delta_neg (by omega) (by omega) hd)

end SparsePaving
