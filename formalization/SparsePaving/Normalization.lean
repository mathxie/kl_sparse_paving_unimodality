import SparsePaving.UniformRecurrences

namespace SparsePaving

def binomialFactor (d i : ℕ) : ℚ :=
  (Nat.choose d i : ℚ) * Nat.choose (d-i) (i+1)

theorem summandProduct_normalization (m d i : ℕ) (hi : 1 ≤ i) (hd : i < d) :
    summandProduct m d i = (Nat.choose (m+d) m : ℚ)*binomialFactor d i *
      i*(i+1)/(((i : ℚ)+m)*(i+m+1)) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : (i : ℚ) < d := by exact_mod_cast hd
  induction m with
  | zero =>
    simp only [summandProduct, binomialFactor, Nat.choose_zero_right,
      Nat.zero_add, Nat.cast_one, Nat.cast_zero, one_mul, add_zero]
    field_simp (disch := linarith only [hiq])
  | succ m ih =>
    have hm0 : (0 : ℚ) ≤ m := by positivity
    rw [summandProduct_succ_m m d i hi hd, ih]
    have ht : m+1+d = (m+d)+1 := by omega
    rw [ht, choose_succ_both (m+d) m]
    push_cast
    field_simp (disch := linarith only [hiq, hdq, hm0])
    ring

theorem binomialFactor_pos (d i : ℕ) (hd : 2*i+1 ≤ d) : 0 < binomialFactor d i := by
  unfold binomialFactor
  have h1 : (0 : ℚ) < Nat.choose d i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ d)
  have h2 : (0 : ℚ) < Nat.choose (d-i) (i+1) := by
    exact_mod_cast Nat.choose_pos (by omega : i+1 ≤ d-i)
  positivity

theorem signQuartic_ne_zero (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    signQuartic d i ≠ 0 := by
  intro hQ
  have hδ := delta_ne_zero_from_ratio d i hi hd
  apply hδ
  rw [delta_eq_quartic d i hi hd, hQ]
  simp

theorem delta_ne_zero (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) : delta d i ≠ 0 := by
  exact delta_ne_zero_from_ratio d i hi hd

def normalizedProduct (m d i : ℚ) : ℚ :=
  i*(i+1)*(m+d+2)*(d-i)*(i+2)*(d-i-2)*(d-i-1)*(d-i+1) /
    (4*(i+m)*(i+m+1)*signQuartic d i)

theorem summandProduct_eq_normalized (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    summandProduct m d i = lambdaMax m d * delta d i * normalizedProduct m d i := by
  rw [summandProduct_normalization m d i hi (by omega), delta_eq_quartic d i hi hd]
  unfold normalizedProduct lambdaMax binomialFactor
  have hQ := signQuartic_ne_zero d i hi hd
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  field_simp (disch := first | exact hQ | linarith only [hiq, hdq, hm0])
  ring

theorem lambdaMax_succ_m (m d : ℕ) : lambdaMax (m+1) d =
    lambdaMax m d * ((d : ℚ)+m+1)*(d+m+2)/((m+1)*(d+m+3)) := by
  unfold lambdaMax
  have ht : m+1+d = (m+d)+1 := by omega
  rw [ht, choose_succ_both (m+d) m]
  push_cast
  field_simp
  ring

end SparsePaving
