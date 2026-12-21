import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! Exact coefficient definitions from `spkl.tex`: `eq:u-def-sum`,
`eq:a-coeff`, and `eq:lambda-max`.
These are numerical definitions. Their identification with matroid KL polynomials
is a separate mathematical assertion, not an axiom of this development. -/

namespace SparsePaving

def degreeBound (d : ℕ) : ℕ := (d - 1) / 2

def uniformCoeff (m d i : ℕ) : ℚ :=
  if i = 0 then 1 else
    (Nat.choose (d + m) i : ℚ) / (d - i : ℚ) *
      ∑ h ∈ Finset.range m,
        (Nat.choose (h + i - 1) h : ℚ) * Nat.choose (d + h - i) (h + i + 1)

def coeff (m d : ℕ) (lam : ℚ) (i : ℕ) : ℚ :=
  uniformCoeff m d i - lam * (uniformCoeff 1 d i - uniformCoeff 1 (d - 1) i)

def lambdaMax (m d : ℕ) : ℚ :=
  (Nat.choose (m + d) m : ℚ) / (((m : ℚ) + d) / 2 + 1)

/-- The bound in `eq:lambda-range`; the extremal quantity is not separately named. -/
def Admissible (m d : ℕ) (lam : ℚ) : Prop :=
  0 ≤ lam ∧ lam ≤ min (1 / ((m : ℚ) + 1)) (1 / ((d : ℚ) + 1)) *
    (Nat.choose (m + d) m : ℚ)

/-- Forward difference in the coefficient index. -/
def deltaI (f : ℕ → ℚ) (i : ℕ) : ℚ := f (i + 1) - f i

/-- Forward difference in the rank parameter. -/
def deltaD (f : ℕ → ℚ) (d : ℕ) : ℚ := f (d + 1) - f d

def correction (d i : ℕ) : ℚ := uniformCoeff 1 d i - uniformCoeff 1 (d - 1) i

def delta (d i : ℕ) : ℚ := deltaI (correction d) i

def normalizedDifference (m d i : ℕ) : ℚ :=
  deltaI (uniformCoeff m d) i / (lambdaMax m d * delta d i)

@[simp] theorem uniformCoeff_zero (m d : ℕ) : uniformCoeff m d 0 = 1 := by
  simp [uniformCoeff]

@[simp] theorem coeff_zero (m d : ℕ) (lam : ℚ) : coeff m d lam 0 = 1 := by
  simp [coeff]

theorem correction_eq_deltaD (d i : ℕ) (hd : 1 ≤ d) :
    correction d i = deltaD (fun r => uniformCoeff 1 r i) (d - 1) := by
  simp [correction, deltaD, Nat.sub_add_cancel hd]

theorem coeff_difference (m d i : ℕ) (lam : ℚ) :
    deltaI (coeff m d lam) i = deltaI (uniformCoeff m d) i - lam * delta d i := by
  simp only [deltaI, coeff, delta, correction]
  ring

theorem lambdaMax_pos (m d : ℕ) : 0 < lambdaMax m d := by
  unfold lambdaMax
  apply div_pos
  · exact_mod_cast Nat.choose_pos (by omega : m ≤ m + d)
  · positivity

theorem admissible_le_lambdaMax {m d : ℕ} {lam : ℚ} (h : Admissible m d lam) :
    lam ≤ lambdaMax m d := by
  have hm : (0 : ℚ) < m + 1 := by positivity
  have hd : (0 : ℚ) < d + 1 := by positivity
  have he : (0 : ℚ) < ((m : ℚ) + d) / 2 + 1 := by positivity
  have hc : (0 : ℚ) ≤ Nat.choose (m + d) m := by positivity
  apply h.2.trans
  unfold lambdaMax
  conv_rhs => rw [div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hc
  by_cases hmd : m ≤ d
  · have hmd' : (m : ℚ) ≤ d := by exact_mod_cast hmd
    apply (min_le_right _ _).trans
    simpa only [one_div] using (one_div_le_one_div_of_le he (by linarith :
      ((m : ℚ) + d) / 2 + 1 ≤ d + 1))
  · have hdm' : (d : ℚ) ≤ m := by exact_mod_cast (by omega : d ≤ m)
    apply (min_le_left _ _).trans
    simpa only [one_div] using (one_div_le_one_div_of_le he (by linarith :
      ((m : ℚ) + d) / 2 + 1 ≤ m + 1))

theorem difference_factorization (m d i : ℕ) (lam : ℚ) (hδ : delta d i ≠ 0) :
    deltaI (coeff m d lam) i =
      delta d i * (lambdaMax m d * normalizedDifference m d i - lam) := by
  rw [coeff_difference]
  unfold normalizedDifference
  have hL := ne_of_gt (lambdaMax_pos m d)
  field_simp

theorem normalized_factor_pos {m d i : ℕ} {lam : ℚ}
    (h : Admissible m d lam) (hb : 1 < normalizedDifference m d i) :
    0 < lambdaMax m d * normalizedDifference m d i - lam := by
  have hL := lambdaMax_pos m d
  have hl := admissible_le_lambdaMax h
  nlinarith

theorem difference_pos_of_normalized {m d i : ℕ} {lam : ℚ}
    (h : Admissible m d lam) (hδ : 0 < delta d i)
    (hb : 1 < normalizedDifference m d i) : 0 < deltaI (coeff m d lam) i := by
  rw [difference_factorization m d i lam (ne_of_gt hδ)]
  exact mul_pos hδ (normalized_factor_pos h hb)

theorem difference_neg_of_normalized {m d i : ℕ} {lam : ℚ}
    (h : Admissible m d lam) (hδ : delta d i < 0)
    (hb : 1 < normalizedDifference m d i) : deltaI (coeff m d lam) i < 0 := by
  rw [difference_factorization m d i lam (ne_of_lt hδ)]
  exact mul_neg_of_neg_of_pos hδ (normalized_factor_pos h hb)

theorem affine_step_gt_one {b q r : ℚ} (hb : 1 ≤ b) (hq : 0 < q)
    (hqr : 1 < q + r) : 1 < q * b + r := by nlinarith

end SparsePaving
