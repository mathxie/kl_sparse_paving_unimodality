import SparsePaving.GlobalModes
import SparsePaving.TerminalPositive
import SparsePaving.RatioCorankOne

namespace SparsePaving
set_option maxHeartbeats 2000000

theorem uniformCoeff_corank_one_all (d i : ℕ) (hd : 1 ≤ d) :
    uniformCoeff 1 d i = (Nat.choose (d+1) i : ℚ)/(d-i) * Nat.choose (d-i) (i+1) := by
  by_cases hi : i = 0
  · subst i
    simp only [uniformCoeff_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      sub_zero, Nat.zero_add, Nat.sub_zero, Nat.choose_one_right]
    exact (div_mul_cancel₀ _ (by exact_mod_cast (by omega : d ≠ 0))).symm
  · exact uniformCoeff_corank_one d i (by omega)

theorem uniformCoeff_corank_one_pos (d i : ℕ) (hd : 2*i+1 ≤ d) :
    0 < uniformCoeff 1 d i := by
  rw [uniformCoeff_corank_one_all d i (by omega)]
  have h₁ : (0 : ℚ) < Nat.choose (d+1) i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ d+1)
  have h₂ : (0 : ℚ) < Nat.choose (d-i) (i+1) := by exact_mod_cast Nat.choose_pos (by omega : i+1 ≤ d-i)
  have h₃ : (0 : ℚ) < d-i := by exact_mod_cast (by omega : (0:ℤ)<d-i)
  exact mul_pos (div_pos h₁ h₃) h₂

theorem corank_one_ratio (d i : ℕ) (hd : 2*i+3 ≤ d) :
    uniformCoeff 1 d (i+1) = uniformCoeff 1 d i * corankOneRatio d i := by
  rw [uniformCoeff_corank_one_all d (i+1) (by omega), uniformCoeff_corank_one_all d i (by omega)]
  rw [choose_succ_bottom (d+1) i (by omega), show d-(i+1)=(d-i)-1 by omega,
    choose_pred_succ (d-i) (i+1) (by omega)]
  unfold corankOneRatio
  have hiq : (0:ℚ) ≤ i := by positivity
  have hdq : 2*(i:ℚ)+3 ≤ d := by exact_mod_cast hd
  push_cast [Nat.cast_sub (by omega : i ≤ d)]
  field_simp (disch := linarith only [hiq,hdq])
  ring

theorem corank_one_strict (d : ℕ) (hd : 1 ≤ d) :
    StrictUnimodalAt (uniformCoeff 1 d) (degreeBound d) (d/3) := by
  have hb : d/3 ≤ degreeBound d := by unfold degreeBound; omega
  refine ⟨hb,?_,?_⟩
  · intro i hi
    have hd' : 2*i+3 ≤ d := by unfold degreeBound at hb; omega
    rw [corank_one_ratio d i hd']
    have hp := uniformCoeff_corank_one_pos d i (by omega)
    have hr := corankOneRatio_gt_one d i (by positivity) (by exact_mod_cast (by omega : 3*i+3 ≤ d))
    nlinarith
  · intro i hi his
    have hd' : 2*i+3 ≤ d := by unfold degreeBound at his; omega
    rw [corank_one_ratio d i hd']
    have hp := uniformCoeff_corank_one_pos d i (by omega)
    have hr := corankOneRatio_lt_one d i (by exact_mod_cast hd') (by exact_mod_cast (by omega : d ≤ 3*i+2))
    nlinarith

theorem corank_one_lambda (d lam : ℕ) (h : Admissible 1 d lam) : lam = 0 ∨ lam = 1 := by
  have hp : (0:ℚ) ≤ Nat.choose (1+d) 1 := by positivity
  have hb := h.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp)
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hb
  have he : (1:ℚ)/((d:ℚ)+1)*(1+d) = 1 := by field_simp; ring
  rw [he] at hb
  have : lam ≤ 1 := by exact_mod_cast hb
  omega

@[simp] theorem coeff_lambda_zero (m d i : ℕ) : coeff m d 0 i = uniformCoeff m d i := by simp [coeff]
@[simp] theorem coeff_corank_one_lambda_one (d i : ℕ) : coeff 1 d 1 i = uniformCoeff 1 (d-1) i := by simp [coeff]

theorem corank_one_sparse_strict (d lam : ℕ) (hd : 1 ≤ d) (h : Admissible 1 d lam) :
    StrictUnimodalAt (coeff 1 d lam) (degreeBound d) ((d-lam)/3) := by
  by_cases hd1 : d = 1
  · subst d
    have he : (1-lam)/3 = 0 := by omega
    rw [he]
    exact ⟨by decide,by intro i hi; omega,by intro i hi his; change i < 0 at his; omega⟩
  rcases corank_one_lambda d lam h with rfl | rfl
  · have he : coeff 1 d (0:ℕ) = uniformCoeff 1 d := funext (coeff_lambda_zero 1 d)
    rw [he, Nat.sub_zero]
    exact corank_one_strict d (by omega)
  · have heq : coeff 1 d (1:ℕ) = uniformCoeff 1 (d-1) := funext (coeff_corank_one_lambda_one d)
    rw [heq]
    have hs := corank_one_strict (d-1) (by omega)
    have hb := hs.1
    refine ⟨by unfold degreeBound at *; omega,hs.2.1,?_⟩
    intro i hi his
    by_cases hi' : i < degreeBound (d-1)
    · exact hs.2.2 i hi hi'
    · have he : i = degreeBound (d-1) := by unfold degreeBound at *; omega
      have hd' : 2*i+1 ≤ d-1 := by unfold degreeBound at *; omega
      have hp := uniformCoeff_corank_one_pos (d-1) i hd'
      rw [uniformCoeff_above_degree 1 (d-1) (i+1) (by omega) (by unfold degreeBound at *; omega)]
      exact hp

theorem strictUnimodality_all_coranks (m d lam : ℕ) (hm : 1 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) (hex : ¬ PlateauParameters m d lam) :
    StrictlyUnimodal (coeff m d lam) (degreeBound d) := by
  by_cases hm1 : m = 1
  · subst m
    exact ⟨(d-lam)/3,corank_one_sparse_strict d lam (by omega) h⟩
  · exact globalStrictUnimodality m d lam (by omega) hd h hex

end SparsePaving
