import SparsePaving.Normalization

/-! Lemma `lem:u-fixed-d`: induction in the rank, starting with hockey-stick.
The summand is first in binomial form; its factorial identity is proved below. -/
namespace SparsePaving
set_option maxHeartbeats 2000000

def fixedRankSummand (m h i : ℕ) : ℚ :=
  i * (Nat.choose (i+m-1) (m-1) : ℚ) * Nat.choose (h-i+m) (i+m) /
    (((h : ℚ)-i)*(h-i+1))

theorem fixed_rank_base_sum (m i : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ i) :
    (∑ h ∈ Finset.range m, (Nat.choose (h+i-1) h : ℚ)) =
      Nat.choose (i+m-1) (m-1) := by
  have hsum := Nat.sum_range_add_choose (m-1) (i-1)
  rw [Nat.sub_add_cancel hm] at hsum
  have hs : (∑ h ∈ Finset.range m, Nat.choose (h+i-1) h) =
      ∑ h ∈ Finset.range m, Nat.choose (h+(i-1)) (i-1) := by
    apply Finset.sum_congr rfl
    intro h _
    have he : h+i-1 = h+(i-1) := by omega
    rw [he, ← Nat.choose_symm (by omega : i-1 ≤ h+(i-1))]
    congr 1
    omega
  have he : m-1+(i-1)+1 = i+m-1 := by omega
  have he' : i-1+1 = i := by omega
  rw [he, he'] at hsum
  have hsym := Nat.choose_symm (by omega : i ≤ i+m-1)
  have hn : i+m-1-i = m-1 := by omega
  rw [hn] at hsym
  have hh : (∑ h ∈ Finset.range m, Nat.choose (h+i-1) h) =
      Nat.choose (i+m-1) (m-1) := hs.trans (hsum.trans hsym.symm)
  exact_mod_cast hh

theorem uniformCoeff_fixed_rank_base (m i : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ i) :
    uniformCoeff m (2*i+1) i =
      (Nat.choose (2*i+1+m) i : ℚ) * fixedRankSummand m (2*i) i := by
  unfold uniformCoeff
  simp only [show i ≠ 0 by omega, ↓reduceIte]
  have hs : (∑ h ∈ Finset.range m,
      (Nat.choose (h+i-1) h : ℚ) * Nat.choose (2*i+1+h-i) (h+i+1)) =
      ∑ h ∈ Finset.range m, (Nat.choose (h+i-1) h : ℚ) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [show 2*i+1+h-i = h+i+1 by omega, Nat.choose_self]
    simp
  rw [hs, fixed_rank_base_sum m i hm hi]
  unfold fixedRankSummand
  rw [show 2*i-i+m=i+m by omega, Nat.choose_self]
  push_cast
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  field_simp (disch := linarith only [hiq])
  ring

theorem fixedRankSummand_rank_step (m d i : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hd : 2*i+1 ≤ d) :
    rankBoundaryFactor m d i * summandProduct m d i =
      (Nat.choose (d+1+m) i : ℚ) * fixedRankSummand m d i := by
  unfold rankBoundaryFactor summandProduct fixedRankSummand
  rw [show d+1+m=(d+m)+1 by omega, choose_succ_top (d+m) i (by omega)]
  rw [choose_succ_bottom (d-i+m) (i+m) (by omega)]
  have hc : (Nat.choose (i+m-1) m : ℚ) =
      (Nat.choose (i+m-1) (m-1) : ℚ) * i / m := by
    have h := choose_succ_bottom (i+m-1) (m-1) (by omega)
    rw [Nat.sub_add_cancel hm] at h
    push_cast [Nat.cast_sub (by omega : 1 ≤ i+m), Nat.cast_sub hm] at h
    convert h using 1
    ring
  rw [hc]
  push_cast [Nat.cast_sub (by omega : i ≤ d)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  field_simp (disch := linarith only [hiq,hmq,hdq])
  ring

/-- The general finite sum has the manuscript's index set `2*i ≤ h < d`. -/
theorem uniformCoeff_fixed_rank_sum (m d i : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hd : 2*i+1 ≤ d) :
    uniformCoeff m d i = (Nat.choose (d+m) i : ℚ) *
      ∑ h ∈ Finset.Ico (2*i) d, fixedRankSummand m h i := by
  induction d, hd using Nat.le_induction with
  | base =>
    simpa using uniformCoeff_fixed_rank_base m i hm hi
  | succ d hd ih =>
    rw [uniformCoeff_succ_d m d i hi hd, ih, fixedRankSummand_rank_step m d i hm hi hd,
      Finset.sum_Ico_succ_top (by omega : 2*i ≤ d)]
    rw [show d+1+m=(d+m)+1 by omega, choose_succ_top (d+m) i (by omega)]
    push_cast
    ring

theorem fixedRankSummand_factorial (m h i : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hh : 2*i ≤ h) :
    fixedRankSummand m h i =
      (Nat.factorial (h-i+m) : ℚ) /
        (((i : ℚ)+m) * Nat.factorial (i-1) * Nat.factorial (m-1) *
          ((h : ℚ)-i) * (h-i+1) * Nat.factorial (h-2*i)) := by
  unfold fixedRankSummand
  rw [Nat.cast_choose ℚ (by omega : m-1 ≤ i+m-1),
    Nat.cast_choose ℚ (by omega : i+m ≤ h-i+m)]
  rw [show i+m-1-(m-1)=i by omega, show h-i+m-(i+m)=h-2*i by omega]
  have hfm : (Nat.factorial (i+m) : ℚ) = (i+m)*Nat.factorial (i+m-1) := by
    nth_rw 1 [show i+m=(i+m-1)+1 by omega]
    rw [Nat.factorial_succ]
    push_cast [Nat.cast_sub (by omega : 1 ≤ i+m)]
    ring
  have hfi : (Nat.factorial i : ℚ) = i*Nat.factorial (i-1) := by
    nth_rw 1 [show i=(i-1)+1 by omega]
    rw [Nat.factorial_succ]
    push_cast [Nat.cast_sub hi]
    ring
  rw [hfm, hfi]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hhq : 2*(i : ℚ) ≤ h := by exact_mod_cast hh
  have hf (j : ℕ) : (Nat.factorial j : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp (disch := first | exact hf _ | linarith only [hiq,hmq,hhq])

/-- Exactly the displayed factorial formula `eq:u-fixed-d`. -/
theorem uniformCoeff_fixed_rank_factorial_sum (m d i : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hd : 2*i+1 ≤ d) :
    uniformCoeff m d i = (Nat.choose (d+m) i : ℚ) /
      (((i : ℚ)+m) * Nat.factorial (i-1) * Nat.factorial (m-1)) *
      ∑ h ∈ Finset.Ico (2*i) d, (Nat.factorial (h-i+m) : ℚ) /
        (((h : ℚ)-i)*(h-i+1)*Nat.factorial (h-2*i)) := by
  rw [uniformCoeff_fixed_rank_sum m d i hm hi hd, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [fixedRankSummand_factorial m h i hm hi (Finset.mem_Ico.mp hh).1]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SparsePaving
