import SparsePaving.TerminalFormulas

/-! Section 5, even ranks. The forward difference of the variable factor
of `F_k` gives the endpoint minimum on the integer interval [2, 2k].
On the remaining range we compare two increasing fractions. -/
namespace SparsePaving
set_option maxHeartbeats 2000000

def terminalShape (k x : ℚ) : ℚ := x/((x+k-1)*(x+k))

def evenTerminalLowerBound (k m : ℚ) : ℚ :=
  k*(k+2)/(2*(k+1))*terminalShape k m

theorem terminalShape_difference (k x y : ℚ) (hk : 3 ≤ k) (hx : 2 ≤ x)
    (hy : 2 ≤ y) :
    terminalShape k y - terminalShape k x =
      (y-x)*(k*(k-1)-x*y)/((x+k-1)*(x+k)*(y+k-1)*(y+k)) := by
  unfold terminalShape
  field_simp (disch := linarith only [hk,hx,hy])
  ring

/-- The forward difference vanishes at m = k-1 and changes sign there. -/
theorem terminalShape_forward_difference (k m : ℚ) (hk : 3 ≤ k) (hm : 2 ≤ m) :
    terminalShape k (m+1) - terminalShape k m =
      (k-m-1)/((m+k-1)*(m+k)*(m+k+1)) := by
  unfold terminalShape
  field_simp (disch := linarith only [hk,hm])
  ring

theorem terminalShape_mono_before (k x y : ℕ) (hk : 3 ≤ k) (hx : 2 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ k) : terminalShape k x ≤ terminalShape k y := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  revert hy
  induction y, hxy using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ y hxy ih =>
    intro hy
    have hyq : (2 : ℚ) ≤ y := by exact_mod_cast hx.trans hxy
    have hyk : (y : ℚ)+1 ≤ k := by exact_mod_cast hy
    have hp : 0 < (y : ℚ)+k-1 := by linarith
    apply (ih (by omega)).trans
    apply sub_nonneg.mp
    rw [Nat.cast_succ, terminalShape_forward_difference _ _ hkq hyq]
    exact div_nonneg (by linarith) (by positivity)

theorem terminalShape_antitone_after (k x y : ℕ) (hk : 3 ≤ k) (hx : 2 ≤ x)
    (hxy : x ≤ y) (hcrit : k ≤ x+1) : terminalShape k y ≤ terminalShape k x := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y hxy ih =>
    have hyq : (2 : ℚ) ≤ y := by exact_mod_cast hx.trans hxy
    have hyk : (k : ℚ) ≤ (y : ℚ)+1 := by exact_mod_cast (show k ≤ y+1 by omega)
    have hp : 0 < (y : ℚ)+k-1 := by linarith
    apply le_trans _ ih
    apply sub_nonpos.mp
    rw [Nat.cast_succ, terminalShape_forward_difference _ _ hkq hyq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Multiplication by the positive factor in `F_k` preserves the comparisons
with the two endpoints. -/
theorem evenTerminalLowerBound_endpoints (k m : ℕ) (hk : 3 ≤ k) (hm : 2 ≤ m)
    (hmk : m ≤ 2*k) :
    min (evenTerminalLowerBound k 2) (evenTerminalLowerBound k (2*(k : ℚ))) ≤
      evenTerminalLowerBound k m := by
  have hscale : 0 ≤ (k : ℚ)*(k+2)/(2*(k+1)) := by positivity
  by_cases hc : m ≤ k
  · apply (min_le_left _ _).trans
    have hl := terminalShape_mono_before k 2 m hk le_rfl hm hc
    push_cast at hl
    exact mul_le_mul_of_nonneg_left hl hscale
  · apply (min_le_right _ _).trans
    have hr := terminalShape_antitone_after k m (2*k) hk hm hmk (by omega)
    push_cast at hr
    exact mul_le_mul_of_nonneg_left hr hscale

theorem evenTerminalLowerBound_at_two (k : ℚ) (hk : 3 ≤ k) :
    evenTerminalLowerBound k 2 = k/(k+1)^2 := by
  unfold evenTerminalLowerBound terminalShape
  field_simp (disch := linarith only [hk])
  ring

theorem evenTerminalLowerBound_at_twice (k : ℚ) (hk : 3 ≤ k) :
    evenTerminalLowerBound k (2*k) = k*(k+2)/(3*(k+1)*(3*k-1)) := by
  unfold evenTerminalLowerBound terminalShape
  field_simp (disch := linarith only [hk])
  ring

theorem evenTerminalLowerBound_two_gt (k : ℚ) (hk : 3 ≤ k) :
    1/(2*k+1) < evenTerminalLowerBound k 2 := by
  rw [evenTerminalLowerBound_at_two k hk]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [sq_nonneg (k-2)]

theorem evenTerminalLowerBound_twice_gt (k : ℚ) (hk : 3 ≤ k) :
    1/(2*k+1) < evenTerminalLowerBound k (2*k) := by
  rw [evenTerminalLowerBound_at_twice k hk]
  have hk3 : 0 < 3*k-1 := by linarith
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hx : 0 ≤ k-3 := by linarith
  have hp : 0 < 2*(k-3)^3+14*(k-3)^2+26*(k-3)+9 := by positivity
  nlinarith only [hp]

theorem evenTerminalLowerBound_low (k m : ℕ) (hk : 3 ≤ k) (hm : 2 ≤ m)
    (hmk : m ≤ 2*k) : 1/(2*(k : ℚ)+1) < evenTerminalLowerBound k m := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  exact (lt_min (evenTerminalLowerBound_two_gt k hkq)
    (evenTerminalLowerBound_twice_gt k hkq)).trans_le
      (evenTerminalLowerBound_endpoints k m hk hm hmk)

theorem terminal_fraction_one_mono (k x y : ℚ) (hk : 3 ≤ k) (hx : 2 ≤ x)
    (hxy : x ≤ y) : x/(x+k) ≤ y/(y+k) := by
  apply (div_le_div_iff₀ (by positivity) (by linarith)).2
  nlinarith [mul_nonneg (by linarith : 0 ≤ k) (sub_nonneg.mpr hxy)]

theorem terminal_fraction_two_mono (k x y : ℚ) (hk : 3 ≤ k) (hx : 2 ≤ x)
    (hxy : x ≤ y) : (x+1)/(x+k-1) ≤ (y+1)/(y+k-1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg (by linarith : 0 ≤ k-2) (sub_nonneg.mpr hxy)]

theorem evenTerminalLowerBound_product (k m : ℚ) :
    (m+1)*evenTerminalLowerBound k m =
      k*(k+2)/(2*(k+1))*(m/(m+k))*((m+1)/(m+k-1)) := by
  unfold evenTerminalLowerBound terminalShape
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The two fractions are increasing, so the tail is bounded by its value
at `m=2*k`. -/
theorem evenTerminalLowerBound_tail_mono (k m : ℚ) (hk : 3 ≤ k) (hm : 2*k ≤ m) :
    (2*k+1)*evenTerminalLowerBound k (2*k) ≤ (m+1)*evenTerminalLowerBound k m := by
  rw [evenTerminalLowerBound_product, evenTerminalLowerBound_product]
  have h₁ := terminal_fraction_one_mono k (2*k) m hk (by linarith) hm
  have h₂ := terminal_fraction_two_mono k (2*k) m hk (by linarith) hm
  have ha : 0 ≤ (2*k+1)/(2*k+k-1) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ m/(m+k) := div_nonneg (by linarith) (by linarith)
  have hc : 0 ≤ k*(k+2)/(2*(k+1)) := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ ha hb) hc

theorem evenTerminalLowerBound_high (k m : ℚ) (hk : 3 ≤ k) (hm : 2*k ≤ m) :
    1/(m+1) < evenTerminalLowerBound k m := by
  have he := evenTerminalLowerBound_twice_gt k hk
  have hp : 1 < (2*k+1)*evenTerminalLowerBound k (2*k) := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2*k+1)).mp he
    nlinarith only [h]
  have htail := evenTerminalLowerBound_tail_mono k m hk hm
  apply (div_lt_iff₀ (by linarith : 0 < m+1)).mpr
  nlinarith only [hp,htail]

theorem evenTerminalLowerBound_lt_ratio (k m : ℚ) (hk : 3 ≤ k) (hm : 2 ≤ m) :
    evenTerminalLowerBound k m < evenTerminalRatio m k := by
  have he : evenTerminalRatio m k-evenTerminalLowerBound k m =
      k*m*(k+2)/((k-1)*(k+1)*(k+m-1)*(k+m)*(k+m+1)) := by
    unfold evenTerminalRatio evenTerminalLowerBound terminalShape
    field_simp (disch := linarith only [hk,hm])
    ring
  have hk1 : 0 < k-1 := by linarith
  have hkm : 0 < k+m-1 := by linarith
  have hp : 0 < k*m*(k+2)/((k-1)*(k+1)*(k+m-1)*(k+m)*(k+m+1)) := by positivity
  linarith only [he,hp]

end SparsePaving
