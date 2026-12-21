import SparsePaving.ManuscriptTerminalBounds

namespace SparsePaving

theorem oddTerminalRatio_gt_min (m k : ℚ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    min (1/(m+1)) (1/(2*k+2)) < oddTerminalRatio m k := by
  have hkbase : 0 < k^2-k-1 := by nlinarith [sq_nonneg (k-2)]
  unfold oddTerminalRatio
  by_cases hmk : m ≤ 2*k+1
  · apply lt_of_le_of_lt (min_le_right _ _)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hp : 0 < (m-1)*(k^2+k-m) := mul_pos (by linarith) (by linarith)
    nlinarith only [hp]
  · apply lt_of_le_of_lt (min_le_left _ _)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hx : 0 ≤ m-(2*k+1) := by linarith
    have he : m^2-3*m-2*k-2 =
        (m-(2*k+1))^2+(4*k-1)*(m-(2*k+1))+4*(k^2-k-1) := by ring
    have hp : 0 < m^2-3*m-2*k-2 := by
      rw [he]
      have : 0 < 4*k-1 := by linarith
      positivity
    have hprod : 0 < k*(m^2-3*m-2*k-2) := mul_pos (by linarith) hp
    nlinarith only [hprod]

/-- Section 5: first pass below the terminal ratio to `F_k`, then use
its endpoint minimum or the increasing product on the tail. -/
theorem evenTerminalRatio_gt_min (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    min (1/((m : ℚ)+1)) (1/(2*(k : ℚ)+1)) < evenTerminalRatio m k := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hF := evenTerminalLowerBound_lt_ratio k m hkq (by exact_mod_cast hm)
  by_cases hmk : m ≤ 2*k
  · exact (min_le_right _ _).trans_lt ((evenTerminalLowerBound_low k m hk hm hmk).trans hF)
  · have hhigh : 2*(k : ℚ) ≤ m := by exact_mod_cast (show 2*k ≤ m by omega)
    exact (min_le_left _ _).trans_lt ((evenTerminalLowerBound_high k m hkq hhigh).trans hF)

theorem coeff_pos_of_terminal_ratio (m d i : ℕ) (lam ratio : ℚ)
    (h : Admissible m d lam) (hcor : 0 < correction d i)
    (hratio : min (1/((m : ℚ)+1)) (1/((d : ℚ)+1)) < ratio)
    (hu : uniformCoeff m d i = (Nat.choose (m+d) m : ℚ)*correction d i*ratio) :
    0 < coeff m d lam i := by
  have hC : (0 : ℚ) < Nat.choose (m+d) m := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m+d)
  have hp := mul_lt_mul_of_pos_left hratio hC
  have hfac : 0 < (Nat.choose (m+d) m : ℚ)*ratio-lam := by
    nlinarith only [hp,h.2]
  change 0 < uniformCoeff m d i - lam*correction d i
  rw [hu]
  have he : (Nat.choose (m+d) m : ℚ)*correction d i*ratio-lam*correction d i =
      correction d i*((Nat.choose (m+d) m : ℚ)*ratio-lam) := by ring
  rw [he]
  exact mul_pos hcor hfac

theorem terminal_coefficient_pos (m d : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam) :
    0 < coeff m d lam (degreeBound d) := by
  let k := degreeBound d
  have hk : 2 ≤ k := by dsimp [k,degreeBound]; omega
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have he : d = 2*k+1 ∨ d = 2*k+2 := by dsimp [k,degreeBound]; omega
  change 0 < coeff m d lam k
  rcases he with he | he
  · have hu := terminal_odd_factor m k (by omega)
    have hc := correction_terminal_odd_pos k (by omega)
    have hr := oddTerminalRatio_gt_min m k hmq hkq
    rw [← he] at hu hc
    apply coeff_pos_of_terminal_ratio m d k lam (oddTerminalRatio m k) h hc _ hu
    have heq : (d : ℚ) = 2*(k : ℚ)+1 := by exact_mod_cast he
    simpa only [heq,add_assoc,show (1:ℚ)+1=2 by norm_num] using hr
  · have hu := terminal_even_factor m k (by omega)
    have hc := correction_terminal_even_pos k (by omega)
    have hr := evenTerminalRatio_gt_min m (k+1) hm (by omega)
    push_cast at hr
    rw [← he] at hu hc
    apply coeff_pos_of_terminal_ratio m d k lam (evenTerminalRatio m (k+1)) h hc _ hu
    have heq : (d : ℚ)+1 = 2*((k : ℚ)+1)+1 := by exact_mod_cast (by omega : d+1 = 2*(k+1)+1)
    simpa only [heq] using hr

end SparsePaving
