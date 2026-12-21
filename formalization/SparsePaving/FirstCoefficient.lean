import SparsePaving.RankFive

/-! Evaluation of the first coefficient by a finite binomial sum. -/

namespace SparsePaving

private theorem first_summand (d h : ℕ) (hd : 3 ≤ d) :
    Nat.choose (d+h-1) (h+1+1) = Nat.choose (h+(d-3)+2) (d-3) := by
  have ht : d+h-1 = h+(d-3)+2 := by omega
  rw [Nat.choose_symm_of_eq_add (b := d-3) (by omega), ht]

private theorem first_sum (m k : ℕ) :
    (∑ h ∈ Finset.range m, Nat.choose (h+k+2) k) = Nat.choose (m+k+2) (k+1) - (k+2) := by
  have he : (∑ h ∈ Finset.range m, Nat.choose (h+k+2) k) + (k+2) =
      Nat.choose (m+k+2) (k+1) := by
    induction m with
    | zero => simp [Nat.choose_succ_self_right, Nat.add_comm, Nat.add_left_comm]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have ht : m+1+k+2 = (m+k+2)+1 := by omega
      rw [ht, Nat.choose_succ_succ']
      omega
  omega

theorem uniformCoeff_one (m d : ℕ) (hd : 3 ≤ d) :
    uniformCoeff m d 1 =
      (d : ℚ) / (m+1) * (Nat.choose (m+d) m : ℚ) - (m+d) := by
  have hd1 : (d : ℚ)-1 ≠ 0 := by exact_mod_cast (by omega : (d : ℤ)-1 ≠ 0)
  have hm1 : (m : ℚ)+1 ≠ 0 := by positivity
  have ht : m+(d-3)+2 = m+d-1 := by omega
  have hk : d-3+1 = d-2 := by omega
  have hsum : (∑ h ∈ Finset.range m, (Nat.choose (d+h-1) (h+1+1) : ℚ)) =
      (Nat.choose (m+d-1) (d-2) : ℚ) - (d-1) := by
    have hnat : (∑ h ∈ Finset.range m, Nat.choose (d+h-1) (h+1+1)) + (d-1) =
        Nat.choose (m+d-1) (d-2) := by
      simp_rw [first_summand d _ (by omega)]
      have hh' := first_sum m (d-3)
      have hle : d-1 ≤ Nat.choose (m+d-1) (d-2) := by
        have := Nat.choose_le_choose (d-2) (by omega : d-1 ≤ m+d-1)
        have h0 : Nat.choose (d-1) (d-2) = d-1 := by
          have hdd : d-1 = (d-2)+1 := by omega
          rw [hdd, Nat.choose_succ_self_right]
        rwa [h0] at this
      rw [hh', ht, hk]
      omega
    have hq := congrArg (fun n : ℕ => (n : ℚ)) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hq
    linarith
  have hchoose : (Nat.choose (m+d-1) (d-2) : ℚ) * ((m : ℚ)+1) * (m+d) =
      (Nat.choose (m+d) m : ℚ) * d * (d-1) := by
    have h1 := Nat.choose_succ_right_eq (m+d-1) (d-2)
    have h2 := Nat.add_one_mul_choose_eq (m+d-1) (d-1)
    have hn : m+d-1+1 = m+d := by omega
    have hdd : d-2+1 = d-1 := by omega
    have hdd' : d-1+1 = d := by omega
    have hdif : m+d-1-(d-2) = m+1 := by omega
    rw [hdd, hdif] at h1
    rw [hn, hdd'] at h2
    have hs : Nat.choose (m+d) d = Nat.choose (m+d) m :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hs] at h2
    have h1q := congrArg (fun n : ℕ => (n : ℚ)) h1
    have h2q := congrArg (fun n : ℕ => (n : ℚ)) h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at h1q h2q
    nlinarith
  simp only [uniformCoeff, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
    Nat.choose_one_right, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul]
  rw [hsum]
  push_cast
  field_simp
  nlinarith [hchoose]

theorem correction_one (d : ℕ) (hd : 4 ≤ d) : correction d 1 = (d : ℚ)-1 := by
  unfold correction
  rw [uniformCoeff_one 1 d (by omega), uniformCoeff_one 1 (d-1) (by omega)]
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_sub (by omega : 1 ≤ d)]
  ring

theorem coeff_one (m d : ℕ) (lam : ℚ) (hd : 4 ≤ d) :
    coeff m d lam 1 = (d : ℚ)/(m+1) * (Nat.choose (m+d) m : ℚ) - (m+d) - lam*(d-1) := by
  change uniformCoeff m d 1 - lam * correction d 1 = _
  rw [uniformCoeff_one m d (by omega), correction_one d hd]

end SparsePaving
