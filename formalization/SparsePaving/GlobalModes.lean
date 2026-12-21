import SparsePaving.StrictUnimodality

namespace SparsePaving

def predictedMode (m d : ℕ) : ℕ :=
  if d % 3 = 2 ∧ d+7 ≤ 3*m then d/3+1 else d/3

def ModeException (m d lam : ℕ) : Prop :=
  (m = 4 ∧ d = 5 ∧ 4 ≤ lam ∧ lam ≤ 21) ∨
  (m = 5 ∧ d = 5 ∧ 26 ≤ lam ∧ lam ≤ 42) ∨
  (m = 5 ∧ d = 8 ∧ 83 ≤ lam ∧ lam ≤ 143) ∨
  (m = 6 ∧ d = 11 ∧ 940 ≤ lam ∧ lam ≤ 1031)

theorem StrictUnimodalAt.unique_mode {c : ℕ → ℚ} {s r : ℕ}
    (h : StrictUnimodalAt c s r) : IsMode c s r ∧ ∀ j, IsMode c s j → j = r := by
  refine ⟨h.unimodalAt.isMode,?_⟩
  intro j hj
  have hr := h.1
  have hjb := hj.1
  by_cases hjr : j < r
  · have hh := hj.2 (j+1) (by omega)
    have hi := h.2.1 j hjr
    linarith
  by_cases he : j = r
  · exact he
  have hj1 : 1 ≤ j := by omega
  have hh := hj.2 (j-1) (by omega)
  have hi := h.2.2 (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hj1] at hi
  linarith

theorem mode_at_floor_of_gap_nonpos (m d : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam)
    (hgap : d % 3 = 2 → deltaI (coeff m d lam) (d/3) ≤ 0) :
    UnimodalAt (coeff m d lam) (degreeBound d) (d/3) := by
  have hs := globalFirstDifferenceSigns m d lam hm hd h
  refine ⟨by unfold degreeBound; omega,?_,?_⟩
  · intro i hi
    by_cases hi0 : i = 0
    · subst i
      have hf : coeff m d lam 0 < coeff m d lam 1 := by
        simpa only [coeff_zero] using firstCoeff_gt_one hm hd h
      exact hf.le
    · have hi' := hs.1 i (by omega) (by omega)
      exact (sub_pos.mp hi').le
  · intro i hi his
    by_cases hmod : d % 3 = 2
    · by_cases he : i = d/3
      · subst i
        exact sub_nonpos.mp (hgap hmod)
      · exact (sub_neg.mp (hs.2 i (by omega) his)).le
    · exact (sub_neg.mp (hs.2 i (by omega) his)).le

theorem mode_at_succ_of_gap_nonneg (m d : ℕ) (lam : ℚ)
    (hm : 2 ≤ m) (hd : 5 ≤ d) (h : Admissible m d lam) (hmod : d % 3 = 2)
    (hgap : 0 ≤ deltaI (coeff m d lam) (d/3)) :
    UnimodalAt (coeff m d lam) (degreeBound d) (d/3+1) := by
  have hs := globalFirstDifferenceSigns m d lam hm hd h
  refine ⟨by unfold degreeBound; omega,?_,?_⟩
  · intro i hi
    by_cases he : i = d/3
    · subst i
      exact sub_nonneg.mp hgap
    by_cases hi0 : i = 0
    · subst i
      have hf : coeff m d lam 0 < coeff m d lam 1 := by
        simpa only [coeff_zero] using firstCoeff_gt_one hm hd h
      exact hf.le
    · exact (sub_pos.mp (hs.1 i (by omega) (by omega))).le
  · intro i hi his
    exact (sub_neg.mp (hs.2 i (by omega) his)).le

theorem admissible_bound_45 (lam : ℕ) (h : Admissible 4 5 lam) : lam ≤ 21 := by
  have hh := h.2
  norm_num [Nat.choose] at hh
  exact_mod_cast hh

theorem admissible_bound_55 (lam : ℕ) (h : Admissible 5 5 lam) : lam ≤ 42 := by
  have hh := h.2
  norm_num [Nat.choose] at hh
  exact_mod_cast hh

theorem admissible_bound_65 (lam : ℕ) (h : Admissible 6 5 lam) : lam ≤ 66 := by
  have hh := h.2
  norm_num [Nat.choose] at hh
  exact_mod_cast hh

theorem admissible_bound_58 (lam : ℕ) (h : Admissible 5 8 lam) : lam ≤ 143 := by
  have hh := h.2
  norm_num [Nat.choose] at hh
  exact_mod_cast hh

theorem admissible_bound_611 (lam : ℕ) (h : Admissible 6 11 lam) : lam ≤ 1031 := by
  have hh := h.2
  norm_num [Nat.choose] at hh
  have hh' : 3*lam ≤ 3094 := by exact_mod_cast (show (3:ℚ)*lam ≤ 3094 by linarith)
  omega

theorem critical_nonneg_outside_exceptions (m q lam : ℕ)
    (hq : 1 ≤ q) (hmq : q+3 ≤ m) (h : Admissible m (3*q+2) lam)
    (hex : ¬ ModeException m (3*q+2) lam) : 0 ≤ deltaI (coeff m (3*q+2) lam) q := by
  by_cases hq1 : q = 1
  · subst q
    by_cases hm7 : 7 ≤ m
    · exact (rankFive_middle_pos hm7 h).le
    have hl : lam ≤ (if m = 4 then 3 else if m = 5 then 25 else 66) := by
      interval_cases m
      · have hb := admissible_bound_45 lam h
        have he : ¬ (4 ≤ lam ∧ lam ≤ 21) := by
          intro hh
          exact hex (Or.inl ⟨rfl,rfl,hh⟩)
        simp only [↓reduceIte]
        omega
      · have hb := admissible_bound_55 lam h
        have he : ¬ (26 ≤ lam ∧ lam ≤ 42) := by
          intro hh
          exact hex (Or.inr (Or.inl ⟨rfl,rfl,hh⟩))
        norm_num
        omega
      · simpa using admissible_bound_65 lam h
    rw [rankFive_middle_difference]
    interval_cases m <;> norm_num at hl ⊢ <;> exact_mod_cast hl
  by_cases h58 : m = 5 ∧ q = 2
  · obtain ⟨rfl,rfl⟩ := h58
    have hb := admissible_bound_58 lam h
    have he : ¬ (83 ≤ lam ∧ lam ≤ 143) := by
      intro hh
      exact hex (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hh⟩)))
    have hl : lam ≤ 82 := by omega
    have hlq : (lam : ℚ) ≤ 82 := by exact_mod_cast hl
    rw [critical_difference_58]
    linarith
  by_cases h611 : m = 6 ∧ q = 3
  · obtain ⟨rfl,rfl⟩ := h611
    have hb := admissible_bound_611 lam h
    have he : ¬ (940 ≤ lam ∧ lam ≤ 1031) := by
      intro hh
      exact hex (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hh⟩)))
    have hl : lam ≤ 939 := by omega
    have hlq : (lam : ℚ) ≤ 939 := by exact_mod_cast hl
    rw [critical_difference_611]
    linarith
  exact (critical_coefficient_difference_pos m q lam (by omega) hmq (by omega) h).le

theorem predicted_mode (m d lam : ℕ) (hm : 2 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) (hex : ¬ ModeException m d lam) :
    IsMode (coeff m d lam) (degreeBound d) (predictedMode m d) := by
  unfold predictedMode
  split_ifs with hh
  · have he : d = 3*(d/3)+2 := by omega
    apply (mode_at_succ_of_gap_nonneg m d lam hm hd h hh.1 _).isMode
    have hc := critical_nonneg_outside_exceptions m (d/3) lam (by omega) (by omega)
      (by simpa only [← he] using h) (by simpa only [← he] using hex)
    simpa only [← he] using hc
  · apply (mode_at_floor_of_gap_nonpos m d lam hm hd h _).isMode
    intro hmod
    have he : d = 3*(d/3)+2 := by omega
    have hc := critical_coefficient_difference_neg m (d/3) lam hm (by omega)
      (by omega) (by positivity)
    simpa only [← he] using hc.le

theorem exception_difference_neg (m d lam : ℕ) (hex : ModeException m d lam) :
    deltaI (coeff m d lam) (d/3) < 0 := by
  rcases hex with ⟨rfl,rfl,hl,_⟩ | ⟨rfl,rfl,hl,_⟩ | ⟨rfl,rfl,hl,_⟩ | ⟨rfl,rfl,hl,_⟩
  · rw [show (5:ℕ)/3=1 by rfl, rankFive_middle_difference]
    have hlq : (4:ℚ) ≤ lam := by exact_mod_cast hl
    norm_num
    linarith
  · rw [show (5:ℕ)/3=1 by rfl, rankFive_middle_difference]
    have hlq : (26:ℚ) ≤ lam := by exact_mod_cast hl
    norm_num
    linarith
  · rw [show (8:ℕ)/3=2 by rfl, critical_difference_58]
    have hlq : (83:ℚ) ≤ lam := by exact_mod_cast hl
    linarith
  · rw [show (11:ℕ)/3=3 by rfl, critical_difference_611]
    have hlq : (940:ℚ) ≤ lam := by exact_mod_cast hl
    linarith

theorem exception_unique_mode (m d lam : ℕ) (hm : 2 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) (hex : ModeException m d lam) :
    IsMode (coeff m d lam) (degreeBound d) (d/3) ∧
      ∀ j, IsMode (coeff m d lam) (degreeBound d) j → j = d/3 := by
  have hmode := (mode_at_floor_of_gap_nonpos m d lam hm hd h
    (fun _ => (exception_difference_neg m d lam hex).le)).isMode
  have hnot : ¬ PlateauParameters m d lam := by
    unfold ModeException at hex
    unfold PlateauParameters
    omega
  obtain ⟨r,hr⟩ := globalStrictUnimodality m d lam hm hd h hnot
  have hu := hr.unique_mode
  have he := hu.2 (d/3) hmode
  subst r
  exact ⟨hmode,hu.2⟩

end SparsePaving
