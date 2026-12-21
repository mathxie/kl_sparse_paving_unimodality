import SparsePaving.GlobalUnimodality
import SparsePaving.CriticalPositive
import SparsePaving.CriticalNegative
import SparsePaving.FixedRanks
import SparsePaving.RankFiveModes

namespace SparsePaving
set_option maxHeartbeats 4000000

def StrictlyUnimodal (c : ℕ → ℚ) (s : ℕ) : Prop := ∃ r, StrictUnimodalAt c s r

def PlateauParameters (m d lam : ℕ) : Prop :=
  d = 5 ∧ ((m = 4 ∧ lam = 3) ∨ (m = 5 ∧ lam = 25) ∨ (m = 6 ∧ lam = 66))

theorem strict_of_firstDifferenceSigns {c : ℕ → ℚ} {d : ℕ} (hd : 5 ≤ d)
    (hfirst : c 0 < c 1) (h : FirstDifferenceSigns c d)
    (hgap : d % 3 = 2 → deltaI c (d/3) ≠ 0) : StrictlyUnimodal c (degreeBound d) := by
  have hinc : ∀ i, i < d/3 → c i < c (i+1) := by
    intro i hi
    by_cases hi0 : i = 0
    · simpa [hi0] using hfirst
    · have hp := h.1 i (by omega) (by omega)
      simpa only [deltaI, sub_pos] using hp
  by_cases hmod : d % 3 = 2
  · have hneq : c (d/3+1) ≠ c (d/3) := by
      simpa only [deltaI, sub_ne_zero] using hgap hmod
    rcases lt_or_gt_of_ne hneq with hmid | hmid
    · refine ⟨d/3,?_,hinc,?_⟩
      · unfold degreeBound
        omega
      · intro i hi his
        by_cases he : i = d/3
        · simpa [he] using hmid
        · have hn := h.2 i (by omega) his
          simpa only [deltaI, sub_neg] using hn
    · refine ⟨d/3+1,?_,?_,?_⟩
      · unfold degreeBound
        omega
      · intro i hi
        by_cases he : i = d/3
        · simpa [he] using hmid
        · exact hinc i (by omega)
      · intro i hi his
        have hn := h.2 i (by omega) his
        simpa only [deltaI, sub_neg] using hn
  · refine ⟨d/3,?_,hinc,?_⟩
    · unfold degreeBound
      omega
    · intro i hi his
      have hn := h.2 i (by omega) his
      simpa only [deltaI, sub_neg] using hn

theorem critical_difference_58 (lam : ℚ) :
    deltaI (coeff 5 8 lam) 2 = 494-6*lam := by
  norm_num [deltaI, coeff, uniformCoeff, Finset.sum_range_succ, Nat.choose]
  ring

theorem critical_difference_611 (lam : ℚ) :
    deltaI (coeff 6 11 lam) 3 = 51680-55*lam := by
  norm_num [deltaI, coeff, uniformCoeff, Finset.sum_range_succ, Nat.choose]
  ring

theorem critical_positive_small_ranks (m q : ℕ) (lam : ℚ)
    (hq : 2 ≤ q) (hq4 : q ≤ 4)
    (hm : (q = 2 → 6 ≤ m) ∧ (q = 3 → 7 ≤ m) ∧ (q = 4 → 7 ≤ m))
    (h : Admissible m (3*q+2) lam) : 0 < deltaI (coeff m (3*q+2) lam) q := by
  exact critical_coefficient_difference_pos m q lam hq (by omega) (by omega) h

theorem critical_difference_ne_zero (m q lam : ℕ)
    (hm : 2 ≤ m) (hq : 2 ≤ q) (h : Admissible m (3*q+2) lam) :
    deltaI (coeff m (3*q+2) lam) q ≠ 0 := by
  by_cases hlow : m ≤ q+2
  · exact ne_of_lt (critical_coefficient_difference_neg m q lam hm (by omega) hlow (by positivity))
  by_cases h58 : m = 5 ∧ q = 2
  · obtain ⟨rfl,rfl⟩ := h58
    rw [critical_difference_58]
    intro he
    have he' : (494 : ℕ) = 6*lam := by exact_mod_cast (show (494 : ℚ) = 6*lam by linarith)
    omega
  by_cases h611 : m = 6 ∧ q = 3
  · obtain ⟨rfl,rfl⟩ := h611
    rw [critical_difference_611]
    intro he
    have he' : (51680 : ℕ) = 55*lam := by exact_mod_cast (show (51680 : ℚ) = 55*lam by linarith)
    omega
  exact ne_of_gt (critical_coefficient_difference_pos m q lam hq (by omega) (by omega) h)

/-- All ranks and coranks in the main theorem; λ is an integer count. -/
theorem globalStrictUnimodality (m d lam : ℕ) (hm : 2 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) (hex : ¬ PlateauParameters m d lam) :
    StrictlyUnimodal (coeff m d lam) (degreeBound d) := by
  apply strict_of_firstDifferenceSigns hd
    (by simpa only [coeff_zero] using firstCoeff_gt_one hm hd h)
    (globalFirstDifferenceSigns m d lam hm hd h)
  intro hmod
  by_cases hd5 : d = 5
  · subst d
    have hne : coeff m 5 lam 1 ≠ coeff m 5 lam 2 := by
      intro he
      have he' := (rankFive_plateau_iff hm h).mp he
      apply hex
      refine ⟨rfl,?_⟩
      rcases he' with ⟨hm4,hl⟩ | ⟨hm5,hl⟩ | ⟨hm6,hl⟩
      · exact Or.inl ⟨hm4,by exact_mod_cast hl⟩
      · exact Or.inr (Or.inl ⟨hm5,by exact_mod_cast hl⟩)
      · exact Or.inr (Or.inr ⟨hm6,by exact_mod_cast hl⟩)
    change coeff m 5 lam 2 - coeff m 5 lam 1 ≠ 0
    exact sub_ne_zero.mpr hne.symm
  · have hq : 2 ≤ d/3 := by omega
    have he : d = 3*(d/3)+2 := by omega
    have hh := critical_difference_ne_zero m (d/3) lam hm hq (by simpa only [← he] using h)
    simpa only [← he] using hh

end SparsePaving
