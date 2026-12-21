import SparsePaving.PaperTheorems

/-! Strict unimodality in Theorem 1.1, including ranks below five.
The constant polynomial has a single coefficient.  In ranks three and
four, a plateau occurs exactly when the coefficient of X is one. -/

namespace SparsePaving

/-- The two exceptions of rank three. -/
def RankThreePlateau (m d lam : ℕ) : Prop :=
  d = 3 ∧ ((m = 2 ∧ lam = 2) ∨ (m = 3 ∧ lam = 4))

/-- All five triples excluded in Theorem 1.1. -/
def AllPlateauParameters (m d lam : ℕ) : Prop :=
  RankThreePlateau m d lam ∨ PlateauParameters m d lam

theorem rankThree_one_iff (m lam : ℕ) (hm : 2 ≤ m) (h : Admissible m 3 lam) :
    coeff m 3 lam 1 = 1 ↔ RankThreePlateau m 3 lam := by
  rw [coeff_rankThree]
  constructor
  · intro he
    by_cases hm5 : 5 ≤ m
    · have hb := rankThree_bound m lam h
      have hmq : (5 : ℚ) ≤ m := by exact_mod_cast hm5
      have hp : 0 ≤ ((m:ℚ)-5)*(m+4) := mul_nonneg (by linarith) (by positivity)
      exfalso
      nlinarith
    refine ⟨rfl, ?_⟩
    interval_cases m
    · left
      refine ⟨rfl, ?_⟩
      exact_mod_cast (show (lam:ℚ) = 2 by norm_num at he; linarith)
    · right
      refine ⟨rfl, ?_⟩
      exact_mod_cast (show (lam:ℚ) = 4 by norm_num at he; linarith)
    · have ho : 2*lam = 13 := by
        exact_mod_cast (show (2:ℚ)*lam = 13 by norm_num at he; linarith)
      omega
  · rintro ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> norm_num

theorem rankFour_gt_one (m : ℕ) (lam : ℚ) (hm : 2 ≤ m) (h : Admissible m 4 lam) :
    1 < coeff m 4 lam 1 := by
  by_cases hm3 : 3 ≤ m
  · have hmq : (3:ℚ) ≤ m := by exact_mod_cast hm3
    have hf : 6 ≤ (m:ℚ)^2+5*m-18 := by nlinarith [sq_nonneg ((m:ℚ)-3)]
    have hp := mul_le_mul (show (7:ℚ) ≤ m+4 by linarith) hf (by norm_num) (by positivity)
    exact lt_of_lt_of_le (by linarith) (rankFour_lower_bound m lam h)
  · have hm2 : m = 2 := by omega
    subst m
    norm_num [Admissible, Nat.choose] at h
    norm_num [coeff_rankFour]
    linarith [h.2]

theorem strict_iff_linear (P : Polynomial ℚ) (h₀ : P.coeff 0 = 1)
    (hdeg : P.natDegree ≤ 1) :
    StrictlyUnimodal P.coeff P.natDegree ↔ P.coeff 1 ≠ 1 := by
  constructor
  · rintro ⟨r, hr⟩ he
    have hd := Polynomial.le_natDegree_of_ne_zero (show P.coeff 1 ≠ 0 by rw [he]; norm_num)
    exact (hr.ne_adjacent 0 hd) (h₀.trans he.symm)
  · intro h
    by_cases hz : P.natDegree = 0
    · exact ⟨0, by simp [StrictUnimodalAt, hz]⟩
    rcases lt_or_gt_of_ne h with hlt | hgt
    · refine ⟨0, Nat.zero_le _, by simp, ?_⟩
      intro i _ hi
      have : i = 0 := by omega
      subst i
      simpa only [h₀] using hlt
    · refine ⟨1, by omega, ?_, by intros; omega⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa only [h₀] using hgt

/-- Realize the two low-rank exceptions by taking lines of the Fano plane
that avoid two or one of its points. The rank-five cases use the Witt design. -/
theorem all_plateau_realizable {m d lam : ℕ} (h : AllPlateauParameters m d lam) :
    Realizable m d lam := by
  rcases h with ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | h
  · rw [realizable_iff_le_codeSize (by decide) (by decide), le_codeSize_iff]
    refine ⟨{{0,1,4}, {2,3,4}}, ?_, by decide⟩
    unfold SeparatedFamily
    decide +kernel
  · rw [realizable_iff_le_codeSize (by decide) (by decide), le_codeSize_iff]
    refine ⟨{{0,1,4}, {2,3,4}, {0,2,5}, {1,3,5}}, ?_, by decide⟩
    unfold SeparatedFamily
    decide +kernel
  · exact plateau_realizable h

variable {α : Type*} [DecidableEq α]
  {K : Matroid α → Polynomial ℚ} {U : ℕ → ℕ → Polynomial ℚ}
  (H : PaperInputs K U) (M : Matroid α) (E : Finset α) (m d : ℕ)
  (hl : M.Loopless) (hp : IsSparsePaving M) (hE : (E : Set α) = M.E)
  (hr : M.eRank = d) (hn : E.card = m+d)
include H hl hp hE hr hn

/-- The strictness classification of Theorem 1.1 on the actual degree,
with no restrictions on the rank or the corank. -/
theorem paper_strict_iff_all_ranks :
    StrictlyUnimodal (K M).coeff (K M).natDegree ↔
      ¬ AllPlateauParameters m d (allCircuitHyperplanes M E).card := by
  by_cases hsmall : d ≤ 2
  · have hd := H.low M d hl hr (by omega)
    have hz : (K M).natDegree = 0 := by unfold degreeBound at hd; omega
    have hstrict : StrictlyUnimodal (K M).coeff (K M).natDegree :=
      ⟨0, by simp [StrictUnimodalAt, hz]⟩
    rw [iff_of_true hstrict]
    unfold AllPlateauParameters RankThreePlateau PlateauParameters
    omega
  by_cases hm0 : m = 0
  · obtain ⟨B,hb,he⟩ := H.boolean M E d hE hr (by omega) (by omega)
    rw [he, boolean_eq_one_of_recurrence B d hb]
    have hstrict : StrictlyUnimodal (1 : Polynomial ℚ).coeff (1 : Polynomial ℚ).natDegree :=
      ⟨0, by simp [StrictUnimodalAt]⟩
    rw [iff_of_true hstrict]
    unfold AllPlateauParameters RankThreePlateau PlateauParameters
    omega
  by_cases hlarge : 5 ≤ d
  · rw [paper_strict_iff H M E m d hl hp hE hr hn (by omega) hlarge]
    simp [AllPlateauParameters, RankThreePlateau, show d ≠ 3 by omega]
  by_cases hm1 : m = 1
  · have hs := paper_corank_one H M E m d hl hp hE hr hn hm1 (by omega)
    have hstrict : StrictlyUnimodal (K M).coeff (K M).natDegree := ⟨_, hs.2⟩
    rw [iff_of_true hstrict]
    unfold AllPlateauParameters RankThreePlateau PlateauParameters
    omega
  have hd := H.low M d hl hr (by omega)
  have h := allCircuitHyperplanes_admissible M E m d (by omega) (by omega) hr hE hn
  rw [strict_iff_linear _ (H.constant M hl) (by unfold degreeBound at hd; omega),
    H.formula M E m d hl hp hE hr hn (by omega) (by omega),
    coefficientPolynomial_coeff _ _ _ _ (by unfold degreeBound; omega)]
  rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
  · rw [ne_eq, rankThree_one_iff m _ (by omega) h]
    simp [AllPlateauParameters, PlateauParameters]
  · have hg := rankFour_gt_one m _ (by omega) h
    simp [AllPlateauParameters, PlateauParameters, RankThreePlateau, ne_of_gt hg]

/-- The two exceptional parameter triples of rank three give 1 + X. -/
theorem paper_rank_three_plateau
    (h : RankThreePlateau m d (allCircuitHyperplanes M E).card) :
    K M = 1 + Polynomial.X := by
  have hm : 2 ≤ m := by unfold RankThreePlateau at h; omega
  have hd : d = 3 := h.1
  subst d
  have hdeg : (K M).natDegree ≤ 1 := H.low M 3 hl hr (by decide)
  have ha := allCircuitHyperplanes_admissible M E m 3 (by omega) (by omega) hr hE hn
  have hone : (K M).coeff 1 = 1 := by
    rw [H.formula M E m 3 hl hp hE hr hn (by omega) (by omega),
      coefficientPolynomial_coeff _ _ _ _ (by decide)]
    exact (rankThree_one_iff m _ hm ha).mpr h
  ext i
  match i with
  | 0 => simp [H.constant M hl]
  | 1 => simp [hone, Polynomial.coeff_one]
  | i + 2 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (K M).natDegree < i+2)]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- The three remaining exceptional triples give quadratics with
equal linear and quadratic coefficients. -/
theorem paper_rank_five_plateau
    (h : PlateauParameters m d (allCircuitHyperplanes M E).card) :
    (K M).natDegree = 2 ∧ (K M).coeff 1 = (K M).coeff 2 := by
  have hm : 2 ≤ m := by unfold PlateauParameters at h; omega
  have hd : d = 5 := h.1
  subst d
  have ha := allCircuitHyperplanes_admissible M E m 5 (by omega) (by omega) hr hE hn
  rw [H.formula M E m 5 hl hp hE hr hn (by omega) (by omega)]
  refine ⟨coefficientPolynomial_nondegenerate m 5 _ hm (by decide) ha, ?_⟩
  rw [coefficientPolynomial_coeff _ _ _ _ (by decide),
    coefficientPolynomial_coeff _ _ _ _ (by decide)]
  exact (rankFive_plateau_iff hm ha).mpr (by
    rcases h.2 with ⟨hm,hl⟩ | ⟨hm,hl⟩ | ⟨hm,hl⟩ <;> simp [hm,hl])

end SparsePaving
