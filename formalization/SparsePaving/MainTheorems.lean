import SparsePaving.Nondegeneracy

/-! The manuscript's numerical conclusions, including polynomial degrees.
The final application to a matroid explicitly retains the cited coefficient
formula as a hypothesis. No identification with the abstract KL recursion is assumed. -/
namespace SparsePaving

theorem StrictUnimodalAt.ne_adjacent {c : ℕ → ℚ} {s r : ℕ}
    (h : StrictUnimodalAt c s r) (i : ℕ) (hi : i < s) : c i ≠ c (i+1) := by
  by_cases hir : i < r
  · exact ne_of_lt (h.2.1 i hir)
  · exact ne_of_gt (h.2.2 i (by omega) hi)

theorem strictUnimodality_iff (m d lam : ℕ) (hm : 1 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) :
    StrictlyUnimodal (coeff m d lam) (degreeBound d) ↔ ¬ PlateauParameters m d lam := by
  constructor
  · rintro ⟨r,hr⟩ ⟨rfl,he⟩
    have hn := hr.ne_adjacent 1 (by decide)
    apply hn
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [coeff_rankFive_one,coeff_rankFive_two]
  · exact strictUnimodality_all_coranks m d lam hm hd h

theorem coefficientPolynomial_strictAt {m d : ℕ} {lam : ℚ} {r : ℕ}
    (h : StrictUnimodalAt (coeff m d lam) (degreeBound d) r) :
    StrictUnimodalAt (coefficientPolynomial m d lam).coeff
      (coefficientPolynomial m d lam).natDegree r := by
  have hr := h.1
  have hb := coefficientPolynomial_degree_le m d lam
  have hp : 0 < coeff m d lam r := by
    have hh := h.unimodalAt.isMode.2 0 (by omega)
    rw [coeff_zero] at hh
    linarith
  have hrc : (coefficientPolynomial m d lam).coeff r ≠ 0 := by
    rw [coefficientPolynomial_coeff m d lam r hr]
    exact ne_of_gt hp
  refine ⟨Polynomial.le_natDegree_of_ne_zero hrc,?_,?_⟩
  · intro i hi
    rw [coefficientPolynomial_coeff m d lam i (by omega),coefficientPolynomial_coeff m d lam (i+1) (by omega)]
    exact h.2.1 i hi
  · intro i hi his
    rw [coefficientPolynomial_coeff m d lam i (by omega),coefficientPolynomial_coeff m d lam (i+1) (by omega)]
    exact h.2.2 i hi (by omega)

theorem coefficientPolynomial_strict (m d lam : ℕ) (hm : 1 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) (hex : ¬ PlateauParameters m d lam) :
    StrictlyUnimodal (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree := by
  obtain ⟨r,hr⟩ := strictUnimodality_all_coranks m d lam hm hd h hex
  exact ⟨r,coefficientPolynomial_strictAt hr⟩

theorem coefficientPolynomial_strict_iff (m d lam : ℕ) (hm : 1 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) :
    StrictlyUnimodal (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree ↔
      ¬ PlateauParameters m d lam := by
  constructor
  · rintro ⟨r,hr⟩ ⟨rfl,he⟩
    have hm2 : 2 ≤ m := by rcases he with ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩ <;> omega
    have hb := coefficientPolynomial_nondegenerate m 5 lam hm2 (by omega) h
    have hn := hr.ne_adjacent 1 (by rw [hb]; decide)
    rw [coefficientPolynomial_coeff m 5 lam 1 (by decide),
      coefficientPolynomial_coeff m 5 lam 2 (by decide)] at hn
    apply hn
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [coeff_rankFive_one,coeff_rankFive_two]
  · exact coefficientPolynomial_strict m d lam hm hd h

theorem coefficientPolynomial_unimodal_all_coranks (m d lam : ℕ) (hm : 1 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) :
    Unimodal (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree := by
  by_cases hm1 : m = 1
  · subst m
    exact ⟨(d-lam)/3,(coefficientPolynomial_strictAt
      (corank_one_sparse_strict d lam (by omega) h)).unimodalAt⟩
  · rw [coefficientPolynomial_nondegenerate m d lam (by omega) hd h]
    exact coefficientPolynomial_unimodal m d lam (by omega) hd h

theorem corank_one_polynomial_unique_mode (d lam : ℕ) (hd : 1 ≤ d) (h : Admissible 1 d lam) :
    IsMode (coefficientPolynomial 1 d lam).coeff (coefficientPolynomial 1 d lam).natDegree ((d-lam)/3) ∧
      ∀ j, IsMode (coefficientPolynomial 1 d lam).coeff (coefficientPolynomial 1 d lam).natDegree j → j=(d-lam)/3 :=
  (coefficientPolynomial_strictAt (corank_one_sparse_strict d lam hd h)).unique_mode

theorem coefficientPolynomial_mode (m d lam : ℕ) (hm : 2 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) (hex : ¬ ModeException m d lam) :
    IsMode (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree (predictedMode m d) := by
  rw [coefficientPolynomial_nondegenerate m d lam hm hd h]
  have hh := predicted_mode m d lam hm hd h hex
  have hr := hh.1
  refine ⟨hr,?_⟩
  intro j hj
  rw [coefficientPolynomial_coeff m d lam j hj,coefficientPolynomial_coeff m d lam _ hr]
  exact hh.2 j hj

theorem coefficientPolynomial_exception_unique_mode (m d lam : ℕ) (hm : 2 ≤ m) (hd : 5 ≤ d)
    (h : Admissible m d lam) (hex : ModeException m d lam) :
    IsMode (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree (d/3) ∧
      ∀ j, IsMode (coefficientPolynomial m d lam).coeff (coefficientPolynomial m d lam).natDegree j → j=d/3 := by
  rw [coefficientPolynomial_nondegenerate m d lam hm hd h]
  have hh := exception_unique_mode m d lam hm hd h hex
  have hr := hh.1.1
  refine ⟨⟨hr,?_⟩,?_⟩
  · intro j hj
    rw [coefficientPolynomial_coeff m d lam j hj,coefficientPolynomial_coeff m d lam _ hr]
    exact hh.1.2 j hj
  · intro j hj
    have hjb := hj.1
    apply hh.2 j
    refine ⟨hjb,?_⟩
    intro k hk
    have hk' := hj.2 k hk
    rwa [coefficientPolynomial_coeff m d lam k hk,coefficientPolynomial_coeff m d lam j hjb] at hk'

/-- A single transparent interface for applying the numerical theorems to an
actual matroid and a polynomial whose published formula has been supplied. -/
theorem matroid_strict_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hm : 1 ≤ m) (hd : 5 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m+d)
    (hformula : P = coefficientPolynomial m d (allCircuitHyperplanes M E).card)
    (hex : ¬ PlateauParameters m d (allCircuitHyperplanes M E).card) :
    StrictlyUnimodal P.coeff P.natDegree := by
  rw [hformula]
  exact coefficientPolynomial_strict m d _ hm hd
    (allCircuitHyperplanes_admissible M E m d hm (by omega) hrank hE hn) hex

theorem matroid_nondegeneracy_of_formula {α : Type*} [DecidableEq α]
    (M : Matroid α) (E : Finset α) (m d : ℕ) (P : Polynomial ℚ)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m+d)
    (hformula : P = coefficientPolynomial m d (allCircuitHyperplanes M E).card) :
    P.natDegree < degreeBound d ↔ DegenerateParameters m d (allCircuitHyperplanes M E).card := by
  rw [hformula]
  exact nondegeneracy_classification m d _ hm hd
    (allCircuitHyperplanes_admissible M E m d hm hd hrank hE hn)

end SparsePaving
