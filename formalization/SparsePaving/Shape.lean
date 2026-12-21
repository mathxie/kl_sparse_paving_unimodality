import SparsePaving.Basic

/-! The order theoretic conclusion of Section 3. No coefficient sign is assumed
as a global axiom: each hypothesis is visible in the statement using it. -/

namespace SparsePaving

def UnimodalAt (c : ℕ → ℚ) (s r : ℕ) : Prop :=
  r ≤ s ∧ (∀ i, i < r → c i ≤ c (i + 1)) ∧
    (∀ i, r ≤ i → i < s → c (i + 1) ≤ c i)

def Unimodal (c : ℕ → ℚ) (s : ℕ) : Prop := ∃ r, UnimodalAt c s r

def StrictUnimodalAt (c : ℕ → ℚ) (s r : ℕ) : Prop :=
  r ≤ s ∧ (∀ i, i < r → c i < c (i + 1)) ∧
    (∀ i, r ≤ i → i < s → c (i + 1) < c i)

def IsMode (c : ℕ → ℚ) (s r : ℕ) : Prop := r ≤ s ∧ ∀ j, j ≤ s → c j ≤ c r

theorem UnimodalAt.isMode {c : ℕ → ℚ} {s r : ℕ} (h : UnimodalAt c s r) :
    IsMode c s r := by
  refine ⟨h.1, ?_⟩
  intro j hj
  by_cases hjr : j ≤ r
  · have inc : ∀ k, k ≤ r → ∀ j, j ≤ k → c j ≤ c k := by
      intro k
      induction k with
      | zero =>
        intro _ j hj
        have : j = 0 := by omega
        subst j
        exact le_rfl
      | succ k ih =>
        intro hk j hj
        by_cases hjk : j ≤ k
        · exact (ih (by omega) j hjk).trans (h.2.1 k (by omega))
        · have : j = k + 1 := by omega
          subst j
          exact le_rfl
    exact inc r le_rfl j hjr
  · have dec : ∀ k, r ≤ k → k ≤ s → c k ≤ c r := by
      intro k
      induction k with
      | zero =>
        intro hk _
        have : r = 0 := by omega
        subst r
        exact le_rfl
      | succ k ih =>
        intro hk hs
        by_cases hrk : r ≤ k
        · exact (h.2.2 k hrk (by omega)).trans (ih hrk (by omega))
        · have : r = k + 1 := by omega
          subst r
          exact le_rfl
    exact dec j (by omega) hj

theorem StrictUnimodalAt.unimodalAt {c : ℕ → ℚ} {s r : ℕ}
    (h : StrictUnimodalAt c s r) : UnimodalAt c s r :=
  ⟨h.1, fun i hi => (h.2.1 i hi).le, fun i hi hs => (h.2.2 i hi hs).le⟩

/-- A single unspecified adjacent difference cannot obstruct unimodality. -/
theorem unimodal_of_one_gap {c : ℕ → ℚ} {s q : ℕ} (hq : q < s)
    (hinc : ∀ i, i < q → c i < c (i + 1))
    (hdec : ∀ i, q < i → i < s → c (i + 1) < c i) :
    UnimodalAt c s q ∨ UnimodalAt c s (q + 1) := by
  by_cases hmid : c (q + 1) ≤ c q
  · left
    refine ⟨by omega, fun i hi => (hinc i hi).le, ?_⟩
    intro i hi his
    by_cases heq : i = q
    · simpa [heq] using hmid
    · exact (hdec i (by omega) his).le
  · right
    refine ⟨by omega, ?_, fun i hi his => (hdec i (by omega) his).le⟩
    intro i hi
    by_cases heq : i = q
    · simpa [heq] using (le_of_not_ge hmid)
    · exact (hinc i (by omega)).le

/-- The literal two ranges in Theorem `thm:first-difference-sign`.
Natural subtraction is used only with the explicit hypothesis `5 ≤ d`. -/
def FirstDifferenceSigns (c : ℕ → ℚ) (d : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ (d - 3) / 3 → 0 < deltaI c i) ∧
  (∀ i, (d + 1) / 3 ≤ i → i < degreeBound d → deltaI c i < 0)

theorem unimodal_of_firstDifferenceSigns {c : ℕ → ℚ} {d : ℕ}
    (hd : 5 ≤ d) (hfirst : c 0 < c 1) (h : FirstDifferenceSigns c d) :
    Unimodal c (degreeBound d) := by
  have hinc : ∀ i, i < d / 3 → c i < c (i + 1) := by
    intro i hi
    by_cases hi0 : i = 0
    · simpa [hi0] using hfirst
    · have hpos := h.1 i (by omega) (by omega)
      simpa [deltaI, sub_pos] using hpos
  by_cases hmod : d % 3 = 2
  · have hq : d / 3 < degreeBound d := by unfold degreeBound; omega
    have hdec : ∀ i, d / 3 < i → i < degreeBound d → c (i + 1) < c i := by
      intro i hi his
      have hneg := h.2 i (by omega) his
      simpa [deltaI, sub_neg] using hneg
    rcases unimodal_of_one_gap hq hinc hdec with hq | hq
    · exact ⟨d / 3, hq⟩
    · exact ⟨d / 3 + 1, hq⟩
  · refine ⟨d / 3, ?_, fun i hi => (hinc i hi).le, ?_⟩
    · unfold degreeBound; omega
    · intro i hi his
      have hneg := h.2 i (by omega) his
      exact (show c (i + 1) < c i by simpa [deltaI, sub_neg] using hneg).le

end SparsePaving
