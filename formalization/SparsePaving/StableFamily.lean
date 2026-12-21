import SparsePaving.CircuitHyperplanes
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Loop

/-! Realization of a separated family by its complementary family of bases. -/

namespace SparsePaving
open Finset

variable {α : Type*} [DecidableEq α] {E : Finset α} {r : ℕ}
  {S : Finset (Finset α)}

/-- If all extensions of an (r−1)-set with an element of D were forbidden,
there could be only one such extension, necessarily D itself. -/
theorem separated_extension (h : SeparatedFamily E r S) {J D : Finset α}
    (hJ : J.card + 1 = r) (hD : r ≤ D.card) (hgood : D ∉ S) :
    ∃ x ∈ D, x ∉ J ∧ insert x J ∉ S := by
  by_contra! hall
  obtain ⟨x, hx, hxJ⟩ := exists_mem_notMem_of_card_lt_card (show J.card < D.card by omega)
  have hsub : D ⊆ insert x J := by
    intro y hy
    by_contra hy'
    have hyJ : y ∉ J := fun hyJ => hy' (mem_insert_of_mem hyJ)
    have hne : insert y J ≠ insert x J :=
      fun he => hy' (he ▸ mem_insert_self y J)
    have hsep := h.2 _ (hall y hy hyJ) _ (hall x hx hxJ) hne
    have hsing : insert y J \ insert x J ⊆ ({y} : Finset α) := by
      intro z hz
      obtain ⟨hz, hz'⟩ := mem_sdiff.mp hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_singleton_self _
      · exact (hz' (mem_insert_of_mem hz)).elim
    have := hsep.trans (card_le_card hsing)
    simp at this
  have he := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hxJ, hJ]; exact hD)
  exact hgood (he.symm ▸ hall x hx hxJ)

/-- Every smaller subset extends to an allowed r-set. -/
theorem separated_exists_base_superset (h : SeparatedFamily E r S) (hn : r < E.card)
    {I : Finset α} (hI : I ⊆ E) (hi : I.card < r) :
    ∃ B ∈ E.powersetCard r \ S, I ⊆ B := by
  obtain ⟨J, hIJ, hJE, hJ⟩ :=
    exists_subsuperset_card_eq hI (show I.card ≤ r - 1 by omega) (by omega)
  have hgood : E ∉ S := fun hE => hn.ne (h.1 E hE).2.symm
  obtain ⟨x, hx, hxJ, hxS⟩ := separated_extension h (J := J) (by omega) hn.le hgood
  refine ⟨insert x J, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx hJE, ?_⟩, hxS⟩,
    hIJ.trans (subset_insert _ _)⟩
  rw [card_insert_of_notMem hxJ]
  omega

/-- Basis exchange for the r-subsets outside the prescribed family. -/
theorem separated_base_exchange (h : SeparatedFamily E r S) :
    Matroid.ExchangeProperty (fun X : Set α => ∃ B ∈ E.powersetCard r \ S, (B : Set α) = X) := by
  rintro _ _ ⟨B, hB, rfl⟩ ⟨D, hD, rfl⟩ e ⟨heB, heD⟩
  obtain ⟨hBE, hBr⟩ := mem_powersetCard.mp (mem_sdiff.mp hB).1
  obtain ⟨hDE, hDr⟩ := mem_powersetCard.mp (mem_sdiff.mp hD).1
  have he : e ∈ B := heB
  have hc : (B.erase e).card + 1 = r := by
    rw [card_erase_of_mem he]
    have := card_pos.mpr ⟨e, he⟩
    omega
  obtain ⟨x, hx, hxJ, hxS⟩ := separated_extension h hc hDr.ge (mem_sdiff.mp hD).2
  have hne : x ≠ e := by rintro rfl; exact heD hx
  refine ⟨x, ⟨hx, fun hxB => hxJ (mem_erase.mpr ⟨hne, hxB⟩)⟩, insert x (B.erase e),
    mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (hDE hx) ((erase_subset e B).trans hBE),
      by rw [card_insert_of_notMem hxJ, hc]⟩, hxS⟩, ?_⟩
  rw [coe_insert, coe_erase]

/-- The complementary family is the family of bases of a matroid on E. -/
theorem separated_exists_matroid (h : SeparatedFamily E r S) (hr : 1 ≤ r) (hn : r < E.card) :
    ∃ M : Matroid α, (E : Set α) = M.E ∧
      ∀ B : Finset α, M.IsBase (B : Set α) ↔ B ∈ E.powersetCard r \ S := by
  obtain ⟨B, hB, _⟩ := separated_exists_base_superset h hn (empty_subset E) (by simpa)
  let M := Matroid.ofIsBaseOfFinite (finite_toSet E)
    (fun X : Set α => ∃ D ∈ E.powersetCard r \ S, (D : Set α) = X)
    ⟨B, B, hB, rfl⟩ (separated_base_exchange h)
    (by
      rintro _ ⟨D, hD, rfl⟩
      exact coe_subset.mpr (mem_powersetCard.mp (mem_sdiff.mp hD).1).1)
  refine ⟨M, rfl, fun D => ⟨?_, fun hD => ⟨D, hD, rfl⟩⟩⟩
  rintro ⟨F, hF, he⟩
  rwa [← coe_inj.mp he]

variable {M : Matroid α}

/-- The same description of bases holds in the dual, with the blocks complemented. -/
theorem separated_dual_bases (h : SeparatedFamily E r S) (hn : r < E.card)
    (hE : (E : Set α) = M.E)
    (hb : ∀ B : Finset α, M.IsBase (B : Set α) ↔ B ∈ E.powersetCard r \ S) :
    ∀ B : Finset α, M✶.IsBase (B : Set α) ↔
      B ∈ E.powersetCard (E.card - r) \ S.image (fun H => E \ H) := by
  intro B
  rw [Matroid.dual_isBase_iff', ← hE, ← coe_sdiff, hb, coe_subset]
  by_cases hB : B ⊆ E
  · have he : B ∈ S.image (fun H => E \ H) ↔ E \ B ∈ S := by
      constructor
      · intro hx
        obtain ⟨H, hH, rfl⟩ := mem_image.mp hx
        rwa [Finset.sdiff_sdiff_eq_self (h.1 H hH).1]
      · intro hx
        exact mem_image.mpr ⟨E \ B, hx, Finset.sdiff_sdiff_eq_self hB⟩
    have hc := card_le_card hB
    have heq : E.card - B.card = r ↔ B.card = E.card - r := by omega
    simp only [mem_sdiff, mem_powersetCard, card_sdiff_of_subset hB, heq, he,
      sdiff_subset, hB, true_and, and_true]
  · simp [mem_sdiff, mem_powersetCard, hB]

/-- The base description implies paving, and every forbidden block is a circuit. -/
theorem separated_matroid_properties (h : SeparatedFamily E r S) (hr : 1 ≤ r)
    (hn : r < E.card) (hE : (E : Set α) = M.E)
    (hb : ∀ B : Finset α, M.IsBase (B : Set α) ↔ B ∈ E.powersetCard r \ S) :
    M.eRank = r ∧ (∀ C, M.IsCircuit C → M.eRank ≤ C.encard) ∧
    (∀ H ∈ S, M.IsCircuit (H : Set α)) ∧ (2 ≤ r → M.Loopless) := by
  have hsmall (I : Finset α) (hI : I ⊆ E) (hi : I.card < r) : M.Indep (I : Set α) := by
    obtain ⟨B, hB, hIB⟩ := separated_exists_base_superset h hn hI hi
    exact ((hb B).mpr hB).indep.subset (coe_subset.mpr hIB)
  have hrank : M.eRank = r := by
    obtain ⟨B, hB, _⟩ := separated_exists_base_superset h hn (empty_subset E) (by simpa)
    rw [← ((hb B).mpr hB).encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard,
      (mem_powersetCard.mp (mem_sdiff.mp hB).1).2]
  refine ⟨hrank, ?_, ?_, ?_⟩
  · intro C hC
    have hCE : C ⊆ (E : Set α) := by rw [hE]; exact hC.subset_ground
    obtain ⟨I, rfl⟩ : ∃ I : Finset α, (I : Set α) = C :=
      ⟨_, ((finite_toSet E).subset hCE).coe_toFinset⟩
    rw [hrank, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (le_of_not_gt fun hi => hC.not_indep (hsmall I (coe_subset.mp hCE) hi) :
      r ≤ I.card)
  · intro H hH
    obtain ⟨hHE, hHr⟩ := h.1 H hH
    refine Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨⟨?_,
      by rw [← hE]; exact coe_subset.mpr hHE⟩, ?_⟩
    · intro hi
      have hbase := hi.isBase_of_eRk_ge (finite_toSet H) (by
        rw [hrank, hi.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hHr])
      exact (mem_sdiff.mp ((hb H).mp hbase)).2 hH
    · intro e he
      rw [← coe_erase]
      apply hsmall _ ((erase_subset e H).trans hHE)
      rw [card_erase_of_mem he, hHr]
      omega
  · intro hr'
    apply Matroid.loopless_iff_forall_isNonloop.mpr
    rw [← hE]
    intro e he
    have hi := hsmall {e} (singleton_subset_iff.mpr he) (by simpa)
    exact hi.isNonloop_of_mem (mem_singleton_self _)

/-- The stable family construction of the manuscript. Both paving conditions are
stated directly in terms of the cardinalities of circuits. -/
theorem stable_family_construction (E : Finset α) (r : ℕ) (S : Finset (Finset α))
    (hr : 1 ≤ r) (hn : r < E.card) (h : SeparatedFamily E r S) :
    ∃ M : Matroid α, (E : Set α) = M.E ∧ M.eRank = r ∧ allCircuitHyperplanes M E = S ∧
      (2 ≤ r → M.Loopless) ∧
      (∀ C, M.IsCircuit C → M.eRank ≤ C.encard) ∧
      (∀ C, M✶.IsCircuit C → M✶.eRank ≤ C.encard) ∧
      (∀ B : Finset α, M.IsBase (B : Set α) ↔ B ∈ E.powersetCard r \ S) := by
  obtain ⟨M, hE, hb⟩ := separated_exists_matroid h hr hn
  obtain ⟨hrank, hp, hcir, hloop⟩ := separated_matroid_properties h hr hn hE hb
  have hd := separated_complements E (E.card - r) r S (by omega) h
  obtain ⟨_, hdp, hdcir, _⟩ := separated_matroid_properties hd (by omega) (by omega)
    (M := M✶) hE (separated_dual_bases h hn hE hb)
  refine ⟨M, hE, hrank, ?_, hloop, hp, hdp, hb⟩
  rw [allCircuitHyperplanes_eq M E r hrank]
  classical
  ext H
  rw [circuitHyperplanes, mem_filter]
  constructor
  · rintro ⟨hH, hc, _⟩
    by_contra hx
    exact hc.not_indep ((hb H).mpr (mem_sdiff.mpr ⟨hH, hx⟩)).indep
  · intro hH
    refine ⟨mem_powersetCard.mpr (h.1 H hH), hcir H hH, ?_⟩
    rw [Matroid.isCocircuit_def, ← hE, ← coe_sdiff]
    exact hdcir _ (mem_image_of_mem _ hH)

end SparsePaving
