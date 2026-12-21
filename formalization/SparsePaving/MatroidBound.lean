import SparsePaving.PackingBound
import Mathlib.Combinatorics.Matroid.Circuit

/-! The counting bound for actual circuit-hyperplanes of a Mathlib matroid. -/
namespace SparsePaving

variable {α : Type*} [DecidableEq α]

/-- Circuit-hyperplanes with the specified size, on a finite ground set.
The complement of a hyperplane is a cocircuit. -/
noncomputable def circuitHyperplanes (M : Matroid α) (E : Finset α) (d : ℕ) :
    Finset (Finset α) := by
  classical
  exact (E.powersetCard d).filter (fun H => M.IsCircuit (H : Set α) ∧
    M.IsCocircuit (M.E \ (H : Set α)))

theorem circuitHyperplanes_separated (M : Matroid α) (E : Finset α) (d : ℕ)
    (hE : (E : Set α) = M.E) : SeparatedFamily E d (circuitHyperplanes M E d) := by
  classical
  have hmem (H : Finset α) (hH : H ∈ circuitHyperplanes M E d) :
      H ⊆ E ∧ H.card = d ∧ M.IsCircuit (H : Set α) ∧ M.IsCocircuit (M.E \ (H : Set α)) := by
    obtain ⟨hcard,hcir,hcoc⟩ := Finset.mem_filter.mp hH
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hcard
    exact ⟨hsub,hcard,hcir,hcoc⟩
  constructor
  · intro H hH
    exact ⟨(hmem H hH).1,(hmem H hH).2.1⟩
  · intro H hH J hJ hne
    have hH' := hmem H hH
    have hJ' := hmem J hJ
    have hnon : (H \ J).Nonempty := by
      by_contra hempty
      have hsub : H ⊆ J := by
        intro e he
        by_contra heJ
        exact hempty ⟨e, Finset.mem_sdiff.mpr ⟨he,heJ⟩⟩
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hpos := Finset.card_pos.mpr hnon
    by_contra hsmall
    have hone : (H \ J).card = 1 := by omega
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp hone
    have hset : (H : Set α) ∩ (M.E \ (J : Set α)) = ((H \ J : Finset α) : Set α) := by
      rw [← hE]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff]
      have hsub := hH'.1
      constructor
      · tauto
      · intro hx
        exact ⟨hx.1,hsub hx.1,hx.2⟩
    have heq : (H : Set α) ∩ (M.E \ (J : Set α)) = {e} := by
      rw [hset,he]
      simp only [Finset.coe_singleton]
    exact hH'.2.2.1.inter_isCocircuit_ne_singleton hJ'.2.2.2 heq

theorem circuitHyperplanes_admissible (M : Matroid α) (E : Finset α) (m d : ℕ)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hE : (E : Set α) = M.E) (hn : E.card = m+d) :
    Admissible m d (circuitHyperplanes M E d).card :=
  separated_admissible E m d _ hm hd hn (circuitHyperplanes_separated M E d hE)

end SparsePaving
