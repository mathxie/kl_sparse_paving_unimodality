import SparsePaving.MatroidBound
import Mathlib.Combinatorics.Matroid.Rank.ENat

namespace SparsePaving
open Set
variable {α : Type*} [DecidableEq α]

theorem circuitHyperplane_has_base (M : Matroid α) (C : Set α)
    (hC : M.IsCircuit C) (hK : M.IsCocircuit (M.E \ C)) :
    ∃ e ∈ M.E, e ∉ C ∧ ∃ c ∈ C, M.IsBase (insert e (C \ {c})) := by
  have hCE := hC.subset_ground
  have hmin := Matroid.isCocircuit_iff_minimal_compl_nonspanning.mp hK
  rw [minimal_iff_forall_ssubset] at hmin
  have hn : ¬ M.Spanning C := by
    simpa only [Set.sdiff_sdiff_cancel_left hCE] using hmin.1
  have hnsub : ¬ M.E ⊆ M.closure C := by
    intro hsub
    exact hn ((Matroid.spanning_iff_ground_subset_closure hCE).mpr hsub)
  obtain ⟨e,heE,hecl⟩ := Set.not_subset.mp hnsub
  have heC : e ∉ C := fun he => hecl (M.subset_closure C hCE he)
  have hss : (M.E \ C) \ {e} ⊂ M.E \ C := Set.sdiff_singleton_ssubset.mpr ⟨heE,heC⟩
  have hs : M.Spanning (M.E \ ((M.E \ C) \ {e})) := by
    have hh := hmin.2 hss
    exact not_not.mp hh
  have hsets : M.E \ ((M.E \ C) \ {e}) = insert e C := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · tauto
    · rintro (rfl | hx)
      · tauto
      · exact ⟨hCE hx, by tauto⟩
  rw [hsets] at hs
  obtain ⟨c,hc⟩ := hC.nonempty
  have hb := (hC.sdiff_singleton_isBasis hc).insert_isBasis_insert_of_notMem_closure
    (e := e) (by rwa [hC.closure_sdiff_singleton_eq c]) heE
  exact ⟨e,heE,heC,c,hc,hb.isBase_of_spanning hs⟩

theorem circuitHyperplane_card (M : Matroid α) (H : Finset α) (d : ℕ)
    (hrank : M.eRank = d) (hC : M.IsCircuit (H : Set α))
    (hK : M.IsCocircuit (M.E \ (H : Set α))) : H.card = d := by
  obtain ⟨e,_,heH,c,hc,hB⟩ := circuitHyperplane_has_base M H hC hK
  have he : e ∉ H.erase c := by
    intro he
    exact heH (Finset.mem_of_mem_erase he)
  have hB' : M.IsBase ((insert e (H.erase c) : Finset α) : Set α) := by
    simpa only [Finset.coe_insert, Finset.coe_erase] using hB
  have hbcard := hB'.encard_eq_eRank.trans hrank
  have hcard : (insert e (H.erase c)).card = H.card := by
    rw [Finset.card_insert_of_notMem he, Finset.card_erase_of_mem hc]
    have hpos : 0 < H.card := Finset.card_pos.mpr ⟨c,hc⟩
    omega
  simpa only [Finset.coe_sort_coe, Set.encard_coe_eq_coe_finsetCard, hcard, Nat.cast_inj] using hbcard

/-- All circuit-hyperplanes, without a size restriction in the defining filter. -/
noncomputable def allCircuitHyperplanes (M : Matroid α) (E : Finset α) : Finset (Finset α) := by
  classical
  exact E.powerset.filter (fun H => M.IsCircuit (H : Set α) ∧ M.IsCocircuit (M.E \ (H : Set α)))

theorem allCircuitHyperplanes_eq (M : Matroid α) (E : Finset α) (d : ℕ)
    (hrank : M.eRank = d) : allCircuitHyperplanes M E = circuitHyperplanes M E d := by
  classical
  ext H
  simp only [allCircuitHyperplanes, circuitHyperplanes, Finset.mem_filter,
    Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hsub,hC,hK⟩
    exact ⟨⟨hsub,circuitHyperplane_card M H d hrank hC hK⟩,hC,hK⟩
  · tauto

theorem allCircuitHyperplanes_admissible (M : Matroid α) (E : Finset α) (m d : ℕ)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hrank : M.eRank = d)
    (hE : (E : Set α) = M.E) (hn : E.card = m+d) :
    Admissible m d (allCircuitHyperplanes M E).card := by
  rw [allCircuitHyperplanes_eq M E d hrank]
  exact circuitHyperplanes_admissible M E m d hm hd hE hn

end SparsePaving
