import SparsePaving.Realizability

/-! The sharpened upper bound in Section 4. We use the nonexistence of
a Steiner system S(4,5,17) as a separate, explicit literature hypothesis.
It is not needed for the unimodality, mode or degree theorems. -/

namespace SparsePaving
open Finset

/-- The nonexistence theorem of Östergård and Pottonen. Here the points
are natural numbers and every four points must lie in exactly one block. -/
def NoSteiner4517 : Prop :=
  ¬ ∃ (E : Finset ℕ) (S : Finset (Finset ℕ)), E.card = 17 ∧
    (∀ B ∈ S, B ⊆ E ∧ B.card = 5) ∧
    ∀ F ⊆ E, F.card = 4 → ∃! B, B ∈ S ∧ F ⊆ B

variable {E : Finset ℕ} {S : Finset (Finset ℕ)}

/-- Four points determine at most one block. -/
private theorem common_four (h : SeparatedFamily E 5 S)
    {F B C : Finset ℕ} (hF : F.card = 4) (hb : B ∈ S) (hc : C ∈ S)
    (hfb : F ⊆ B) (hfc : F ⊆ C) : B = C := by
  by_contra hne
  have hsep := h.2 B hb C hc hne
  have hle := card_le_card (sdiff_subset_sdiff (Subset.refl B) hfc)
  rw [card_sdiff_of_subset hfb, (h.1 B hb).2, hF] at hle
  omega

private def through (S : Finset (Finset ℕ)) (T : Finset ℕ) :=
  S.filter (fun B => T ⊆ B)

private def coveredPoints (S : Finset (Finset ℕ)) (T : Finset ℕ) :=
  (through S T).biUnion (fun B => B \ T)

/-- The two remaining points of the blocks through a triple form disjoint pairs. -/
private theorem covered_pairs (h : SeparatedFamily E 5 S)
    {T : Finset ℕ} (ht : T.card = 3) :
    coveredPoints S T ⊆ E \ T ∧ (coveredPoints S T).card = (through S T).card * 2 := by
  constructor
  · intro x hx
    obtain ⟨B, hb, hx⟩ := mem_biUnion.mp hx
    exact sdiff_subset_sdiff (h.1 B (mem_filter.mp hb).1).1 (Subset.refl T) hx
  · have hd : Set.PairwiseDisjoint (↑(through S T) : Set (Finset ℕ)) (fun B => B \ T) := by
      intro B hb C hc hne
      apply disjoint_left.mpr
      intro x hxb hxc
      obtain ⟨hb, htb⟩ := mem_filter.mp hb
      obtain ⟨hc, htc⟩ := mem_filter.mp hc
      obtain ⟨hxb, hxt⟩ := mem_sdiff.mp hxb
      exact hne (common_four h (F := insert x T) (by rw [card_insert_of_notMem hxt, ht]) hb hc
        (insert_subset_iff.mpr ⟨hxb, htb⟩) (insert_subset_iff.mpr ⟨(mem_sdiff.mp hxc).1, htc⟩))
    unfold coveredPoints
    rw [card_biUnion hd]
    calc
      _ = ∑ _ ∈ through S T, 2 := by
        refine sum_congr rfl fun B hb => ?_
        obtain ⟨hb, htb⟩ := mem_filter.mp hb
        rw [card_sdiff_of_subset htb, (h.1 B hb).2, ht]
      _ = _ := by simp

/-- Equality in the incidence bound forces every triple to lie in six blocks. -/
private theorem six_through_each_triple (hn : E.card = 16)
    (h : SeparatedFamily E 5 S) (hc : S.card = 336) :
    ∀ T ∈ E.powersetCard 3, (through S T).card = 6 := by
  have hle : ∀ T ∈ E.powersetCard 3, (through S T).card ≤ 6 := by
    intro T ht
    obtain ⟨he, ht⟩ := mem_powersetCard.mp ht
    obtain ⟨hsub, heq⟩ := covered_pairs h ht
    have hcard := card_le_card hsub
    rw [heq, card_sdiff_of_subset he, hn, ht] at hcard
    omega
  apply (sum_eq_sum_iff_of_le hle).mp
  calc
    _ = ∑ B ∈ S, ∑ T ∈ E.powersetCard 3, if T ⊆ B then 1 else 0 := by
      simp only [through, card_filter]
      rw [sum_comm]
    _ = ∑ _ ∈ S, 10 := by
      refine sum_congr rfl fun B hb => ?_
      have heq : (E.powersetCard 3).filter (fun T => T ⊆ B) = B.powersetCard 3 := by
        ext T
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun hx => ⟨hx.2, hx.1.2⟩,
          fun hx => ⟨⟨hx.1.trans (h.1 B hb).1, hx.2⟩, hx.1⟩⟩
      rw [← card_filter, heq, card_powersetCard, (h.1 B hb).2]
      decide
    _ = _ := by
      simp only [sum_const, smul_eq_mul, hc, card_powersetCard, hn]
      decide

private def uncovered (E : Finset ℕ) (S : Finset (Finset ℕ)) :=
  (E.powersetCard 4).filter (fun F => ¬ ∃ B ∈ S, F ⊆ B)

private theorem uncovered_insert_iff {T : Finset ℕ} (he : T ⊆ E) (ht : T.card = 3)
    {x : ℕ} (hx : x ∈ E \ T) :
    insert x T ∈ uncovered E S ↔ x ∉ coveredPoints S T := by
  obtain ⟨hxe, hxt⟩ := mem_sdiff.mp hx
  have hp : insert x T ∈ E.powersetCard 4 :=
    mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hxe, he⟩, by rw [card_insert_of_notMem hxt, ht]⟩
  simp only [uncovered, mem_filter, hp, true_and, coveredPoints, mem_biUnion, through,
    mem_sdiff, insert_subset_iff, hxt, not_false_eq_true, and_true]
  constructor
  · rintro h ⟨B, ⟨hb, htb⟩, hxb⟩
    exact h ⟨B, hb, hxb, htb⟩
  · rintro h ⟨B, hb, hxb, htb⟩
    exact h ⟨B, ⟨hb, htb⟩, hxb⟩

/-- Among the thirteen ways of extending a triple by one point,
the six pairs cover twelve, leaving exactly one uncovered extension. -/
private theorem unique_uncovered (hn : E.card = 16) (h : SeparatedFamily E 5 S)
    (hc : S.card = 336) {T : Finset ℕ} (he : T ⊆ E) (ht : T.card = 3) :
    ∃! F, F ∈ uncovered E S ∧ T ⊆ F := by
  have h6 := six_through_each_triple hn h hc T (mem_powersetCard.mpr ⟨he, ht⟩)
  obtain ⟨hsub, heq⟩ := covered_pairs h ht
  have h1 : ((E \ T) \ coveredPoints S T).card = 1 := by
    rw [card_sdiff_of_subset hsub, card_sdiff_of_subset he, hn, ht, heq, h6]
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  have hmem : x ∈ (E \ T) \ coveredPoints S T := by rw [hx]; simp
  obtain ⟨hxt, hxo⟩ := mem_sdiff.mp hmem
  refine ⟨insert x T, ⟨(uncovered_insert_iff he ht hxt).mpr hxo, subset_insert x T⟩, ?_⟩
  rintro F ⟨hf, htf⟩
  obtain ⟨hfe, hf4⟩ := mem_powersetCard.mp (mem_filter.mp hf).1
  obtain ⟨y, hyf, hyt⟩ := exists_mem_notMem_of_card_lt_card (show T.card < F.card by omega)
  have heqF : insert y T = F := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hyf, htf⟩) (by rw [card_insert_of_notMem hyt, ht, hf4])
  have hy : y ∈ E \ T := mem_sdiff.mpr ⟨hfe hyf, hyt⟩
  have hu : y ∈ (E \ T) \ coveredPoints S T :=
    mem_sdiff.mpr ⟨hy, (uncovered_insert_iff he ht hy).mp (heqF.symm ▸ hf)⟩
  rw [hx, mem_singleton] at hu
  rw [← heqF, hu]

/-- Adjoining one new point to every uncovered four-set gives the required
Steiner system. Four-sets through this point correspond to the old triples. -/
theorem steiner_completion (hn : E.card = 16) (h : SeparatedFamily E 5 S)
    (hc : S.card = 336) :
    ∃ (V : Finset ℕ) (D : Finset (Finset ℕ)), V.card = 17 ∧
      (∀ B ∈ D, B ⊆ V ∧ B.card = 5) ∧
      ∀ F ⊆ V, F.card = 4 → ∃! B, B ∈ D ∧ F ⊆ B := by
  obtain ⟨x, hx⟩ := E.exists_notMem
  let D := S ∪ (uncovered E S).image (fun F => insert x F)
  have old (B) (hb : B ∈ S) : B ∈ D := mem_union_left _ hb
  have new (F) (hf : F ∈ uncovered E S) : insert x F ∈ D :=
    mem_union_right _ (mem_image_of_mem _ hf)
  refine ⟨insert x E, D, by rw [card_insert_of_notMem hx, hn], ?_, ?_⟩
  · intro B hb
    rcases mem_union.mp hb with hbo | hbn
    · exact ⟨(h.1 B hbo).1.trans (subset_insert x E), (h.1 B hbo).2⟩
    · obtain ⟨F, hf, rfl⟩ := mem_image.mp hbn
      obtain ⟨hfe, hf4⟩ := mem_powersetCard.mp (mem_filter.mp hf).1
      exact ⟨insert_subset_insert x hfe, by rw [card_insert_of_notMem (fun ht => hx (hfe ht)), hf4]⟩
  intro F hfv hf4
  by_cases hxf : x ∈ F
  · have ht := subset_insert_iff.mp hfv
    have ht3 : (F.erase x).card = 3 := by rw [card_erase_of_mem hxf, hf4]
    obtain ⟨U, ⟨hu, htu⟩, huniq⟩ := unique_uncovered hn h hc ht ht3
    refine ⟨insert x U, ⟨new _ hu, subset_insert_iff.mpr htu⟩, ?_⟩
    rintro B ⟨hb, hfb⟩
    rcases mem_union.mp hb with hbo | hbn
    · exact (hx ((h.1 B hbo).1 (hfb hxf))).elim
    · obtain ⟨W, hw, rfl⟩ := mem_image.mp hbn
      rw [huniq W ⟨hw, subset_insert_iff.mp hfb⟩]
  have hfe : F ⊆ E := by simpa only [subset_insert_iff, erase_eq_of_notMem hxf] using hfv
  have hnew (W) (hw : W ∈ uncovered E S) (hfw : F ⊆ insert x W) : F = W := by
    have hfw' : F ⊆ W := by simpa only [subset_insert_iff, erase_eq_of_notMem hxf] using hfw
    exact eq_of_subset_of_card_le hfw' (by rw [(mem_powersetCard.mp (mem_filter.mp hw).1).2, hf4])
  by_cases hcov : ∃ B ∈ S, F ⊆ B
  · obtain ⟨B, hb, hfb⟩ := hcov
    refine ⟨B, ⟨old B hb, hfb⟩, ?_⟩
    rintro C ⟨hc', hfc⟩
    rcases mem_union.mp hc' with hco | hcn
    · exact common_four h hf4 hco hb hfc hfb
    · obtain ⟨W, hw, rfl⟩ := mem_image.mp hcn
      have hfw := hnew W hw hfc
      exact ((mem_filter.mp hw).2 ⟨B, hb, hfw ▸ hfb⟩).elim
  · have hu : F ∈ uncovered E S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hfe, hf4⟩, hcov⟩
    refine ⟨insert x F, ⟨new _ hu, subset_insert x F⟩, ?_⟩
    rintro C ⟨hc', hfc⟩
    rcases mem_union.mp hc' with hco | hcn
    · exact (hcov ⟨C, hco, hfc⟩).elim
    · obtain ⟨W, hw, rfl⟩ := mem_image.mp hcn
      rw [hnew W hw hfc]

/-- The value 336 permitted by the Johnson bound is impossible. -/
theorem separated_16_5_le_335 (hop : NoSteiner4517) (hn : E.card = 16)
    (h : SeparatedFamily E 5 S) : S.card ≤ 335 := by
  have hj := separated_johnson_bound h
  rw [hn] at hj
  have hb : S.card ≤ 336 := hj.trans (by decide)
  by_contra hlarge
  exact hop (steiner_completion hn h (by omega))

theorem codeSize_16_5_le_335 (hop : NoSteiner4517) : codeSize 16 5 ≤ 335 := by
  obtain ⟨S, h, hc⟩ := (le_codeSize_iff 16 5 _).mp le_rfl
  exact hc ▸ separated_16_5_le_335 hop (card_range _) h

/-- Apply one more Johnson step with the improved bound at length sixteen. -/
theorem codeSize_17_6_le_949 (hop : NoSteiner4517) : codeSize 17 6 ≤ 949 := by
  obtain ⟨S, h, hc⟩ := (le_codeSize_iff 17 6 _).mp le_rfl
  have hb : S.card ≤ (range 17).card * 335 / 6 := by
    apply separated_johnson_step (by decide) h
    intro F T hn ht
    rw [card_range] at hn
    exact separated_16_5_le_335 hop hn ht
  rw [hc, card_range] at hb
  exact hb.trans (by decide)

/-- The fourth exception, if it occurs, requires 940 to 949 circuit-hyperplanes.
No attainment of the threshold is asserted. -/
theorem fourth_exception_range_sharp (hop : NoSteiner4517) {k : ℕ}
    (hk : Realizable 6 11 k) (he : ManuscriptModeException 6 11 k) :
    940 ≤ k ∧ k ≤ 949 := by
  have hb := (realizable_iff_le_codeSize (by decide) (by decide)).mp hk
  rw [codeSize_complement] at hb
  exact ⟨(fourth_exception_range hk he).1, hb.trans (codeSize_17_6_le_949 hop)⟩

end SparsePaving
