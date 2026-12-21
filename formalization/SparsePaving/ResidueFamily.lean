import SparsePaving.StableFamily
import SparsePaving.Asymptotic

/-! The residue classes of sums of subsets and a supplementary counting argument.
The final limit uses only the logarithmic estimate of Pendavingh and van der Pol
and the asserted property of loopless sparse paving matroids. -/

namespace SparsePaving
open Finset

/-- Two distinct sets of equal size with congruent sums cannot differ by one exchange. -/
theorem residue_separation {n : ℕ} {H J : Finset ℕ}
    (hH : H ⊆ range n) (hJ : J ⊆ range n) (hc : H.card = J.card) (hne : H ≠ J)
    (hs : (∑ x ∈ H, x) ≡ (∑ x ∈ J, x) [MOD n]) :
    2 ≤ (H \ J).card := by
  by_contra! hlt
  have hp : 0 < (H \ J).card :=
    card_pos.mpr (sdiff_nonempty.mpr fun h => hne (eq_of_subset_of_card_le h hc.ge))
  have h1 : (H \ J).card = 1 := by omega
  have h2 := (card_sdiff_eq_card_sdiff_iff.mpr hc).symm.trans h1
  obtain ⟨a, ha⟩ := card_eq_one.mp h1
  obtain ⟨b, hb⟩ := card_eq_one.mp h2
  have ha' := mem_sdiff.mp (show a ∈ H \ J by simp [ha])
  have hb' := mem_sdiff.mp (show b ∈ J \ H by simp [hb])
  have hsumH := sum_sdiff (f := fun x : ℕ => x) (show H ∩ J ⊆ H from inter_subset_left)
  have hsumJ := sum_sdiff (f := fun x : ℕ => x) (show H ∩ J ⊆ J from inter_subset_right)
  rw [sdiff_inter_self_left, ha, sum_singleton] at hsumH
  rw [sdiff_inter_self_right, hb, sum_singleton] at hsumJ
  rw [← hsumH, ← hsumJ] at hs
  have hab := (Nat.ModEq.add_right_cancel' _ hs).eq_of_lt_of_lt
    (mem_range.mp (hH ha'.1)) (mem_range.mp (hJ hb'.1))
  exact ha'.2 (hab.symm ▸ hb'.1)

/-- Some residue class contains at least the average number of r-subsets. -/
theorem exists_large_separated_family (n r : ℕ) (hn : 0 < n) :
    ∃ S : Finset (Finset ℕ), SeparatedFamily (range n) r S ∧ n.choose r ≤ n * S.card := by
  let A := (range n).powersetCard r
  let f := fun H : Finset ℕ => (∑ x ∈ H, x) % n
  let S := fun k => A.filter (fun H => f H = k)
  have hmap : Set.MapsTo f (A : Set (Finset ℕ)) (range n) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hn)
  obtain ⟨k, _, hk⟩ := exists_max_image (range n) (fun j => (S j).card)
    (nonempty_range_iff.mpr hn.ne')
  refine ⟨S k, ⟨fun H hH => mem_powersetCard.mp (mem_filter.mp hH).1, ?_⟩, ?_⟩
  · intro H hH J hJ hne
    obtain ⟨hH, hfH⟩ := mem_filter.mp hH
    obtain ⟨hJ, hfJ⟩ := mem_filter.mp hJ
    obtain ⟨hH, hrH⟩ := mem_powersetCard.mp hH
    obtain ⟨hJ, hrJ⟩ := mem_powersetCard.mp hJ
    exact residue_separation hH hJ (hrH.trans hrJ.symm) hne (hfH.trans hfJ.symm)
  · calc
      n.choose r = A.card := by simp [A]
      _ = ∑ j ∈ range n, (S j).card := card_eq_sum_card_fiberwise hmap
      _ ≤ (range n).card • (S k).card := sum_le_card_nsmul _ _ _ hk
      _ = n * (S k).card := by simp

/-- Every subfamily gives a loopless sparse paving matroid, distinguished by
its set of circuit-hyperplanes. -/
theorem separated_subfamily_matroids {α : Type*} [DecidableEq α] {E : Finset α}
    {r : ℕ} {S : Finset (Finset α)} (hr : 2 ≤ r) (hn : r < E.card)
    (h : SeparatedFamily E r S) :
    ∃ F : Finset (Matroid α), F.card = 2 ^ S.card ∧
      ∀ M ∈ F, (E : Set α) = M.E ∧ M.eRank = r ∧ M.Loopless ∧
        (∀ C, M.IsCircuit C → M.eRank ≤ C.encard) ∧
        (∀ C, M✶.IsCircuit C → M✶.eRank ≤ C.encard) := by
  classical
  have hsub (T : ↥S.powerset) : SeparatedFamily E r T.val := by
    have hT := mem_powerset.mp T.property
    exact ⟨fun H hH => h.1 H (hT hH), fun H hH J hJ => h.2 H (hT hH) J (hT hJ)⟩
  choose f hf using fun T : ↥S.powerset =>
    stable_family_construction E r T.val (by omega) hn (hsub T)
  have hinj : Function.Injective f := by
    intro T U he
    apply Subtype.ext
    rw [← (hf T).2.2.1, ← (hf U).2.2.1, he]
  refine ⟨S.powerset.attach.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_attach, card_powerset]
  · intro M hM
    obtain ⟨T, _, rfl⟩ := mem_image.mp hM
    obtain ⟨hE, hrank, _, hloop, hp, hdp, _⟩ := hf T
    exact ⟨hE, hrank, hloop hr, hp, hdp⟩

/-- The lower bound for the number of labelled sparse paving matroids, in
integer form after raising both sides to the nth power. -/
theorem many_loopless_sparse_paving (n : ℕ) (hn : 4 ≤ n) :
    ∃ F : Finset (Matroid ℕ), 2 ^ n.choose (n / 2) ≤ F.card ^ n ∧
      ∀ M ∈ F, (range n : Set ℕ) = M.E ∧ M.eRank = ↑(n / 2) ∧ M.Loopless ∧
        (∀ C, M.IsCircuit C → M.eRank ≤ C.encard) ∧
        (∀ C, M✶.IsCircuit C → M✶.eRank ≤ C.encard) := by
  obtain ⟨S, hS, hc⟩ := exists_large_separated_family n (n / 2) (by omega)
  obtain ⟨F, hF, hm⟩ :=
    separated_subfamily_matroids (by omega) (by rw [card_range]; omega) hS
  refine ⟨F, ?_, hm⟩
  rw [hF, ← pow_mul, mul_comm S.card]
  exact Nat.pow_le_pow_right (by decide) hc

/-- Both the matroid and its dual are paving. -/
def IsSparsePaving {α : Type*} (M : Matroid α) : Prop :=
  (∀ C, M.IsCircuit C → M.eRank ≤ C.encard) ∧
  (∀ C, M✶.IsCircuit C → M✶.eRank ≤ C.encard)

/-- The matroids on the fixed labelled ground set {0,…,n−1} satisfying P. -/
noncomputable def labelledMatroids (n : ℕ) (P : Matroid ℕ → Prop) : Finset (Matroid ℕ) := by
  classical
  exact (Matroid.finite_setOf_matroid' (finite_toSet (range n))).toFinset.filter P

theorem mem_labelledMatroids {n : ℕ} {P : Matroid ℕ → Prop} {M : Matroid ℕ} :
    M ∈ labelledMatroids n P ↔ M.E = (range n : Set ℕ) ∧ P M := by
  classical
  simp [labelledMatroids]

/-- The estimate for the number of sparse paving matroids in the form used
in the logarithmic limit. -/
theorem sparse_paving_count_lower (n : ℕ) (hn : 4 ≤ n) :
    (2 : ℝ) ^ ((n.choose (n / 2) : ℝ) / n) ≤ (labelledMatroids n IsSparsePaving).card := by
  obtain ⟨F, hF, hM⟩ := many_loopless_sparse_paving n hn
  have hsub : F ⊆ labelledMatroids n IsSparsePaving := by
    intro M hm
    obtain ⟨hE, _, _, hp⟩ := hM M hm
    exact mem_labelledMatroids.mpr ⟨hE.symm, hp⟩
  apply le_trans _ (Nat.cast_le.mpr (card_le_card hsub))
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_pow_le_pow_left₀ (show n ≠ 0 by omega) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), div_mul_cancel₀ _ hn'.ne',
    Real.rpow_natCast]
  exact_mod_cast hF

/-- In rank at most one the independent singletons determine the whole matroid. -/
theorem rank_le_one_count (n : ℕ) :
    (labelledMatroids n (fun M => M.eRank ≤ 1)).card ≤ 2 ^ n := by
  classical
  let f := fun M : Matroid ℕ => (range n).filter (fun x => M.Indep {x})
  have ht : ((range n).powerset).card = 2 ^ n := by simp
  rw [← ht]
  apply card_le_card_of_injOn f (fun M _ => mem_powerset.mpr (filter_subset _ _))
  intro M hM N hN he
  obtain ⟨hME, hrM⟩ := mem_labelledMatroids.mp hM
  obtain ⟨hNE, hrN⟩ := mem_labelledMatroids.mp hN
  apply Matroid.ext_indep (hME.trans hNE.symm)
  intro I hI
  by_cases hc : I.encard ≤ 1
  · rcases Set.encard_le_one_iff_eq.mp hc with rfl | ⟨x, rfl⟩
    · simp
    rw [hME] at hI
    have hx : x ∈ range n := Set.singleton_subset_iff.mp hI
    have hf : x ∈ f M ↔ x ∈ f N := by rw [he]
    simpa [f, hx] using hf
  · exact ⟨fun h => (hc (h.encard_le_eRank.trans hrM)).elim,
      fun h => (hc (h.encard_le_eRank.trans hrN)).elim⟩

/-- Removing the sparse paving matroids with loops costs at most 2^n terms,
since a singleton circuit forces the rank of a paving matroid to be at most one. -/
theorem sparse_paving_count_le_add (n : ℕ) (P : Matroid ℕ → Prop)
    (h : ∀ M : Matroid ℕ, M.E = (range n : Set ℕ) → M.Loopless → IsSparsePaving M → P M) :
    (labelledMatroids n IsSparsePaving).card ≤
      (labelledMatroids n (fun M => M.Loopless ∧ P M)).card + 2 ^ n := by
  classical
  have hsub : labelledMatroids n IsSparsePaving ⊆
      labelledMatroids n (fun M => M.Loopless ∧ P M) ∪
      labelledMatroids n (fun M => M.eRank ≤ 1) := by
    intro M hM
    obtain ⟨hME, hp⟩ := mem_labelledMatroids.mp hM
    apply mem_union.mpr
    by_cases hL : M.Loopless
    · exact Or.inl (mem_labelledMatroids.mpr ⟨hME, hL, h M hME hL hp⟩)
    right
    refine mem_labelledMatroids.mpr ⟨hME, ?_⟩
    rw [Matroid.loopless_iff_forall_isNonloop] at hL
    push Not at hL
    obtain ⟨x, hx, hnl⟩ := hL
    simpa using hp.1 {x} (Matroid.isLoop_of_not_isNonloop hx hnl).isCircuit
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (rank_le_one_count n) _))

open Filter Topology

/-- P can be the property that the Kazhdan--Lusztig polynomial is unimodal.
The hypothesis on P is the loopless sparse paving case of Theorem 1.1. -/
theorem logarithmic_unimodality_of_sparse_paving (P : Matroid ℕ → Prop)
    (hP : ∀ n (M : Matroid ℕ), M.E = (range n : Set ℕ) → M.Loopless →
      IsSparsePaving M → P M)
    (hPV : Tendsto (fun n => Real.log (labelledMatroids n IsSparsePaving).card /
      Real.log (labelledMatroids n (fun _ => True)).card) atTop (𝓝 1)) :
    Tendsto (fun n => Real.log (labelledMatroids n (fun M => M.Loopless ∧ P M)).card /
      Real.log (labelledMatroids n (fun _ => True)).card) atTop (𝓝 1) := by
  apply logarithmic_unimodality_of_counts
    (fun n => (labelledMatroids n IsSparsePaving).card)
    (fun n => (labelledMatroids n (fun M => M.Loopless ∧ P M)).card)
    (fun n => (labelledMatroids n (fun _ => True)).card) hPV
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact sparse_paving_count_lower n hn
  · apply Eventually.of_forall
    intro n
    apply sub_le_iff_le_add.mpr
    exact_mod_cast sparse_paving_count_le_add n P (hP n)
  · apply Eventually.of_forall
    intro n
    apply Nat.cast_le.mpr
    apply card_le_card
    intro M hm
    exact mem_labelledMatroids.mpr ⟨(mem_labelledMatroids.mp hm).1, trivial⟩

end SparsePaving
