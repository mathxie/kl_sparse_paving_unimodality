import SparsePaving.ResidueFamily
import SparsePaving.BlockExamples
import SparsePaving.Johnson
import SparsePaving.ExactModes

/-! Attainable numbers of circuit-hyperplanes, Sections 4 and 5.
The ground set is {0, ..., n-1}. No KL polynomial identity is needed here. -/
namespace SparsePaving
open Finset

/-- The maximum size A(n,4,r) of a constant weight code of distance at least four. -/
noncomputable def codeSize (n r : ℕ) : ℕ := by
  classical
  exact (((range n).powersetCard r).powerset.filter
    (SeparatedFamily (range n) r)).sup card

theorem le_codeSize_iff (n r k : ℕ) :
    k ≤ codeSize n r ↔ ∃ S, SeparatedFamily (range n) r S ∧ S.card = k := by
  classical
  let F := ((range n).powersetCard r).powerset.filter (SeparatedFamily (range n) r)
  have hF (S : Finset (Finset ℕ)) : S ∈ F ↔ SeparatedFamily (range n) r S := by
    unfold F
    rw [mem_filter, mem_powerset]
    exact and_iff_right_of_imp fun h H hH => mem_powersetCard.mpr (h.1 H hH)
  change k ≤ F.sup card ↔ _
  constructor
  · intro hk
    have hne : F.Nonempty := ⟨∅, (hF ∅).mpr (by simp [SeparatedFamily])⟩
    obtain ⟨S, hs, he⟩ := F.exists_mem_eq_sup hne card
    have h := (hF S).mp hs
    obtain ⟨T, ht, htk⟩ := exists_subset_card_eq (hk.trans_eq he)
    exact ⟨T, ⟨fun H hH => h.1 H (ht hH),
      fun H hH J hJ => h.2 H (ht hH) J (ht hJ)⟩, htk⟩
  · rintro ⟨S, hs, rfl⟩
    exact le_sup (f := card) ((hF S).mpr hs)

theorem codeSize_complement (m d : ℕ) : codeSize (m+d) d = codeSize (m+d) m := by
  have aux (n r s : ℕ) (hn : n = s + r) : codeSize n r ≤ codeSize n s := by
    obtain ⟨S, h, hc⟩ := (le_codeSize_iff n r _).mp le_rfl
    exact (le_codeSize_iff n s _).mpr ⟨_, separated_complements _ s r S
      (by rw [card_range, hn]) h, (separated_complements_card _ _ _ h).trans hc⟩
  exact le_antisymm (aux _ _ _ rfl) (aux _ _ _ (Nat.add_comm m d))

theorem codeSize_le_johnson (n r : ℕ) : codeSize n r ≤ johnsonBound n r := by
  obtain ⟨S, h, hc⟩ := (le_codeSize_iff n r _).mp le_rfl
  simpa only [hc, card_range] using separated_johnson_bound h

def Realizable (m d k : ℕ) : Prop :=
  ∃ M : Matroid ℕ, (↑(range (m+d)) : Set ℕ) = M.E ∧ M.eRank = d ∧
    (allCircuitHyperplanes M (range (m+d))).card = k ∧ M.Loopless ∧ IsSparsePaving M

theorem realizable_iff_le_codeSize {m d k : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) :
    Realizable m d k ↔ k ≤ codeSize (m+d) d := by
  rw [le_codeSize_iff]
  constructor
  · rintro ⟨M, hE, hr, hc, _⟩
    rw [allCircuitHyperplanes_eq M _ d hr] at hc
    exact ⟨_, circuitHyperplanes_separated M _ d hE, hc⟩
  · rintro ⟨S, h, hc⟩
    obtain ⟨M, hE, hr, hall, hl, hp, hd', _⟩ :=
      stable_family_construction _ d S (by omega) (by rw [card_range]; omega) h
    exact ⟨M, hE, hr, by rw [hall, hc], hl hd, hp, hd'⟩

theorem codeSize_9_5 : codeSize 9 5 = 18 := by
  apply le_antisymm _ ((le_codeSize_iff _ _ _).mpr blocks_9_5_18)
  rw [show 9 = 4 + 5 by decide, codeSize_complement]
  exact (codeSize_le_johnson _ _).trans (by decide)

theorem codeSize_10_5 : codeSize 10 5 = 36 :=
  le_antisymm ((codeSize_le_johnson _ _).trans (by decide))
    ((le_codeSize_iff _ _ _).mpr blocks_10_5_36)

theorem realizable_4_5_iff (k : ℕ) : Realizable 4 5 k ↔ k ≤ 18 := by
  rw [realizable_iff_le_codeSize (by decide) (by decide), show 4 + 5 = 9 by decide, codeSize_9_5]

theorem realizable_5_5_iff (k : ℕ) : Realizable 5 5 k ↔ k ≤ 36 := by
  rw [realizable_iff_le_codeSize (by decide) (by decide), show 5 + 5 = 10 by decide, codeSize_10_5]

theorem realizable_5_8 {k : ℕ} (hk : k ≤ 123) : Realizable 5 8 k :=
  (realizable_iff_le_codeSize (by decide) (by decide)).mpr
    (hk.trans ((le_codeSize_iff _ _ _).mpr blocks_13_8_123))

/-- The threshold for the fourth exception is a code existence question. -/
theorem fourth_exception_iff :
    (∃ k, Realizable 6 11 k ∧ ManuscriptModeException 6 11 k) ↔ 940 ≤ codeSize 17 6 := by
  have h (k : ℕ) : Realizable 6 11 k ↔ k ≤ codeSize 17 6 := by
    rw [realizable_iff_le_codeSize (by decide) (by decide), codeSize_complement]
  constructor
  · rintro ⟨k, hk, he⟩
    apply le_trans _ ((h k).mp hk)
    unfold ManuscriptModeException at he
    omega
  · exact fun hk => ⟨940, (h _).mpr hk, Or.inr (Or.inr (Or.inr ⟨rfl,rfl,le_rfl⟩))⟩

theorem fourth_exception_range {k : ℕ} (hk : Realizable 6 11 k)
    (he : ManuscriptModeException 6 11 k) : 940 ≤ k ∧ k ≤ 952 := by
  obtain ⟨M, hE, hr, hc, _⟩ := hk
  have h := allCircuitHyperplanes_le_952 M _ hr hE (card_range _)
  unfold ManuscriptModeException at he
  omega

theorem plateau_realizable {m d k : ℕ} (h : PlateauParameters m d k) :
    Realizable m d k := by
  rcases h with ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact (realizable_4_5_iff _).mpr (by decide)
  · exact (realizable_5_5_iff _).mpr (by decide)
  · exact (realizable_iff_le_codeSize (by decide) (by decide)).mpr
      ((le_codeSize_iff _ _ _).mpr blocks_11_5_66)

theorem degenerate_parameters_realizable {m d k : ℕ} (h : DegenerateParameters m d k) :
    Realizable m d k := by
  rcases h with ⟨rfl, hd, _, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · apply (realizable_iff_le_codeSize (by decide) (by omega)).mpr
    rw [le_codeSize_iff]
    refine ⟨{range d}, ⟨?_, ?_⟩, card_singleton _⟩
    · simp
    · simp
  · exact (realizable_iff_le_codeSize (by decide) (by decide)).mpr
      ((le_codeSize_iff _ _ _).mpr blocks_7_3_7)

end SparsePaving
