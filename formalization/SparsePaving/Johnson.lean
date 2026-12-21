import SparsePaving.CircuitHyperplanes

/-! The Johnson bound in `eq:johnson-count` and its consequences for the
numbers of circuit-hyperplanes in the exceptional mode families. -/

namespace SparsePaving
open Finset

variable {α : Type*} [DecidableEq α]

/-- Deleting a common point preserves the separation of the blocks through it. -/
theorem separated_erase_point {E : Finset α} {w : ℕ} {S : Finset (Finset α)}
    (h : SeparatedFamily E w S) (x : α) :
    SeparatedFamily (E.erase x) (w - 1)
      ((S.filter (fun H => x ∈ H)).image (fun H => H.erase x)) := by
  constructor
  · intro K hK
    obtain ⟨H, hH, rfl⟩ := mem_image.mp hK
    obtain ⟨hH, hxH⟩ := mem_filter.mp hH
    exact ⟨erase_subset_erase x (h.1 H hH).1,
      by rw [card_erase_of_mem hxH, (h.1 H hH).2]⟩
  · intro K hK L hL hne
    obtain ⟨H, hH, rfl⟩ := mem_image.mp hK
    obtain ⟨J, hJ, rfl⟩ := mem_image.mp hL
    obtain ⟨hJ, hxJ⟩ := mem_filter.mp hJ
    have hx : x ∉ H \ J := fun hx => (mem_sdiff.mp hx).2 hxJ
    rw [← erase_sdiff_distrib, erase_eq_of_notMem hx]
    exact h.2 H (mem_filter.mp hH).1 J hJ (fun e => hne (congrArg (·.erase x) e))

/-- If the families obtained by deleting a point have at most `B` blocks,
double counting incidences gives the Johnson bound with its integer part. -/
theorem separated_johnson_step {E : Finset α} {w B : ℕ} {S : Finset (Finset α)}
    (hw : 2 ≤ w) (h : SeparatedFamily E w S)
    (hB : ∀ (F : Finset α) (T : Finset (Finset α)), F.card = E.card - 1 →
      SeparatedFamily F (w - 1) T → T.card ≤ B) :
    S.card ≤ E.card * B / w := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr
  calc
    S.card * w = ∑ _ ∈ S, w := by simp
    _ = ∑ H ∈ S, ∑ x ∈ E, if x ∈ H then 1 else 0 := by
      refine sum_congr rfl fun H hH => ?_
      exact (h.1 H hH).2.symm.trans (card_eq_sum_ite (h.1 H hH).1)
    _ = ∑ x ∈ E, (S.filter (fun H => x ∈ H)).card := by
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id]
    _ ≤ ∑ _ ∈ E, B := by
      refine sum_le_sum fun x hx => ?_
      have hinj : Set.InjOn (fun H : Finset α => H.erase x)
          (↑(S.filter (fun H => x ∈ H)) : Set (Finset α)) :=
        (erase_injOn' x).mono fun _ hH => (mem_filter.mp hH).2
      rw [← card_image_iff.mpr hinj]
      exact hB _ _ (card_erase_of_mem hx) (separated_erase_point h x)
    _ = E.card * B := by simp

/-- The iterated Johnson upper bound at minimum distance four.
Families of weight zero or one have at most one member. -/
def johnsonBound : ℕ → ℕ → ℕ
  | _, 0 => 1
  | _, 1 => 1
  | n, w + 2 => n * johnsonBound (n - 1) (w + 1) / (w + 2)

theorem separated_johnson_bound {E : Finset α} {w : ℕ} {S : Finset (Finset α)}
    (h : SeparatedFamily E w S) : S.card ≤ johnsonBound E.card w := by
  induction w generalizing E S with
  | zero =>
    rw [johnsonBound]
    apply card_le_one.mpr
    intro H hH J hJ
    exact (card_eq_zero.mp (h.1 H hH).2).trans (card_eq_zero.mp (h.1 J hJ).2).symm
  | succ w ih =>
    cases w with
    | zero =>
      simpa [johnsonBound] using separated_shadow_bound E 1 S le_rfl h
    | succ w =>
      rw [johnsonBound]
      apply separated_johnson_step (by omega) h
      intro F T hn hT
      rw [← hn]
      exact ih hT

/-- Apply the bound both to the circuit-hyperplanes and to their complements. -/
theorem allCircuitHyperplanes_johnson_bound (M : Matroid α) (E : Finset α) (m d : ℕ)
    (hrank : M.eRank = d) (hE : (E : Set α) = M.E) (hn : E.card = m + d) :
    (allCircuitHyperplanes M E).card ≤
      min (johnsonBound (m + d) d) (johnsonBound (m + d) m) := by
  rw [allCircuitHyperplanes_eq M E d hrank, ← hn]
  have h := circuitHyperplanes_separated M E d hE
  apply le_min (separated_johnson_bound h)
  rw [← separated_complements_card E d _ h]
  exact separated_johnson_bound (separated_complements E m d _ hn h)

theorem allCircuitHyperplanes_le_18 (M : Matroid α) (E : Finset α)
    (hrank : M.eRank = 5) (hE : (E : Set α) = M.E) (hn : E.card = 9) :
    (allCircuitHyperplanes M E).card ≤ 18 :=
  (allCircuitHyperplanes_johnson_bound M E 4 5 hrank hE hn).trans (by decide)

theorem allCircuitHyperplanes_le_36 (M : Matroid α) (E : Finset α)
    (hrank : M.eRank = 5) (hE : (E : Set α) = M.E) (hn : E.card = 10) :
    (allCircuitHyperplanes M E).card ≤ 36 :=
  (allCircuitHyperplanes_johnson_bound M E 5 5 hrank hE hn).trans (by decide)

/-- This necessary bound makes no assertion that the threshold 940 is attained. -/
theorem allCircuitHyperplanes_le_952 (M : Matroid α) (E : Finset α)
    (hrank : M.eRank = 11) (hE : (E : Set α) = M.E) (hn : E.card = 17) :
    (allCircuitHyperplanes M E).card ≤ 952 :=
  (allCircuitHyperplanes_johnson_bound M E 6 11 hrank hE hn).trans (by decide)

end SparsePaving
