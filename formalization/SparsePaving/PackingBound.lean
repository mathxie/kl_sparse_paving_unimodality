import SparsePaving.Basic
import Mathlib.Data.Finset.Powerset

namespace SparsePaving
open Finset

variable {α : Type*} [DecidableEq α]

/-- Equal size subsets of a finite ground set, with no adjacent pair in the Johnson graph. -/
def SeparatedFamily (E : Finset α) (r : ℕ) (S : Finset (Finset α)) : Prop :=
  (∀ H ∈ S, H ⊆ E ∧ H.card = r) ∧
    ∀ H ∈ S, ∀ J ∈ S, H ≠ J → 2 ≤ (H \ J).card

theorem separated_shadow_bound (E : Finset α) (r : ℕ) (S : Finset (Finset α))
    (hr : 1 ≤ r) (h : SeparatedFamily E r S) : S.card*r ≤ E.card.choose (r-1) := by
  classical
  have hdis : Set.PairwiseDisjoint (↑S : Set (Finset α)) (fun H => H.powersetCard (r-1)) := by
    intro H hH J hJ hne
    apply Finset.disjoint_left.mpr
    intro K hKH hKJ
    obtain ⟨hKH, hKr⟩ := Finset.mem_powersetCard.mp hKH
    obtain ⟨hKJ, _⟩ := Finset.mem_powersetCard.mp hKJ
    have hi : K ⊆ H ∩ J := fun x hx => Finset.mem_inter.mpr ⟨hKH hx, hKJ hx⟩
    have hc := Finset.card_le_card hi
    have hd := Finset.card_sdiff_add_card_inter H J
    have hHcard := (h.1 H hH).2
    have hsep := h.2 H hH J hJ hne
    omega
  have hsub : S.biUnion (fun H => H.powersetCard (r-1)) ⊆ E.powersetCard (r-1) := by
    intro K hK
    obtain ⟨H, hH, hK⟩ := Finset.mem_biUnion.mp hK
    obtain ⟨hKH, hKr⟩ := Finset.mem_powersetCard.mp hK
    exact Finset.mem_powersetCard.mpr ⟨hKH.trans (h.1 H hH).1, hKr⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis, Finset.card_powersetCard] at hc
  have he (H : Finset α) (hH : H ∈ S) : (H.powersetCard (r-1)).card = r := by
    rw [Finset.card_powersetCard, (h.1 H hH).2]
    have he : r = (r-1)+1 := by omega
    conv_lhs => lhs; rw [he]
    rw [Nat.choose_succ_self_right]
    omega
  simp_rw [Finset.sum_congr rfl he] at hc
  simpa using hc

theorem separated_packing_bound (E : Finset α) (m d : ℕ) (S : Finset (Finset α))
    (hd : 1 ≤ d) (hE : E.card = m+d) (h : SeparatedFamily E d S) :
    (S.card : ℚ) ≤ (Nat.choose (m+d) d : ℚ)/((m : ℚ)+1) := by
  have hc := separated_shadow_bound E d S hd h
  rw [hE] at hc
  have hchoose := Nat.choose_succ_right_eq (m+d) (d-1)
  have he : d-1+1 = d := by omega
  have he' : m+d-(d-1) = m+1 := by omega
  rw [he, he'] at hchoose
  have hcq : (S.card : ℚ)*d ≤ Nat.choose (m+d) (d-1) := by exact_mod_cast hc
  have heq := congrArg (fun n : ℕ => (n : ℚ)) hchoose
  push_cast at heq
  have hdq : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  apply (le_div_iff₀ (by positivity)).2
  nlinarith

theorem separated_complements (E : Finset α) (m d : ℕ) (S : Finset (Finset α))
    (hE : E.card = m+d) (h : SeparatedFamily E d S) :
    SeparatedFamily E m (S.image (fun H => E \ H)) := by
  constructor
  · intro K hK
    obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hK
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset (h.1 H hH).1, hE, (h.1 H hH).2]
    omega
  · intro K hK L hL hne
    obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hL
    have hHJ : J ≠ H := by intro he; subst J; exact hne rfl
    have he : (E \ H) \ (E \ J) = J \ H := by
      ext x
      have hJE := (h.1 J hJ).1
      simp only [Finset.mem_sdiff]
      constructor
      · tauto
      · intro hx
        exact ⟨⟨hJE hx.1, hx.2⟩, by tauto⟩
    rw [he]
    exact h.2 J hJ H hH hHJ

theorem separated_complements_card (E : Finset α) (d : ℕ) (S : Finset (Finset α))
    (h : SeparatedFamily E d S) : (S.image (fun H => E \ H)).card = S.card := by
  apply Finset.card_image_iff.mpr
  intro H hH J hJ he
  change E \ H = E \ J at he
  have heH : E \ (E \ H) = H := Finset.sdiff_sdiff_eq_self (h.1 H hH).1
  have heJ : E \ (E \ J) = J := Finset.sdiff_sdiff_eq_self (h.1 J hJ).1
  rw [← heH, ← heJ, he]

theorem separated_admissible (E : Finset α) (m d : ℕ) (S : Finset (Finset α))
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hE : E.card = m+d) (h : SeparatedFamily E d S) :
    Admissible m d S.card := by
  have h₁ := separated_packing_bound E m d S hd hE h
  have h₂ := separated_packing_bound E d m (S.image (fun H => E \ H)) hm
    (by omega) (separated_complements E m d S hE h)
  rw [separated_complements_card E d S h] at h₂
  rw [← Nat.choose_symm_add] at h₁
  have he : d+m = m+d := by omega
  rw [he] at h₂
  refine ⟨by positivity, ?_⟩
  rw [min_mul_of_nonneg _ _ (by positivity : (0 : ℚ) ≤ Nat.choose (m+d) m)]
  exact le_min (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h₁)
    (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h₂)

end SparsePaving
