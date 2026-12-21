import SparsePaving.PackingBound

/-! Explicit families for the exceptional parameters in Sections 4 and 5 of
`spkl.tex`. A word encodes the subset of {0, …, n−1} given by its set bits.
The finite checks below prove the sizes and intersection bounds directly.
In particular, the example on thirteen points gives only a lower bound. -/

namespace SparsePaving
open Finset

private def block (n w : ℕ) := (Finset.range n).filter (fun j => w.testBit j)

private def weight (n w : ℕ) := ((List.range n).filter w.testBit).length

private theorem block_card (n w : ℕ) : (block n w).card = weight n w := by
  unfold block weight
  rw [← List.toFinset_range n, ← List.toFinset_filter]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)

private theorem block_and (n x y : ℕ) : block n (x &&& y) = block n x ∩ block n y := by
  ext j
  simp only [block, Finset.mem_filter, Finset.mem_inter, Nat.testBit_and, Bool.and_eq_true]
  tauto

/- For equal size blocks, the required separation is equivalent to
an intersection of size at most r−2. This also ensures that the decoded
blocks are distinct, so the length of the list counts the blocks. -/
private theorem exists_blocks (n r k : ℕ) (words : List ℕ)
    (hk : words.length = k)
    (hw : ∀ x ∈ words, weight n x = r)
    (hp : words.Pairwise (fun x y => weight n (x &&& y) + 2 ≤ r)) :
    ∃ S : Finset (Finset ℕ), SeparatedFamily (Finset.range n) r S ∧ S.card = k := by
  have hab : (words.map (block n)).Pairwise
      (fun H J => (H ∩ J).card + 2 ≤ r) := by
    rw [List.pairwise_map]
    exact hp.imp (by intro x y h; rwa [← block_and, block_card])
  have hc : ∀ H ∈ words.map (block n), H ⊆ range n ∧ H.card = r := by
    intro H hH
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hH
    exact ⟨Finset.filter_subset _ _, (block_card n x).trans (hw x hx)⟩
  have hnd : (words.map (block n)).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine hab.imp_of_mem ?_
    intro H J hH _ h he
    rw [← he, Finset.inter_self, (hc H hH).2] at h
    omega
  refine ⟨(words.map (block n)).toFinset, ⟨?_,?_⟩, ?_⟩
  · exact fun H hH => hc H (List.mem_toFinset.mp hH)
  · intro H hH J hJ hne
    letI : Std.Symm (fun H J : Finset ℕ => (H ∩ J).card + 2 ≤ r) :=
      ⟨fun H J h => by rwa [Finset.inter_comm]⟩
    have hi := hab.forall (List.mem_toFinset.mp hH) (List.mem_toFinset.mp hJ) hne
    have ht := Finset.card_sdiff_add_card_inter H J
    rw [(hc H (List.mem_toFinset.mp hH)).2] at ht
    omega
  · rw [List.toFinset_card_of_nodup hnd, List.length_map, hk]

/- The cyclic translates modulo 11 of 01235, 01269, 01278, 01347, 01368,
and 01579 in the Witt design, ordered by the integers encoding them.
The words below 2^9 avoid points 9 and 10. Those below 2^10 avoid point 10. -/
private def wittBlocks : List ℕ :=
  [0x002F, 0x005E, 0x0073, 0x009B, 0x00BC, 0x00D5, 0x00E6, 0x00E9, 0x011D, 0x0136,
   0x014B, 0x0165, 0x0178, 0x0187, 0x01AA, 0x01B1, 0x01CC, 0x01D2, 0x0235, 0x023A,
   0x0247, 0x0259, 0x026C, 0x028D, 0x0296, 0x02A3, 0x02CA, 0x02F0, 0x030E, 0x0313,
   0x0329, 0x0354, 0x0362, 0x0398, 0x03A4, 0x03C1, 0x0417, 0x0439, 0x044D, 0x046A,
   0x0474, 0x048E, 0x04A5, 0x04B2, 0x04C3, 0x04D8, 0x051A, 0x0523, 0x052C, 0x0546,
   0x0551, 0x0589, 0x0594, 0x05E0, 0x060B, 0x061C, 0x0626, 0x0652, 0x0661, 0x0691,
   0x06A8, 0x06C4, 0x0705, 0x0730, 0x0748, 0x0782]

/- A. E. Brouwer, constant weight codes, a13.4.5.123H, cited in Section 4.
The four hexadecimal digits of each word encode one block. -/
private def brouwerBlocks : List ℕ :=
  [0x1113, 0x0037, 0x00AB, 0x0171, 0x0391, 0x04B1, 0x0515, 0x0523, 0x0C13, 0x0589,
   0x11A1, 0x1823, 0x1231, 0x0839, 0x0B21, 0x0625, 0x1429, 0x0C0D, 0x1A09, 0x0619,
   0x044B, 0x0741, 0x0E81, 0x0983, 0x030B, 0x0147, 0x012D, 0x100F, 0x1099, 0x1149,
   0x1305, 0x1D01, 0x1451, 0x1815, 0x0C61, 0x08A5, 0x1065, 0x02E1, 0x18C1, 0x00D3,
   0x00CD, 0x0255, 0x0287, 0x1485, 0x1603, 0x1134, 0x118A, 0x12C8, 0x1560, 0x1E10,
   0x141C, 0x1708, 0x04E8, 0x1590, 0x16A0, 0x1644, 0x184C, 0x1294, 0x1B80, 0x121A,
   0x1432, 0x054C, 0x1892, 0x1322, 0x1A06, 0x1942, 0x122C, 0x10A6, 0x10F0, 0x013A,
   0x0196, 0x01D8, 0x01E2, 0x024E, 0x0278, 0x02B2, 0x031C, 0x0364, 0x03A8, 0x049A,
   0x106A, 0x0C46, 0x042E, 0x05A4, 0x0616, 0x068C, 0x06D0, 0x0730, 0x0782, 0x081E,
   0x0872, 0x08CA, 0x0926, 0x0954, 0x098C, 0x09B0, 0x0A2A, 0x0A34, 0x0A98, 0x0AC4,
   0x0B48, 0x1C0A, 0x0C58, 0x0474, 0x0C94, 0x0CA2, 0x0552, 0x0D28, 0x0DC0, 0x0F04,
   0x0662, 0x1350, 0x00BC, 0x1056, 0x1C24, 0x1506, 0x11C4, 0x1A60, 0x18A8, 0x1918,
   0x0B12, 0x14C2, 0x0A43]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The seven translates of {0, 1, 3} modulo 7 are the lines of the Fano plane. -/
theorem blocks_7_3_7 :
    ∃ S : Finset (Finset ℕ), SeparatedFamily (Finset.range 7) 3 S ∧ S.card = 7 := by
  apply exists_blocks 7 3 7 [11, 22, 44, 88, 49, 98, 69] <;> decide +kernel

theorem blocks_9_5_18 :
    ∃ S : Finset (Finset ℕ), SeparatedFamily (Finset.range 9) 5 S ∧ S.card = 18 := by
  apply exists_blocks 9 5 18 (wittBlocks.filter (· < 2^9)) <;> decide +kernel

theorem blocks_10_5_36 :
    ∃ S : Finset (Finset ℕ), SeparatedFamily (Finset.range 10) 5 S ∧ S.card = 36 := by
  apply exists_blocks 10 5 36 (wittBlocks.filter (· < 2^10)) <;> decide +kernel

theorem blocks_11_5_66 :
    ∃ S : Finset (Finset ℕ), SeparatedFamily (Finset.range 11) 5 S ∧ S.card = 66 := by
  apply exists_blocks 11 5 66 wittBlocks <;> decide +kernel

theorem blocks_13_5_123 :
    ∃ S : Finset (Finset ℕ), SeparatedFamily (Finset.range 13) 5 S ∧ S.card = 123 := by
  apply exists_blocks 13 5 123 brouwerBlocks <;> decide +kernel

/-- Complements give the rank-eight family used for the third exceptional range. -/
theorem blocks_13_8_123 :
    ∃ S : Finset (Finset ℕ), SeparatedFamily (Finset.range 13) 8 S ∧ S.card = 123 := by
  obtain ⟨S, h, hc⟩ := blocks_13_5_123
  exact ⟨_, separated_complements _ 8 5 S (by simp) h,
    (separated_complements_card _ 5 S h).trans hc⟩

end SparsePaving
