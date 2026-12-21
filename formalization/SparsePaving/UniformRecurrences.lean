import SparsePaving.UniformTelescoping

/-! The two recurrences follow from the manuscript's finite telescoping
identities for Z_h and Y_h, with their upper boundary terms simplified. -/
namespace SparsePaving

theorem uniformCoeff_succ_i (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    uniformCoeff m d (i+1) = ((i : ℚ)-d-m)/(i+1)*uniformCoeff m d i +
      indexBoundaryFactor m d i * summandProduct m d i := by
  have hs := uniformCoeff_index_telescoping_sum m d i hi hd
  rw [telescopingY_endpoint m d i hi hd] at hs
  linarith only [hs]

theorem uniformCoeff_succ_d (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    uniformCoeff m (d+1) i = ((d : ℚ)+m+1)/(d-i+m+1)*uniformCoeff m d i +
      rankBoundaryFactor m d i * summandProduct m d i := by
  have hs := uniformCoeff_rank_telescoping_sum m d i hi hd
  rw [telescopingZ_endpoint m d i hi hd] at hs
  have he : (d : ℚ)+m-i+1 = d-i+m+1 := by ring
  rw [he] at hs
  linarith only [hs]

end SparsePaving
