import SparsePaving.Basic

namespace SparsePaving

theorem affine_gt_one_of_positive_denominators {a b c d : ℚ}
    (hb : 0 < b) (hd : 0 < d) (hn : 0 < a*d+c*b-b*d) : 1 < a/b+c/d := by
  have he : a/b+c/d-1 = (a*d+c*b-b*d)/(b*d) := by
    field_simp [ne_of_gt hb, ne_of_gt hd]
  have hp := div_pos hn (mul_pos hb hd)
  rw [← he] at hp
  linarith

theorem affine_gt_one_of_negative_denominator {a b c d : ℚ}
    (hb : 0 < b) (hd : d < 0) (hn : a*d+c*b-b*d < 0) : 1 < a/b+c/d := by
  have he : a/b+c/d-1 = (a*d+c*b-b*d)/(b*d) := by
    field_simp [ne_of_gt hb, ne_of_lt hd]
  have hp := div_pos_of_neg_of_neg hn (mul_neg_of_pos_of_neg hb hd)
  rw [← he] at hp
  linarith

end SparsePaving
