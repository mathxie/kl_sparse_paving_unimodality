import SparsePaving.RecurrenceCoefficients

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace SparsePaving

theorem certificate_m_at_10_2 (a : ℚ)
    (ha : 0 ≤ a) :
    1 < recurrenceQm (3 + a) 10 2 + recurrenceRm (3 + a) 10 2 := by
  have hq : 0 < (recurrenceQmD (3 + a) 10 2) := by
    have he : recurrenceQmD (3 + a) 10 2 = (168 + (a * (26 + a))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hr : 0 < (recurrenceRmD (3 + a) 10 2) := by
    have he : recurrenceRmD (3 + a) 10 2 = (123621120 + (a * (82119744 + (a * (21080064 + (a * (2603472 + (a * (154176 + (3504 * a)))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  have hn : 0 < ((recurrenceQmN (3 + a) 10 2)*(recurrenceRmD (3 + a) 10 2)+(recurrenceRmN (3 + a) 10 2)*(recurrenceQmD (3 + a) 10 2)-(recurrenceQmD (3 + a) 10 2)*(recurrenceRmD (3 + a) 10 2)) := by
    have he : (recurrenceQmN (3 + a) 10 2)*(recurrenceRmD (3 + a) 10 2)+(recurrenceRmN (3 + a) 10 2)*(recurrenceQmD (3 + a) 10 2)-(recurrenceQmD (3 + a) 10 2)*(recurrenceRmD (3 + a) 10 2) = (6651832320 + (a * (5565127680 + (a * (1645599360 + (a * (221665920 + (a * (14822880 + (a * (475680 + (5760 * a)))))))))))) := by
      dsimp [recurrenceQdN, recurrenceQdD, recurrenceRdN, recurrenceRdD, recurrenceRmN, recurrenceRmD, recurrenceQmN, recurrenceQmD]
      ring
    rw [he]
    positivity
  exact affine_gt_one_of_positive_denominators hq hr hn

end SparsePaving
