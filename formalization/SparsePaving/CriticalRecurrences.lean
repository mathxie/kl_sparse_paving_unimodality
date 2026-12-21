import SparsePaving.DiagonalManuscriptRecurrences

/-! The manuscript's single diagonal recurrence. It is obtained by three rank
shifts, one corank shift and one index shift of the normalized differences,
in the order used in the proof of `lem:critical-sign`. -/
namespace SparsePaving

theorem signQuartic_critical (q : ℚ) : signQuartic (3*q+2) q = 3*q*(q+1) := by
  unfold signQuartic
  ring

theorem critical_negative_normalized_recurrence (q : ℕ) (hq : 2 ≤ q) :
    normalizedDifference (q+1+2) (3*(q+1)+2) (q+1) =
      diagonalf2 q * normalizedDifference (q+2) (3*q+2) q + diagonalg2 q :=
  manuscript_diagonal_recurrence2 q hq

end SparsePaving
