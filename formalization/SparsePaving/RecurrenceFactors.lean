import SparsePaving.RecurrenceCoefficients
import SparsePaving.Quartic

namespace SparsePaving

def recurrencePm (m d i : ℚ) : ℚ := ((-3 * (i ^ 4)) + (2 * (i ^ 3)) + (4 * i) + (9 * (i ^ 2)) + (d * i) + (i * (d ^ 4)) + (m * (d ^ 4)) + ((d ^ 3) * (m ^ 2)) + (-1 * i * (d ^ 3)) + (-1 * m * (d ^ 3)) + (-5 * i * (d ^ 2)) + (-5 * (d ^ 3) * (i ^ 2)) + (-4 * m * (i ^ 3)) + (-3 * d * (i ^ 4)) + (-3 * m * (d ^ 2)) + (-3 * m * (i ^ 4)) + (-3 * (d ^ 2) * (i ^ 2)) + (-3 * (d ^ 2) * (m ^ 2)) + (-3 * (i ^ 2) * (m ^ 2)) + (-3 * (i ^ 3) * (m ^ 2)) + (2 * d * (m ^ 2)) + (2 * m * (i ^ 2)) + (3 * d * m) + (3 * i * m) + (7 * (d ^ 2) * (i ^ 3)) + (9 * d * (i ^ 3)) + (11 * d * (i ^ 2)) + (-5 * i * (d ^ 2) * (m ^ 2)) + (-4 * i * m * (d ^ 2)) + (-4 * i * m * (d ^ 3)) + (2 * m * (d ^ 2) * (i ^ 2)) + (4 * d * m * (i ^ 3)) + (7 * d * (i ^ 2) * (m ^ 2)) + (8 * d * i * (m ^ 2)) + (11 * d * i * m) + (13 * d * m * (i ^ 2)))

def recurrencePd (m d i : ℚ) : ℚ := ((d ^ 3) + (-1 * d) + (-9 * (i ^ 4)) + (3 * i) + (5 * (i ^ 3)) + (9 * (i ^ 2)) + (i * (d ^ 4)) + (m * (d ^ 4)) + ((d ^ 3) * (m ^ 2)) + (-1 * d * (m ^ 2)) + (-1 * m * (d ^ 2)) + (-17 * (d ^ 2) * (i ^ 2)) + (-6 * i * (d ^ 2)) + (-5 * (d ^ 3) * (i ^ 2)) + (-3 * d * i) + (-3 * d * (i ^ 4)) + (-3 * m * (i ^ 4)) + (-3 * (i ^ 3) * (m ^ 2)) + (-2 * d * m) + (-2 * m * (i ^ 3)) + (2 * m * (d ^ 3)) + (3 * i * (d ^ 3)) + (3 * i * (m ^ 2)) + (4 * (i ^ 2) * (m ^ 2)) + (6 * d * (i ^ 2)) + (6 * i * m) + (7 * (d ^ 2) * (i ^ 3)) + (11 * m * (i ^ 2)) + (25 * d * (i ^ 3)) + (-12 * i * m * (d ^ 2)) + (-5 * i * (d ^ 2) * (m ^ 2)) + (-4 * i * m * (d ^ 3)) + (-2 * d * i * m) + (-2 * d * i * (m ^ 2)) + (2 * m * (d ^ 2) * (i ^ 2)) + (4 * d * m * (i ^ 3)) + (7 * d * (i ^ 2) * (m ^ 2)) + (16 * d * m * (i ^ 2)))

theorem recurrenceRm_factored (m d i : ℚ) : recurrenceRm m d i =
    (i+2)*(m+1)*(d-i-2)*(d-i+1)*(d+m+3)*recurrencePm m d i /
      (4*signQuartic d i*(d+m+1)*(i+m)*(i+m+1)*(i+m+2)*(d-i+m+1)) := by
  unfold recurrenceRm recurrenceRmN recurrenceRmD recurrencePm signQuartic
  congr 1 <;> ring

theorem recurrenceRd_factored (m d i : ℚ) : recurrenceRd m d i =
    (i+2)*m*(d-i+2)*(d+m+3)*recurrencePd m d i /
      (4*signQuartic (d+1) i*(d+m+1)*(i+m)*(i+m+1)*(d-i+m+1)) := by
  unfold recurrenceRd recurrenceRdN recurrenceRdD recurrencePd signQuartic
  congr 1 <;> ring

theorem recurrenceQd_factored (m d i : ℚ) : recurrenceQd m d i =
    (d-2*i)*(d-i+2)*signQuartic d i*(d+m+3) /
      ((d-i-2)*signQuartic (d+1) i*(d+m+1)*(d-i+m+1)) := by
  unfold recurrenceQd recurrenceQdN recurrenceQdD signQuartic
  congr 1 <;> ring

end SparsePaving
