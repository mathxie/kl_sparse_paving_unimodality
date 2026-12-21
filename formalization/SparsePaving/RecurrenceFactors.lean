import SparsePaving.RecurrenceCoefficients
import SparsePaving.Quartic

namespace SparsePaving

def recurrenceP3 (m d i : ℚ) : ℚ := ((-3 * (i ^ 4)) + (2 * (i ^ 3)) + (4 * i) + (9 * (i ^ 2)) + (d * i) + (i * (d ^ 4)) + (m * (d ^ 4)) + ((d ^ 3) * (m ^ 2)) + (-1 * i * (d ^ 3)) + (-1 * m * (d ^ 3)) + (-5 * i * (d ^ 2)) + (-5 * (d ^ 3) * (i ^ 2)) + (-4 * m * (i ^ 3)) + (-3 * d * (i ^ 4)) + (-3 * m * (d ^ 2)) + (-3 * m * (i ^ 4)) + (-3 * (d ^ 2) * (i ^ 2)) + (-3 * (d ^ 2) * (m ^ 2)) + (-3 * (i ^ 2) * (m ^ 2)) + (-3 * (i ^ 3) * (m ^ 2)) + (2 * d * (m ^ 2)) + (2 * m * (i ^ 2)) + (3 * d * m) + (3 * i * m) + (7 * (d ^ 2) * (i ^ 3)) + (9 * d * (i ^ 3)) + (11 * d * (i ^ 2)) + (-5 * i * (d ^ 2) * (m ^ 2)) + (-4 * i * m * (d ^ 2)) + (-4 * i * m * (d ^ 3)) + (2 * m * (d ^ 2) * (i ^ 2)) + (4 * d * m * (i ^ 3)) + (7 * d * (i ^ 2) * (m ^ 2)) + (8 * d * i * (m ^ 2)) + (11 * d * i * m) + (13 * d * m * (i ^ 2)))

def recurrenceP1 (m d i : ℚ) : ℚ := ((d ^ 3) + (-1 * d) + (-9 * (i ^ 4)) + (3 * i) + (5 * (i ^ 3)) + (9 * (i ^ 2)) + (i * (d ^ 4)) + (m * (d ^ 4)) + ((d ^ 3) * (m ^ 2)) + (-1 * d * (m ^ 2)) + (-1 * m * (d ^ 2)) + (-17 * (d ^ 2) * (i ^ 2)) + (-6 * i * (d ^ 2)) + (-5 * (d ^ 3) * (i ^ 2)) + (-3 * d * i) + (-3 * d * (i ^ 4)) + (-3 * m * (i ^ 4)) + (-3 * (i ^ 3) * (m ^ 2)) + (-2 * d * m) + (-2 * m * (i ^ 3)) + (2 * m * (d ^ 3)) + (3 * i * (d ^ 3)) + (3 * i * (m ^ 2)) + (4 * (i ^ 2) * (m ^ 2)) + (6 * d * (i ^ 2)) + (6 * i * m) + (7 * (d ^ 2) * (i ^ 3)) + (11 * m * (i ^ 2)) + (25 * d * (i ^ 3)) + (-12 * i * m * (d ^ 2)) + (-5 * i * (d ^ 2) * (m ^ 2)) + (-4 * i * m * (d ^ 3)) + (-2 * d * i * m) + (-2 * d * i * (m ^ 2)) + (2 * m * (d ^ 2) * (i ^ 2)) + (4 * d * m * (i ^ 3)) + (7 * d * (i ^ 2) * (m ^ 2)) + (16 * d * m * (i ^ 2)))

theorem recurrenceR3_factored (m d i : ℚ) : recurrenceR3 m d i =
    (i+2)*(m+1)*(d-i-2)*(d-i+1)*(d+m+3)*recurrenceP3 m d i /
      (4*signQuartic d i*(d+m+1)*(i+m)*(i+m+1)*(i+m+2)*(d-i+m+1)) := by
  unfold recurrenceR3 recurrenceR3N recurrenceR3D recurrenceP3 signQuartic
  congr 1 <;> ring

theorem recurrenceR1_factored (m d i : ℚ) : recurrenceR1 m d i =
    (i+2)*m*(d-i+2)*(d+m+3)*recurrenceP1 m d i /
      (4*signQuartic (d+1) i*(d+m+1)*(i+m)*(i+m+1)*(d-i+m+1)) := by
  unfold recurrenceR1 recurrenceR1N recurrenceR1D recurrenceP1 signQuartic
  congr 1 <;> ring

theorem recurrenceQ1_factored (m d i : ℚ) : recurrenceQ1 m d i =
    (d-2*i)*(d-i+2)*signQuartic d i*(d+m+3) /
      ((d-i-2)*signQuartic (d+1) i*(d+m+1)*(d-i+m+1)) := by
  unfold recurrenceQ1 recurrenceQ1N recurrenceQ1D signQuartic
  congr 1 <;> ring

end SparsePaving
