-- Generated from spkl.tex by tools/generate_recurrence_certificates.py.
-- These are the displayed rational functions, not assumed recurrences.
import SparsePaving.RationalSigns

namespace SparsePaving

def recurrenceQdN (m d i : ℚ) : ℚ :=
  ((d + (-2 * i)) * (2 + d + (-1 * i)) * (3 + d + m) * (-2 + (d ^ 2) + (d ^ 4) + (-6 * i) + (-6 * (i ^ 2)) + (-3 * (d ^ 3)) + (2 * (i ^ 3)) + (3 * d) + (3 * (i ^ 4)) + (-10 * d * (i ^ 3)) + (-9 * d * (i ^ 2)) + (-6 * i * (d ^ 3)) + (4 * d * i) + (10 * i * (d ^ 2)) + (12 * (d ^ 2) * (i ^ 2))))

def recurrenceQdD (m d i : ℚ) : ℚ :=
  ((1 + d + m) * (-2 + d + (-1 * i)) * (1 + d + m + (-1 * i)) * ((d ^ 3) + (d ^ 4) + (-8 * (i ^ 3)) + (-3 * (i ^ 2)) + (-2 * (d ^ 2)) + (2 * i) + (3 * (i ^ 4)) + (-10 * d * (i ^ 3)) + (-8 * i * (d ^ 2)) + (-6 * i * (d ^ 3)) + (6 * d * i) + (12 * (d ^ 2) * (i ^ 2)) + (15 * d * (i ^ 2))))

def recurrenceRdN (m d i : ℚ) : ℚ :=
  (m * (2 + i) * (2 + d + (-1 * i)) * (3 + d + m) * ((d ^ 3) + (-1 * d) + (-9 * (i ^ 4)) + (3 * i) + (5 * (i ^ 3)) + (9 * (i ^ 2)) + (i * (d ^ 4)) + (m * (d ^ 4)) + ((d ^ 3) * (m ^ 2)) + (-1 * d * (m ^ 2)) + (-1 * m * (d ^ 2)) + (-17 * (d ^ 2) * (i ^ 2)) + (-6 * i * (d ^ 2)) + (-5 * (d ^ 3) * (i ^ 2)) + (-3 * d * i) + (-3 * d * (i ^ 4)) + (-3 * m * (i ^ 4)) + (-3 * (i ^ 3) * (m ^ 2)) + (-2 * d * m) + (-2 * m * (i ^ 3)) + (2 * m * (d ^ 3)) + (3 * i * (d ^ 3)) + (3 * i * (m ^ 2)) + (4 * (i ^ 2) * (m ^ 2)) + (6 * d * (i ^ 2)) + (6 * i * m) + (7 * (d ^ 2) * (i ^ 3)) + (11 * m * (i ^ 2)) + (25 * d * (i ^ 3)) + (-12 * i * m * (d ^ 2)) + (-5 * i * (d ^ 2) * (m ^ 2)) + (-4 * i * m * (d ^ 3)) + (-2 * d * i * m) + (-2 * d * i * (m ^ 2)) + (2 * m * (d ^ 2) * (i ^ 2)) + (4 * d * m * (i ^ 3)) + (7 * d * (i ^ 2) * (m ^ 2)) + (16 * d * m * (i ^ 2))))

def recurrenceRdD (m d i : ℚ) : ℚ :=
  ((i + m) * (1 + d + m) * (1 + i + m) * (1 + d + m + (-1 * i)) * ((-32 * (i ^ 3)) + (-12 * (i ^ 2)) + (-8 * (d ^ 2)) + (4 * (d ^ 3)) + (4 * (d ^ 4)) + (8 * i) + (12 * (i ^ 4)) + (-40 * d * (i ^ 3)) + (-32 * i * (d ^ 2)) + (-24 * i * (d ^ 3)) + (24 * d * i) + (48 * (d ^ 2) * (i ^ 2)) + (60 * d * (i ^ 2))))

def recurrenceRmN (m d i : ℚ) : ℚ :=
  ((1 + m) * (2 + i) * (1 + d + (-1 * i)) * (-2 + d + (-1 * i)) * (3 + d + m) * ((-3 * (i ^ 4)) + (2 * (i ^ 3)) + (4 * i) + (9 * (i ^ 2)) + (d * i) + (i * (d ^ 4)) + (m * (d ^ 4)) + ((d ^ 3) * (m ^ 2)) + (-1 * i * (d ^ 3)) + (-1 * m * (d ^ 3)) + (-5 * i * (d ^ 2)) + (-5 * (d ^ 3) * (i ^ 2)) + (-4 * m * (i ^ 3)) + (-3 * d * (i ^ 4)) + (-3 * m * (d ^ 2)) + (-3 * m * (i ^ 4)) + (-3 * (d ^ 2) * (i ^ 2)) + (-3 * (d ^ 2) * (m ^ 2)) + (-3 * (i ^ 2) * (m ^ 2)) + (-3 * (i ^ 3) * (m ^ 2)) + (2 * d * (m ^ 2)) + (2 * m * (i ^ 2)) + (3 * d * m) + (3 * i * m) + (7 * (d ^ 2) * (i ^ 3)) + (9 * d * (i ^ 3)) + (11 * d * (i ^ 2)) + (-5 * i * (d ^ 2) * (m ^ 2)) + (-4 * i * m * (d ^ 2)) + (-4 * i * m * (d ^ 3)) + (2 * m * (d ^ 2) * (i ^ 2)) + (4 * d * m * (i ^ 3)) + (7 * d * (i ^ 2) * (m ^ 2)) + (8 * d * i * (m ^ 2)) + (11 * d * i * m) + (13 * d * m * (i ^ 2))))

def recurrenceRmD (m d i : ℚ) : ℚ :=
  ((i + m) * (1 + d + m) * (1 + i + m) * (2 + i + m) * (1 + d + m + (-1 * i)) * (-8 + (-24 * i) + (-24 * (i ^ 2)) + (-12 * (d ^ 3)) + (4 * (d ^ 2)) + (4 * (d ^ 4)) + (8 * (i ^ 3)) + (12 * d) + (12 * (i ^ 4)) + (-40 * d * (i ^ 3)) + (-36 * d * (i ^ 2)) + (-24 * i * (d ^ 3)) + (16 * d * i) + (40 * i * (d ^ 2)) + (48 * (d ^ 2) * (i ^ 2))))

def recurrenceQmN (m d _i : ℚ) : ℚ :=
  ((1 + m) * (3 + d + m))

def recurrenceQmD (m d i : ℚ) : ℚ :=
  ((1 + d + m) * (1 + d + m + (-1 * i)))

def recurrenceQd (m d i : ℚ) : ℚ :=
  recurrenceQdN m d i / recurrenceQdD m d i

def recurrenceRd (m d i : ℚ) : ℚ :=
  recurrenceRdN m d i / recurrenceRdD m d i

def recurrenceQm (m d i : ℚ) : ℚ :=
  recurrenceQmN m d i / recurrenceQmD m d i

def recurrenceRm (m d i : ℚ) : ℚ :=
  recurrenceRmN m d i / recurrenceRmD m d i

end SparsePaving
