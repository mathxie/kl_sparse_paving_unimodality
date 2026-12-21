-- Generated from current spkl.tex by tools/generate_manuscript_boundary.py.
-- Every proposed identity and sign certificate is rechecked by the Lean kernel.
import SparsePaving.NormalizedRecurrenceM
import SparsePaving.ManuscriptBoundaryShape

namespace SparsePaving
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def boundaryThetaMinus (d m : ℚ) : ℚ := (m+d+2)/(2*(d+1))
def boundaryThetaPlus (d m : ℚ) : ℚ := (m+d+2)/(2*(m+1))
def boundaryLambda (i m : ℚ) : ℚ := (((2 * i) + (2 * m)) * (1 + i + m) * (-2 + (3 * i) + (8 * (i ^ 2))) * (2 + i + m) * (2 + m + (2 * i)) * (2 + m + (3 * i)))

def boundaryP0 (i : ℚ) : ℚ := (i * ((1 + i) ^ 2) * (2 + i) * (-22 + (-15 * i) + (60 * (i ^ 3)) + (64 * (i ^ 2))))

def boundaryP1 (i : ℚ) : ℚ := ((1 + i) * (4 + (i * (-58 + (274 * (i ^ 3)))) + ((i ^ 2) * (-152 + (326 * (i ^ 3)))) + ((i ^ 3) * (-19 + (108 * (i ^ 3))))))

def boundaryP2 (i : ℚ) : ℚ := (6 + (i * (-1 + (-221 * (i ^ 2)) + (108 * (i ^ 4)))) + ((i ^ 2) * (-102 + (-96 * (i ^ 2)) + (72 * (i ^ 4)))))

def boundaryP3 (i : ℚ) : ℚ := ((1 + i) * (2 + (-70 * (i ^ 3)) + (-44 * (i ^ 2)) + (12 * (i ^ 4)) + (13 * i)))

def boundaryP4 (i : ℚ) : ℚ := (-2 * i * (-2 + (3 * i) + (8 * (i ^ 2))))

def boundaryPhi (i m : ℚ) : ℚ :=
  boundaryQuartic (boundaryP0 i) (boundaryP1 i) (boundaryP2 i) (boundaryP3 i) (boundaryP4 i) m

def boundaryS (i m : ℚ) : ℚ := ((-122 * (i ^ 6)) + (-80 * (i ^ 2)) + (-56 * i) + (-48 * (i ^ 7)) + (70 * (i ^ 5)) + (178 * (i ^ 3)) + (346 * (i ^ 4)) + (m * (-8 + (-112 * i) + (-60 * (i ^ 2)) + (-52 * (i ^ 6)) + (14 * (i ^ 5)) + (347 * (i ^ 3)) + (369 * (i ^ 4)) + (m * (-16 + (-60 * i) + (30 * (i ^ 5)) + (36 * (i ^ 6)) + (44 * (i ^ 2)) + (56 * (i ^ 4)) + (159 * (i ^ 3)) + (m * (-10 + (-4 * (i ^ 4)) + (-3 * i) + (24 * (i ^ 5)) + (35 * (i ^ 2)) + (m * (-2 + (-6 * (i ^ 3)) + (3 * i) + (4 * (i ^ 2)) + (4 * (i ^ 4)))))))))))

def boundaryS0 (i : ℚ) : ℚ := ((6 + (12 * i)) * (-6 + (10 * (i ^ 6)) + (108 * (i ^ 7)) + (338 * (i ^ 4)) + (i * (-65 + (44 * (i ^ 4)))) + ((i ^ 2) * (-81 + (192 * i)))))

def boundaryS1 (i : ℚ) : ℚ := (-78 + (308 * (i ^ 6)) + (1296 * (i ^ 7)) + (2924 * (i ^ 4)) + (i * (-577 + (338 * (i ^ 4)))) + ((i ^ 2) * (-643 + (1706 * i))))

def boundaryS2 (i : ℚ) : ℚ := (-58 + (68 * (i ^ 4)) + (744 * (i ^ 3)) + (i * (-213 + (146 * i))) + ((i ^ 5) * (-114 + (468 * i))))

def boundaryS3 (i : ℚ) : ℚ := (-18 + (24 * (i ^ 3)) + (3 * i * (-5 + (29 * i))) + (3 * (i ^ 4) * (-20 + (24 * i))))

def boundaryS4 (i : ℚ) : ℚ := ((-1 + (2 * i)) * (2 + i + (2 * (i ^ 2) * (-1 + i))))

theorem boundaryPhi_at_two (i : ℚ) :
    boundaryPhi i 2 = ((2 + i) * (24 + (2 * i) + (453 * (i ^ 4)) + ((i ^ 2) * (-657 + (908 * (i ^ 3)))) + ((i ^ 3) * (-886 + (276 * (i ^ 3)))))) := by
  unfold boundaryPhi boundaryQuartic boundaryP0 boundaryP1 boundaryP2 boundaryP3 boundaryP4
  ring

theorem boundaryPhi_at_three_i (i : ℚ) :
    boundaryPhi i (3*i) = (4 * i * (1 + (2 * i)) * (1 + (3 * i)) * (-8 + (-67 * (i ^ 4)) + (-50 * (i ^ 3)) + (-22 * i) + (3 * (i ^ 2)) + (54 * (i ^ 5)))) := by
  unfold boundaryPhi boundaryQuartic boundaryP0 boundaryP1 boundaryP2 boundaryP3 boundaryP4
  ring

theorem boundaryS_translate (i y : ℚ) :
    boundaryS i (3*i+1+y) = boundaryS0 i + boundaryS1 i*y +
      boundaryS2 i*y^2 + boundaryS3 i*y^3 + boundaryS4 i*y^4 := by
  unfold boundaryS boundaryS0 boundaryS1 boundaryS2 boundaryS3 boundaryS4
  ring

theorem boundaryP1_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryP1 i := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryP1 i = (62568 + (a * (184926 + (a * (229620 + (a * (155789 + (a * (62535 + (a * (14880 + (a * (1946 + (108 * a)))))))))))))) := by
    dsimp [a]
    unfold boundaryP1
    ring
  rw [he]
  positivity

theorem boundaryP2_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryP2 i := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryP2 i = (4356 + (a * (16331 + (a * (22188 + (a * (14851 + (a * (5304 + (a * (972 + (72 * a)))))))))))) := by
    dsimp [a]
    unfold boundaryP2
    ring
  rw [he]
  positivity

theorem boundaryP4_neg (i : ℚ) (hi : 2 ≤ i) : 0 < -boundaryP4 i := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : -boundaryP4 i = (144 + (a * (212 + (a * (102 + (16 * a)))))) := by
    dsimp [a]
    unfold boundaryP4
    ring
  rw [he]
  positivity

theorem boundaryPhi_two_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryPhi i 2 := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryPhi i 2 = (177120 + (a * (551760 + (a * (701986 + (a * (476651 + (a * (187590 + (a * (42973 + (a * (5324 + (276 * a)))))))))))))) := by
    dsimp [a]
    unfold boundaryPhi boundaryQuartic boundaryP0 boundaryP1 boundaryP2 boundaryP3 boundaryP4
    ring
  rw [he]
  positivity

theorem boundaryPhi_three_i_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryPhi i (3*i) := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryPhi i (3*i) = (60480 + (a * (518832 + (a * (1294176 + (a * (1601108 + (a * (1151612 + (a * (507172 + (a * (135436 + (a * (20208 + (1296 * a)))))))))))))))) := by
    dsimp [a]
    unfold boundaryPhi boundaryQuartic boundaryP0 boundaryP1 boundaryP2 boundaryP3 boundaryP4
    ring
  rw [he]
  positivity

theorem boundaryS0_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryS0 i := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryS0 i = (670680 + (a * (2264922 + (a * (3429030 + (a * (3054228 + (a * (1749372 + (a * (656496 + (a * (156492 + (a * (21504 + (1296 * a)))))))))))))))) := by
    dsimp [a]
    unfold boundaryS0
    ring
  rw [he]
  positivity

theorem boundaryS1_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryS1 i := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryS1 i = (253044 + (a * (777675 + (a * (1051641 + (a * (813658 + (a * (387664 + (a * (112898 + (a * (18452 + (1296 * a)))))))))))))) := by
    dsimp [a]
    unfold boundaryS1
    ring
  rw [he]
  positivity

theorem boundaryS2_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryS2 i := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryS2 i = (33444 + (a * (92211 + (a * (109442 + (a * (71608 + (a * (27008 + (a * (5502 + (468 * a)))))))))))) := by
    dsimp [a]
    unfold boundaryS2
    ring
  rw [he]
  positivity

theorem boundaryS3_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryS3 i := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryS3 i = (1836 + (a * (4461 + (a * (4551 + (a * (2424 + (a * (660 + (72 * a)))))))))) := by
    dsimp [a]
    unfold boundaryS3
    ring
  rw [he]
  positivity

theorem boundaryS4_pos (i : ℚ) (hi : 2 ≤ i) : 0 < boundaryS4 i := by
  let a := i-2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he : boundaryS4 i = (36 + (a * (75 + (a * (64 + (a * (26 + (4 * a)))))))) := by
    dsimp [a]
    unfold boundaryS4
    ring
  rw [he]
  positivity

theorem boundaryLambda_pos (i m : ℚ) (hi : 2 ≤ i) (hm : 2 ≤ m) :
    0 < boundaryLambda i m := by
  have hi0 : 0 < i := by linarith
  have hm0 : 0 < m := by linarith
  have hq : 0 < 8*i^2+3*i-2 := by nlinarith [sq_nonneg i]
  have he : boundaryLambda i m =
      2*(i+m)*(i+m+1)*(i+m+2)*(2*i+m+2)*(3*i+m+2)*(8*i^2+3*i-2) := by
    unfold boundaryLambda
    ring
  rw [he]
  positivity

theorem boundary_signQuartic (i : ℚ) :
    signQuartic (3*i+1) i = -i*(8*i^2+3*i-2) := by
  unfold signQuartic
  ring

theorem boundary_residual_left (i m : ℚ) (hi : 2 ≤ i) (hm : 2 ≤ m) :
    recurrenceQm m (3*i+1) i * boundaryThetaMinus (3*i+1) m +
      recurrenceRm m (3*i+1) i - boundaryThetaMinus (3*i+1) (m+1) =
    (3*i+m+4)*boundaryPhi i m/((3*i+2)*boundaryLambda i m) := by
  have hi0 : 0 < i := by linarith
  have hq : 0 < 8*i^2+3*i-2 := by nlinarith [sq_nonneg i]
  rw [recurrenceRm_factored, boundary_signQuartic]
  unfold recurrenceQm recurrenceQmN recurrenceQmD recurrencePm boundaryThetaMinus boundaryPhi boundaryLambda
  unfold boundaryQuartic boundaryP0 boundaryP1 boundaryP2 boundaryP3 boundaryP4
  field_simp (disch := first | positivity | linarith only [hi, hm, hq])
  ring

theorem boundary_residual_right (i m : ℚ) (hi : 2 ≤ i) (hm : 2 ≤ m) :
    recurrenceQm m (3*i+1) i * boundaryThetaPlus (3*i+1) m +
      recurrenceRm m (3*i+1) i - boundaryThetaPlus (3*i+1) (m+1) =
    (3*i+m+4)*boundaryS i m/((m+2)*boundaryLambda i m) := by
  have hi0 : 0 < i := by linarith
  have hq : 0 < 8*i^2+3*i-2 := by nlinarith [sq_nonneg i]
  rw [recurrenceRm_factored, boundary_signQuartic]
  unfold recurrenceQm recurrenceQmN recurrenceQmD recurrencePm boundaryThetaPlus boundaryS boundaryLambda
  field_simp (disch := first | positivity | linarith only [hi, hm, hq])
  ring

end SparsePaving
