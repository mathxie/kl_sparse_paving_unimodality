import SparsePaving.BaseCases

/-! All branches of Lemmas `lem:b-base-m2` and `lem:b-base-m3`, including
the exceptional-line identities that are not needed by the global induction. -/
namespace SparsePaving
set_option maxHeartbeats 4000000

theorem manuscript_baseB2_critical_formula (i : ℚ) (hi : 1 ≤ i) :
    baseB2 (3*i+2) i = -(2*i^3+4*i^2+3*i+3)/((i+1)*(i+3)) := by
  unfold baseB2 baseNumerator2 baseDenominator2
  have hQ : signQuartic (3*i+2) i = 3*i*(i+1) := by unfold signQuartic; ring
  rw [hQ]
  field_simp (disch := linarith only [hi])
  ring

theorem manuscript_baseB2_boundary_formula (i : ℚ) (hi : 1 ≤ i) :
    baseB2 (3*i+3) i =
      3*((3*i+3)+4)*((3*i+3)+9)*(2*(3*i+3)-3)*(2*(3*i+3)+3) /
        (((3*i+3)+6)*(2*(3*i+3)+9)*(8*(3*i+3)^2+3*(3*i+3)-9)) := by
  have hQ : signQuartic (3*i+3) i = (i+2)*(8*i^2+17*i+8) := by
    unfold signQuartic
    ring
  have hpos : 0 < 8*i^2+17*i+8 := by nlinarith [sq_nonneg i]
  have hpos' : 0 < 8*(3*i+3)^2+3*(3*i+3)-9 := by nlinarith [sq_nonneg i]
  unfold baseB2 baseNumerator2 baseDenominator2
  rw [hQ]
  field_simp (disch := linarith only [hi, hpos, hpos'])
  ring

theorem manuscript_b2_critical_formula (i : ℕ) (hi : 1 ≤ i) :
    normalizedDifference 2 (3*i+2) i =
      -(2*(i : ℚ)^3+4*i^2+3*i+3)/((i+1)*(i+3)) := by
  rw [normalizedDifference_two _ _ hi (by omega)]
  push_cast
  exact manuscript_baseB2_critical_formula i (by exact_mod_cast hi)

theorem manuscript_b2_critical_neg (i : ℕ) (hi : 1 ≤ i) :
    normalizedDifference 2 (3*i+2) i < 0 := by
  rw [manuscript_b2_critical_formula i hi]
  apply div_neg_of_neg_of_pos
  · have hp : 0 < 2*(i : ℚ)^3+4*i^2+3*i+3 := by positivity
    linarith only [hp]
  · positivity

/-- The rank-variable expression displayed on the line `d = 3i+3`. -/
theorem manuscript_b2_boundary_formula (d i : ℕ) (hi : 1 ≤ i) (hd : d = 3*i+3) :
    normalizedDifference 2 d i =
      3*((d : ℚ)+4)*(d+9)*(2*d-3)*(2*d+3) /
        ((d+6)*(2*d+9)*(8*d^2+3*d-9)) := by
  subst d
  rw [normalizedDifference_two _ _ hi (by omega)]
  push_cast
  exact manuscript_baseB2_boundary_formula i (by exact_mod_cast hi)

theorem manuscript_b2_boundary_gap (d i : ℕ) (hi : 1 ≤ i) (hd : d = 3*i+3) :
    1-normalizedDifference 2 d i =
      2*((d : ℚ)+3)*(2*d^3+3*d^2+27*d+81) /
        ((d+6)*(2*d+9)*(8*d^2+3*d-9)) := by
  rw [manuscript_b2_boundary_formula d i hi hd]
  have hdQ : (6 : ℚ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
  have hpos : 0 < 8*(d : ℚ)^2+3*d-9 := by nlinarith [sq_nonneg (d : ℚ)]
  field_simp (disch := linarith only [hdQ, hpos])
  ring

theorem manuscript_b2_boundary_interval (i : ℕ) (hi : 1 ≤ i) :
    0 < normalizedDifference 2 (3*i+3) i ∧
      normalizedDifference 2 (3*i+3) i < 1 := by
  let d := 3*i+3
  have hd : d = 3*i+3 := rfl
  have hdQ : (6 : ℚ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
  have hpos : 0 < 8*(d : ℚ)^2+3*d-9 := by nlinarith [sq_nonneg (d : ℚ)]
  have hden : 0 < ((d : ℚ)+6)*(2*d+9)*(8*d^2+3*d-9) := by positivity
  have hlo : 0 < normalizedDifference 2 d i := by
    rw [manuscript_b2_boundary_formula d i hi hd]
    apply div_pos _ hden
    have ht : 0 < 2*(d : ℚ)-3 := by linarith
    positivity
  have hgap : 0 < 1-normalizedDifference 2 d i := by
    rw [manuscript_b2_boundary_gap d i hi hd]
    exact div_pos (by positivity) hden
  exact ⟨hlo, by linarith only [hgap]⟩

theorem manuscript_baseB3_critical_formula (i : ℚ) (hi : 1 ≤ i) :
    baseB3 (3*i+2) i =
      -(3*i+7)*(2*i^4+5*i^3+4*i^2-2*i+6) /
        ((i+1)*(i+3)*(i+4)*(2*i+5)) := by
  have hQ : signQuartic (3*i+2) i = 3*i*(i+1) := by unfold signQuartic; ring
  unfold baseB3 baseNumerator3 baseDenominator3
  rw [hQ]
  field_simp (disch := linarith only [hi])
  ring

/-- The quartic is positive after the manuscript's translation `i=z+1`. -/
theorem manuscript_b3_critical_quartic_pos (i : ℚ) (hi : 1 ≤ i) :
    0 < 2*i^4+5*i^3+4*i^2-2*i+6 := by
  have hz : 0 ≤ i-1 := by linarith only [hi]
  have he : 2*i^4+5*i^3+4*i^2-2*i+6 =
      2*(i-1)^4+13*(i-1)^3+31*(i-1)^2+29*(i-1)+15 := by ring
  rw [he]
  positivity

theorem manuscript_b3_critical_formula (i : ℕ) (hi : 1 ≤ i) :
    normalizedDifference 3 (3*i+2) i =
      -(3*(i : ℚ)+7)*(2*i^4+5*i^3+4*i^2-2*i+6) /
        ((i+1)*(i+3)*(i+4)*(2*i+5)) := by
  rw [normalizedDifference_three _ _ hi (by omega)]
  push_cast
  exact manuscript_baseB3_critical_formula i (by exact_mod_cast hi)

theorem manuscript_b3_critical_neg (i : ℕ) (hi : 1 ≤ i) :
    normalizedDifference 3 (3*i+2) i < 0 := by
  rw [manuscript_b3_critical_formula i hi]
  apply div_neg_of_neg_of_pos
  · have hiQ : (1 : ℚ) ≤ i := by exact_mod_cast hi
    exact mul_neg_of_neg_of_pos (by linarith only [hiQ])
      (manuscript_b3_critical_quartic_pos i hiQ)
  · positivity

/-- The three branches of the corank-two lemma, on its full domain. -/
theorem manuscript_base_two_all (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    (d = 3*i+2 → normalizedDifference 2 d i < 0) ∧
    (d = 3*i+3 → 0 < normalizedDifference 2 d i ∧ normalizedDifference 2 d i < 1) ∧
    (d ≠ 3*i+2 → d ≠ 3*i+3 → 1 < normalizedDifference 2 d i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst d
    exact manuscript_b2_critical_neg i hi
  · intro he
    subst d
    exact manuscript_b2_boundary_interval i hi
  · intro he2 he3
    by_cases hlow : d ≤ 3*i+1
    · exact base_two_decreasing d i hlow hd
    · exact base_two_increasing d i hi (by omega)

/-- The two branches of the corank-three lemma, on its full domain. -/
theorem manuscript_base_three_all (d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    (d = 3*i+2 → normalizedDifference 3 d i < 0) ∧
    (d ≠ 3*i+2 → 1 < normalizedDifference 3 d i) := by
  refine ⟨?_, ?_⟩
  · intro he
    subst d
    exact manuscript_b3_critical_neg i hi
  · intro he
    by_cases hlow : d ≤ 3*i+1
    · exact base_three_decreasing d i hlow hd
    · exact base_three_increasing d i hi (by omega)

end SparsePaving
