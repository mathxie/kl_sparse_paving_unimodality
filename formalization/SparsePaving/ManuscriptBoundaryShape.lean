import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The quartic shape argument in Lemma `lem:boundary-pairs`.  The endpoint inequality follows
from the monotonicity of the derivative divided by x^2 and the mean value
theorem. The final rational statement is obtained by casting to the reals. -/
namespace SparsePaving

def boundaryQuartic (p₀ p₁ p₂ p₃ p₄ x : ℚ) : ℚ :=
  p₀ + p₁*x + p₂*x^2 + p₃*x^3 + p₄*x^4

theorem boundaryQuartic_interpolation (p₀ p₁ p₂ p₃ p₄ a b x : ℚ) :
    (b^3-a^3)*boundaryQuartic p₀ p₁ p₂ p₃ p₄ x -
      ((b^3-x^3)*boundaryQuartic p₀ p₁ p₂ p₃ p₄ a +
       (x^3-a^3)*boundaryQuartic p₀ p₁ p₂ p₃ p₄ b) =
    (x-a)*(b-x)*(b-a) *
      (p₁*(a+b+x) + p₂*(a*b+a*x+b*x) -
       p₄*(a^2*b^2+a^2*b*x+a^2*x^2+a*b^2*x+a*b*x^2+b^2*x^2)) := by
  unfold boundaryQuartic
  ring

/-- The real polynomial used for the derivative argument in Lemma `lem:boundary-pairs`. -/
def boundaryQuarticReal (p₀ p₁ p₂ p₃ p₄ x : ℝ) : ℝ :=
  p₀+p₁*x+p₂*x^2+p₃*x^3+p₄*x^4

theorem boundaryQuarticReal_hasDerivAt (p₀ p₁ p₂ p₃ p₄ x : ℝ) :
    HasDerivAt (boundaryQuarticReal p₀ p₁ p₂ p₃ p₄)
      (p₁+2*p₂*x+3*p₃*x^2+4*p₄*x^3) x := by
  unfold boundaryQuarticReal
  convert! ((((hasDerivAt_const x p₀).add ((hasDerivAt_id x).const_mul p₁)).add
    ((hasDerivAt_pow 2 x).const_mul p₂)).add
    ((hasDerivAt_pow 3 x).const_mul p₃)).add
    ((hasDerivAt_pow 4 x).const_mul p₄) using 1
  ring

theorem boundaryQuarticReal_derivative_quotient (p₁ p₂ p₃ p₄ x : ℝ) (hx : 0 < x) :
    (p₁+2*p₂*x+3*p₃*x^2+4*p₄*x^3)/x^2 =
      p₁/x^2+2*p₂/x+3*p₃+4*p₄*x := by
  field_simp

/-- The weak coefficient signs suffice for a nonincreasing derivative quotient. -/
theorem boundaryQuarticReal_derivative_quotient_antitone
    (p₁ p₂ p₃ p₄ x y : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₄ : p₄ ≤ 0)
    (hx : 0 < x) (hxy : x ≤ y) :
    (p₁+2*p₂*y+3*p₃*y^2+4*p₄*y^3)/y^2 ≤
      (p₁+2*p₂*x+3*p₃*x^2+4*p₄*x^3)/x^2 := by
  have hy : 0 < y := hx.trans_le hxy
  rw [boundaryQuarticReal_derivative_quotient _ _ _ _ _ hx,
    boundaryQuarticReal_derivative_quotient _ _ _ _ _ hy]
  have hxy2 : x^2 ≤ y^2 := by gcongr
  have h1 : p₁/y^2 ≤ p₁/x^2 :=
    div_le_div_of_nonneg_left hp₁ (sq_pos_of_pos hx) hxy2
  have h2 : 2*p₂/y ≤ 2*p₂/x :=
    div_le_div_of_nonneg_left (by positivity) hx hxy
  have h4 : 4*p₄*y ≤ 4*p₄*x := by nlinarith
  linarith

/-- A nonpositive interior value with two positive endpoints would force the
normalized derivative to increase, by applying the mean value theorem twice. -/
theorem boundaryQuarticReal_pos_of_endpoints (p₀ p₁ p₂ p₃ p₄ a b x : ℝ)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₄ : p₄ ≤ 0)
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hPa : 0 < boundaryQuarticReal p₀ p₁ p₂ p₃ p₄ a)
    (hPb : 0 < boundaryQuarticReal p₀ p₁ p₂ p₃ p₄ b) :
    0 < boundaryQuarticReal p₀ p₁ p₂ p₃ p₄ x := by
  by_cases hxa : x = a
  · simpa only [hxa] using hPa
  by_cases hxb' : x = b
  · simpa only [hxb'] using hPb
  have hax' : a < x := lt_of_le_of_ne hax (Ne.symm hxa)
  have hxb'' : x < b := lt_of_le_of_ne hxb hxb'
  by_contra hpos
  have hPx : boundaryQuarticReal p₀ p₁ p₂ p₃ p₄ x ≤ 0 := le_of_not_gt hpos
  let f := boundaryQuarticReal p₀ p₁ p₂ p₃ p₄
  let f' := fun t : ℝ => p₁+2*p₂*t+3*p₃*t^2+4*p₄*t^3
  have hf (t : ℝ) : HasDerivAt f (f' t) t :=
    boundaryQuarticReal_hasDerivAt p₀ p₁ p₂ p₃ p₄ t
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  obtain ⟨u,hu,hsu⟩ := exists_hasDerivAt_eq_slope f f' hax' hcont.continuousOn
    (fun t _ => hf t)
  obtain ⟨v,hv,hsv⟩ := exists_hasDerivAt_eq_slope f f' hxb'' hcont.continuousOn
    (fun t _ => hf t)
  have hleft : f' u < 0 := by
    rw [hsu]
    apply div_neg_of_neg_of_pos
    · change boundaryQuarticReal p₀ p₁ p₂ p₃ p₄ x-boundaryQuarticReal p₀ p₁ p₂ p₃ p₄ a < 0
      linarith only [hPx,hPa]
    · linarith only [hax']
  have hright : 0 < f' v := by
    rw [hsv]
    apply div_pos
    · change 0 < boundaryQuarticReal p₀ p₁ p₂ p₃ p₄ b-boundaryQuarticReal p₀ p₁ p₂ p₃ p₄ x
      linarith only [hPx,hPb]
    · linarith only [hxb'']
  have hu0 : 0 < u := ha.trans hu.1
  have hv0 : 0 < v := hu0.trans (hu.2.trans hv.1)
  have hquot := boundaryQuarticReal_derivative_quotient_antitone p₁ p₂ p₃ p₄ u v
    hp₁ hp₂ hp₄ hu0 (hu.2.trans hv.1).le
  change f' v/v^2 ≤ f' u/u^2 at hquot
  have hleftQ := div_neg_of_neg_of_pos hleft (sq_pos_of_pos hu0)
  have hrightQ := div_pos hright (sq_pos_of_pos hv0)
  linarith only [hquot,hleftQ,hrightQ]

/-- Rational form of the manuscript's derivative argument: the minimum on a
positive interval is attained at an endpoint. -/
theorem boundaryQuartic_pos_of_endpoints (p₀ p₁ p₂ p₃ p₄ a b x : ℚ)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₄ : p₄ ≤ 0)
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hPa : 0 < boundaryQuartic p₀ p₁ p₂ p₃ p₄ a)
    (hPb : 0 < boundaryQuartic p₀ p₁ p₂ p₃ p₄ b) :
    0 < boundaryQuartic p₀ p₁ p₂ p₃ p₄ x := by
  unfold boundaryQuartic at hPa hPb ⊢
  have hr := boundaryQuarticReal_pos_of_endpoints (p₀ : ℝ) p₁ p₂ p₃ p₄ a b x
    (by exact_mod_cast hp₁) (by exact_mod_cast hp₂) (by exact_mod_cast hp₄)
    (by exact_mod_cast ha) (by exact_mod_cast hax) (by exact_mod_cast hxb)
    (by unfold boundaryQuarticReal; exact_mod_cast hPa)
    (by unfold boundaryQuarticReal; exact_mod_cast hPb)
  unfold boundaryQuarticReal at hr
  exact_mod_cast hr

noncomputable def boundaryQuarticPolynomial (p₀ p₁ p₂ p₃ p₄ : ℚ) : Polynomial ℚ :=
  Polynomial.C p₀ + Polynomial.C p₁*Polynomial.X +
    Polynomial.C p₂*Polynomial.X^2 + Polynomial.C p₃*Polynomial.X^3 +
    Polynomial.C p₄*Polynomial.X^4

theorem boundaryQuartic_derivative_eval (p₀ p₁ p₂ p₃ p₄ x : ℚ) :
    ((boundaryQuarticPolynomial p₀ p₁ p₂ p₃ p₄).derivative).eval x =
      p₁ + 2*p₂*x + 3*p₃*x^2 + 4*p₄*x^3 := by
  simp [boundaryQuarticPolynomial, Polynomial.derivative_mul, Polynomial.derivative_pow]
  ring

theorem boundaryQuartic_derivative_quotient (p₀ p₁ p₂ p₃ p₄ x : ℚ) (hx : x ≠ 0) :
    ((boundaryQuarticPolynomial p₀ p₁ p₂ p₃ p₄).derivative).eval x / x^2 =
      p₁/x^2 + 2*p₂/x + 3*p₃ + 4*p₄*x := by
  rw [boundaryQuartic_derivative_eval]
  field_simp

theorem boundaryQuartic_derivative_quotient_decreasing
    (p₀ p₁ p₂ p₃ p₄ x y : ℚ)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₄ : p₄ < 0)
    (hx : 0 < x) (hxy : x < y) :
    ((boundaryQuarticPolynomial p₀ p₁ p₂ p₃ p₄).derivative).eval y / y^2 <
      ((boundaryQuarticPolynomial p₀ p₁ p₂ p₃ p₄).derivative).eval x / x^2 := by
  have hy : 0 < y := hx.trans hxy
  rw [boundaryQuartic_derivative_quotient _ _ _ _ _ _ (ne_of_gt hy),
    boundaryQuartic_derivative_quotient _ _ _ _ _ _ (ne_of_gt hx)]
  have hxy2 : x^2 < y^2 := by gcongr
  have h1 : p₁/y^2 < p₁/x^2 := by
    exact div_lt_div_of_pos_left hp₁ (by positivity) hxy2
  have h2 : 2*p₂/y < 2*p₂/x := by
    exact div_lt_div_of_pos_left (by positivity) hx hxy
  have h4 : 4*p₄*y < 4*p₄*x := by nlinarith
  linarith

end SparsePaving
