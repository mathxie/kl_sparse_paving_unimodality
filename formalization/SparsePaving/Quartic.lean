import SparsePaving.Basic

/-! Kernel proofs of the polynomial identities and signs in Lemma
`lem:delta-sign`. The identity relating this quartic to the finite-sum
correction `delta` is a separate obligation. -/

namespace SparsePaving

def signQuartic (d i : ℚ) : ℚ :=
  d^4 - 6*d^3*i - 3*d^3 + 12*d^2*i^2 + 10*d^2*i + d^2 -
    10*d*i^3 - 9*d*i^2 + 4*d*i + 3*d + 3*i^4 + 2*i^3 - 6*i^2 - 6*i - 2

theorem signQuartic_increasing_identity (x y : ℚ) :
    signQuartic (3*x+y+8) (x+2) =
      y^4+17*y^3+93*y^2+167*y+18 +
      x*(6*y^3+67*y^2+182*y+15) + x^2*(12*y^2+66*y+3) + 8*x^3*y := by
  unfold signQuartic
  ring

theorem signQuartic_increasing_pos (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < signQuartic (3*x+y+8) (x+2) := by
  rw [signQuartic_increasing_identity]
  positivity

theorem signQuartic_pos {d i : ℚ} (hi : 2 ≤ i) (hd : 3*i+2 ≤ d) :
    0 < signQuartic d i := by
  have h := signQuartic_increasing_pos (i-2) (d-3*i-2) (by linarith) (by linarith)
  convert h using 1; congr 1 <;> ring

theorem signQuartic_decreasing_identity (u v : ℚ) :
    -signQuartic (2*u+3*v+10) (u+v+3) =
      u^4+6*u^3*v+20*u^3+12*u^2*v^2+83*u^2*v+140*u^2+
      8*u*v^3+90*u*v^2+324*u*v+376*u+8*v^3+75*v^2+232*v+237 := by
  unfold signQuartic
  ring

theorem signQuartic_decreasing_neg (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    signQuartic (2*u+3*v+10) (u+v+3) < 0 := by
  have h : 0 < -signQuartic (2*u+3*v+10) (u+v+3) := by
    rw [signQuartic_decreasing_identity]
    positivity
  linarith

theorem signQuartic_neg {d i : ℚ} (hi : d ≤ 3*i+1) (hd : 2*i+4 ≤ d) :
    signQuartic d i < 0 := by
  have h := signQuartic_decreasing_neg (3*i-d+1) (d-2*i-4) (by linarith) (by linarith)
  convert h using 1; congr 1 <;> ring

theorem odd_endpoint_identity (k : ℚ) :
    signQuartic (2*k+1) (k-1) = -(k+1)*(k^3+k^2-4*k-6) := by
  unfold signQuartic
  ring

theorem odd_endpoint_cubic_pos {k : ℚ} (hk : 3 ≤ k) : 0 < k^3+k^2-4*k-6 := by
  have hz : 0 ≤ k - 3 := by linarith
  have h : k^3+k^2-4*k-6 = (k-3)^3+10*(k-3)^2+29*(k-3)+18 := by ring
  rw [h]
  positivity

theorem signQuartic_odd_endpoint_neg {k : ℚ} (hk : 3 ≤ k) :
    signQuartic (2*k+1) (k-1) < 0 := by
  rw [odd_endpoint_identity]
  exact mul_neg_of_neg_of_pos (by linarith) (odd_endpoint_cubic_pos hk)

theorem i1_cubic_pos {d : ℚ} (hd : 5 ≤ d) : 0 < (d^3-6*d^2+5*d+3)/3 := by
  have hx : 0 ≤ d - 5 := by linarith
  have he : d^3-6*d^2+5*d+3 = (d-5)^3+9*(d-5)^2+20*(d-5)+3 := by ring
  rw [he]
  positivity

end SparsePaving
