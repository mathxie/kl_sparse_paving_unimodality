import SparsePaving.ManuscriptBoundary
import SparsePaving.TerminalFormulas

/-! The product formula for Sᵢ and the unnormalized terminal ratio τ. -/

namespace SparsePaving

def boundaryGamma (i : ℚ) : ℚ := 2*i*(i+1)*(i+2)
def boundarySigma (i : ℚ) : ℚ := 8*i^2+3*i-2

theorem boundaryGamma_sigma (i : ℚ) :
    3*boundaryGamma i - 4*boundarySigma i = 2*(i-2)*(i-1)*(3*i+2) := by
  unfold boundaryGamma boundarySigma
  ring

set_option maxHeartbeats 2000000 in
theorem boundaryS_product (i m : ℚ) :
    let n := m+3*i+1
    boundaryS i m =
      boundaryGamma i*(2*i-1)*(m+1)*(m+2)*(n+1)*(n+2) -
      boundarySigma i*(m+i)*(m+i+1)*(m+i+2)*((2*i-1)*(n+2)+i+1) := by
  dsimp only
  unfold boundaryS boundaryGamma boundarySigma
  ring

/-- Section 5 uses the ratio τ(m,d) before division by C = choose (m+d) m. -/
def terminalTau (m d : ℕ) : ℚ :=
  let r := (d-1)/2
  uniformCoeff m d r / correction d r

theorem terminalTau_odd (m k : ℕ) (hk : 1 ≤ k) :
    terminalTau m (2*k+1) = (Nat.choose (m+(2*k+1)) m : ℚ)*oddTauOverC m k := by
  unfold terminalTau
  dsimp only
  rw [show (2*k+1-1)/2 = k by omega, terminal_odd_factor m k hk]
  apply (div_eq_iff (correction_terminal_odd_pos k hk).ne').2
  ring

theorem terminalTau_even (m k : ℕ) (hk : 1 ≤ k) :
    terminalTau m (2*k+2) = (Nat.choose (m+(2*k+2)) m : ℚ)*evenTauOverC m (k+1) := by
  unfold terminalTau
  dsimp only
  rw [show (2*k+2-1)/2 = k by omega, terminal_even_factor m k hk]
  apply (div_eq_iff (correction_terminal_even_pos k hk).ne').2
  ring

end SparsePaving
