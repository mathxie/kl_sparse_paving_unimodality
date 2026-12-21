-- Exact Bernstein and positive coefficient identities, checked by Lean.
import SparsePaving.TerminalFormulas
namespace SparsePaving
set_option maxHeartbeats 4000000

def evenTerminalLow (k m : ℚ) : ℚ := ((k * m * (1 + (2 * k)) * (2 + k) * (1 + (k ^ 2) + (-1 * m) + (k * m))) + (-1 * (1 + k) * (-2 + (2 * k)) * (k + m) * (1 + k + m) * (-1 + k + m)))
def evenTerminalHigh (k m : ℚ) : ℚ := ((k * m * (1 + m) * (2 + k) * (1 + (k ^ 2) + (-1 * m) + (k * m))) + (-1 * (1 + k) * (-2 + (2 * k)) * (k + m) * (1 + k + m) * (-1 + k + m)))

theorem certificate_even_terminal_low (a t : ℚ) (ha : 0 ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evenTerminalLow (a+3) (2+(2*(a+3)-2)*t) := by
  have he : evenTerminalLow (a+3) (2+(2*(a+3)-2)*t) =
      (1020 + (a * (1464 + (a * (862 + (a * (252 + (a * (36 + (2 * a))))))))))*t^0*(1-t)^3 +
      (5884 + (a * (10724 + (a * (8338 + (a * (3426 + (a * (768 + (a * (88 + (4 * a))))))))))))*t^1*(1-t)^2 +
      (8228 + (a * (17360 + (a * (15810 + (a * (7684 + (a * (2060 + (a * (286 + (16 * a))))))))))))*t^2*(1-t)^1 +
      (2340 + (a * (5796 + (a * (6286 + (a * (3614 + (a * (1136 + (a * (184 + (12 * a))))))))))))*t^3*(1-t)^0 := by
    unfold evenTerminalLow
    ring
  rw [he]
  have ht0 : 0 ≤ 1-t := by linarith
  by_cases hlt : t < 1
  · have hpos : 0 < 1-t := by linarith
    positivity
  · have heq : t = 1 := by linarith
    rw [heq]
    norm_num
    positivity

theorem certificate_even_terminal_high (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < evenTerminalHigh (a+3) (2*(a+3)+b) := by
  have he : evenTerminalHigh (a+3) (2*(a+3)+b) = (2340 + (a * (5796 + (a * (6286 + (a * (3614 + (a * (1136 + (a * (184 + (12 * a) + (16 * b))) + (b * (211 + (7 * b))))) + (b * (1078 + (b * (75 + b)))))) + (b * (2685 + (b * (287 + (8 * b))))))) + (b * (3314 + (b * (471 + (19 * b))))))) + (b * (1678 + (b * (288 + (14 * b)))))) := by
    unfold evenTerminalHigh
    ring
  rw [he]
  positivity

end SparsePaving
