import SparsePaving.BaseFormulas
namespace SparsePaving
set_option maxHeartbeats 4000000

theorem certificate_base_two_boundary (a : ℚ) (ha : 0 ≤ a) :
    ((6 + (3 * a))+4)/(2*((6 + (3 * a))+1)) < baseB2 (6 + (3 * a)) (1 + a) := by
  have hD : 0 < (baseDenominator2 (6 + (3 * a)) (1 + a) * signQuartic (6 + (3 * a)) (1 + a)) := by
    have he : (baseDenominator2 (6 + (3 * a)) (1 + a) * signQuartic (6 + (3 * a)) (1 + a)) = (11088 + (a * (26268 + (a * (25458 + (a * (12920 + (a * (3622 + (a * (532 + (32 * a)))))))))))) := by
      dsimp [baseNumerator2, baseDenominator2, signQuartic]
      ring
    rw [he]
    positivity
  have hN : 0 < (2*((6 + (3 * a))+1)*baseNumerator2 (6 + (3 * a)) (1 + a)-((6 + (3 * a))+4)*(baseDenominator2 (6 + (3 * a)) (1 + a)*signQuartic (6 + (3 * a)) (1 + a))) := by
    have he : (2*((6 + (3 * a))+1)*baseNumerator2 (6 + (3 * a)) (1 + a)-((6 + (3 * a))+4)*(baseDenominator2 (6 + (3 * a)) (1 + a)*signQuartic (6 + (3 * a)) (1 + a))) = (15120 + (a * (60456 + (a * (90076 + (a * (68430 + (a * (29272 + (a * (7122 + (a * (916 + (48 * a)))))))))))))) := by
      dsimp [baseNumerator2, baseDenominator2, signQuartic]
      ring
    rw [he]
    positivity
  unfold baseB2
  apply (div_lt_div_iff₀ (by positivity) hD).2
  linarith only [hN]

end SparsePaving
