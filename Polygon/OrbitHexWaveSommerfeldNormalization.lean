import Polygon.OrbitHexWaveSommerfeldOffset

/-! Exact constants in the Gaussian transform of a doubled sine wave. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

lemma constants {a r s ω : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hω : 0 < ω)
    (v : ℝ) :
    (-2 / (4*π^2*(ω/π)*√2) / √(r*s) / (4*a*√(π*a))) *
      (r*s*exp (-((r+s)^2/(4*a))) *
      (4*exp (r*s/(2*a))*v * (√π / √(r*s/(2*a))))) =
    -(exp (-((r^2+s^2)/(4*a))) / (2*a*ω*π)) * v := by
  have he : exp (-((r^2+s^2)/(4*a))) = exp (-((r+s)^2/(4*a))) * exp (r*s/(2*a)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he,sqrt_div (by positivity),sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_mul pi_pos.le]
  have h := sq_sqrt (by positivity : 0 ≤ r*s)
  field_simp
  rw [h]
  ring

end Polygon.CornerRate.Angle.Sommerfeld
