import Polygon.OrbitWordParamConeRadialHeat

/-! # Exact identification of the diffractive profile by Gaussian transform uniqueness -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}


theorem diffraction_eq (hr : 0 < r) (hs : 0 < s) (hω : ω ∈ Ioc (0:ℝ) π) (ψ : ℝ) :
    diffractiveWave ω ψ r s =ᵐ[volume.restrict (Ioi (0:ℝ))] superpose ω ψ r s := by
  apply testing_unique (fun a ha => diffractiveWave_integrable ha hr hs hω.1 ψ)
    (fun a ha => (superpose_heat ha hω ψ r s).1)
  intro a ha
  rw [diffractiveWave_heat ha hr hs hω.1,(superpose_heat ha hω ψ r s).2,
    diffraction,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have he : -(length r s u^2/(4*a)) =
      -((r^2+s^2)/(4*a)) + r*s/(2*a)*(-cosh u) := by
    rw [length_sq hr hs]
    field_simp
    ring
  rw [weight,he,exp_add]
  ring

end Polygon.CornerRate.Sector.Radial
