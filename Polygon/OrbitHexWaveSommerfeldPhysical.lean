import Polygon.OrbitHexWaveSommerfeldAverage
import Polygon.OrbitHexWaveSommerfeldNormalization
import Polygon.OrbitWordParamConeIdentity

/-! The physical doubled wave profile before testing by differentiation.
Its exact test against the negative derivative of the Gaussian yields
the diffractive term in the sector heat kernel. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet Transfer.NormalForm

def testing (a t : ℝ) := t * exp (-(t^2/(4*a))) / (4*a*√(π*a))

def emitted (ω ψ r s t : ℝ) :=
  (Cone.blend (fun v => Cone.sample ((ω,ψ),(r,s),v)) t).re / √(r*s)

lemma emitted_eq (ω ψ r s t : ℝ) :
    emitted ω ψ r s t =
      -2 / (4*π^2*(ω/π)*√2) / √(r*s) *
      average (Front.angularFactor (π/ω*π) (π*ψ/ω) (π/ω)⁻¹) (Front.offset r s t) := by
  rw [emitted,Cone.blend_eq,Complex.ofReal_re]
  simp only [Cone.A,Cone.B,Cone.κ,show π^2 / ω = π/ω*π by ring,inv_div]
  unfold average Front.integral
  ring

variable {a r s ω : ℝ}

theorem emitted_heat (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hω : 0 < ω) (ψ : ℝ) :
    (∫ t in Ioi (0:ℝ), testing a (r+s+t) * emitted ω ψ r s t) =
      -(exp (-((r^2+s^2)/(4*a))) / (2*a*ω*π)) *
        diffraction (π/ω) (r*s/(2*a)) (π/ω*π) (π*ψ/ω) 0 := by
  let f := average (Front.angularFactor (π/ω*π) (π*ψ/ω) (π/ω)⁻¹)
  let c := -2 / (4*π^2*(ω/π)*√2) / √(r*s) / (4*a*√(π*a))
  have he (t : ℝ) : testing a (r+s+t) * emitted ω ψ r s t = c * rayLaplace a r s f t := by
    rw [testing,emitted_eq,rayLaplace]
    unfold c f
    ring
  simp_rw [he]
  rw [integral_const_mul,offset_laplace ha hr hs]
  unfold f
  rw [angular_laplace (by positivity) (by positivity)]
  exact constants ha hr hs hω _

end Polygon.CornerRate.Angle.Sommerfeld
