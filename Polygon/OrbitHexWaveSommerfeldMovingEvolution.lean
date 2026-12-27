import Polygon.StrictGreen
import Polygon.OrbitHexWaveSommerfeldMovingModes

/-! Time and spatial derivatives of compactly band-limited free waves. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


namespace Data
variable (d : Data)

def dt : Data := d.jet (fun ζ => -2*π*‖ζ‖) (by fun_prop)
def dx (v : Plane) : Data := d.jet (fun ζ => 2*π*⟪ζ,v⟫_ℝ) (by fun_prop)

theorem time (x : Plane) (t : ℝ) :
    HasDerivAt (fun u => d.field u x) (d.dt.field t x) t := by
  have hx (u : ℝ) (ζ : Plane) : angular u x ζ = 2*π*⟪ζ,x⟫_ℝ + u*(-2*π*‖ζ‖) := by
    unfold angular
    ring
  simp only [field,hx]
  exact d.line_derivative _ _ (by fun_prop) (by fun_prop) t

lemma spatial_line (x v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => d.field t (x + s • v)) ((d.dx v).field t x) 0 := by
  have hx (s : ℝ) (ζ : Plane) :
      angular t (x+s • v) ζ = angular t x ζ + s*(2*π*⟪ζ,v⟫_ℝ) := by
    simp only [angular,inner_add_right,real_inner_smul_right]
    ring
  simp only [field,hx]
  have he := d.line_derivative (angular t x) (fun ζ => 2*π*⟪ζ,v⟫_ℝ)
    (by unfold angular;fun_prop) (by fun_prop) 0
  simpa only [zero_mul,add_zero] using! he

theorem space (x v : Plane) (t : ℝ) :
    fderiv ℝ (d.field t) x v = (d.dx v).field t x := by
  have he : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hj := ((d.smooth t).differentiable (by simp) (x+ (0:ℝ) • v)).hasFDerivAt
  have hh := hj.comp_hasDerivAt (f:=fun s : ℝ => x+s • v) 0 he
  simp only [zero_smul,add_zero] at hh
  exact hh.unique (d.spatial_line x v t)
end Data

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

