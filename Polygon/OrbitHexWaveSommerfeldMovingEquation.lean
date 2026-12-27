import Polygon.OrbitHexWaveSommerfeldMovingEvolution

/-! The physical wave equation in Cartesian coordinates, at every point and every time. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


open Strict
def spatial (v : Plane) (f : Plane → ℂ) (x : Plane) := fderiv ℝ f x v

def lapC (f : Plane → ℂ) := spatial (axis 0) (spatial (axis 0) f) +
  spatial (axis 1) (spatial (axis 1) f)

namespace Data
variable (d : Data)

lemma dispersion (ζ : Plane) :
    d.dt.dt.F ζ = ((d.dx (axis 0)).dx (axis 0)).F ζ +
      ((d.dx (axis 1)).dx (axis 1)).F ζ := by
  have he : (‖ζ‖:ℝ)^2 = ⟪ζ,axis 0⟫_ℝ^2 + ⟪ζ,axis 1⟫_ℝ^2 := by
    simp [axis,EuclideanSpace.norm_sq_eq,EuclideanSpace.inner_single_right,
      Fin.sum_univ_two,Real.norm_eq_abs]
  have hz := congrArg Complex.ofReal he
  simp only [dt,dx,jet]
  push_cast at hz ⊢
  linear_combination ((2:ℂ)*π)^2 * Complex.I^2 * d.F ζ * hz

lemma space_eq (v : Plane) (t : ℝ) :
    spatial v (d.field t) = (d.dx v).field t :=
  funext fun x => d.space x v t

lemma lap_eq (x : Plane) (t : ℝ) : lapC (d.field t) x = d.dt.dt.field t x := by
  simp only [lapC,space_eq,Pi.add_apply,field,d.dispersion,mul_add]
  exact (integral_add (((d.dx (axis 0)).dx (axis 0)).mode_int
    (angular t x) (by unfold angular;fun_prop))
    (((d.dx (axis 1)).dx (axis 1)).mode_int
    (angular t x) (by unfold angular;fun_prop))).symm

theorem wave_equation (x : Plane) (t : ℝ) :
    HasDerivAt (fun s => d.field s x) (d.dt.field t x) t ∧
    HasDerivAt (fun s => d.dt.field s x) (lapC (d.field t) x) t := by
  rw [d.lap_eq]
  exact ⟨d.time x t,d.dt.time x t⟩
end Data

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

