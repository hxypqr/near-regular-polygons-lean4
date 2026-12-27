import Polygon.OrbitSpatialCoherentRadial

/-! # Move a lower bound measured anywhere on a packet back to its center -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Shear.Billiard.Angular
variable {v w ξ : Plane} {r R κ t b : ℝ}

lemma direction_cost (hw : w ≠ 0) (v : Plane) :
    ‖v‖ * ‖unitDir w - unitDir v‖ ≤ 2 * ‖w-v‖ := by
  rw [← Real.norm_of_nonneg (norm_nonneg v),← norm_smul,smul_sub,Shear.Billiard.Angular.radial]
  have h₁ : ‖‖v‖ • unitDir w - w‖ ≤ ‖w-v‖ := by
    have he : ‖v‖ • unitDir w - w = (‖v‖ - ‖w‖) • unitDir w := by
      rw [sub_smul,Shear.Billiard.Angular.radial]
    rw [he,norm_smul,unit_norm hw,mul_one,Real.norm_eq_abs,norm_sub_rev w v]
    exact abs_norm_sub_norm_le v w
  linarith [norm_sub_le_norm_sub_add_norm_sub (‖v‖ • unitDir w) w v]

lemma center_cost (hr : 0 < r) (hv : r ≤ ‖v‖) (hk : |κ| ≤ R)
    (hw : w ≠ 0) (ht : ‖w-v‖ ≤ t) (ξ : Plane) :
    ‖ξ + κ • unitDir w‖ ≤ ‖ξ + κ • unitDir v‖ + 2*R*t/r := by
  have h₀ : 0 ≤ R := (abs_nonneg κ).trans hk
  have hc := (mul_le_mul_of_nonneg_right hv (norm_nonneg (unitDir w - unitDir v))).trans
    ((direction_cost hw v).trans (by linarith : 2*‖w-v‖ ≤ 2*t))
  have h₁ : ‖ξ + κ • unitDir w - (ξ + κ • unitDir v)‖ ≤ 2*R*t/r := by
    rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,le_div_iff₀ hr]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) hr.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left hc h₀]
  linarith [norm_sub_norm_le (ξ + κ • unitDir w) (ξ + κ • unitDir v)]

end Polygon.Transfer.NormalForm.Sectors.Coherent
