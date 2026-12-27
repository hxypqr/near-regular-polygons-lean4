import Polygon.BridgeLatitude
import Polygon.BridgeCosine
import Polygon.OrbitSectorFactor
import Polygon.OrbitSectorRadialDef

/-! # The radial transition factor in dimension three -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

lemma latitude_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ u, f (latitude u) ∂surface) = 2*π * ∫ x in (-1:ℝ)..1, f x := by
  rw [← integral_map latitude_cont.measurable.aemeasurable hf.aestronglyMeasurable,
    latitude_law.map_eq,band,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

lemma axial_distance (a b : ℝ) (u : Unit) :
    ‖a • axis - b • u.val‖^2 = a^2+b^2-2*a*b*latitude u := by
  have hs : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have he : ⟪axis,u.val⟫ = latitude u := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ (1:ℝ) (axial u.val) + inner ℝ (0:Plane) u.val.ofLp.2 = _
    simp [latitude]
  rw [norm_sub_sq_real,norm_smul,norm_smul,axis_norm,hs,real_inner_smul_left,real_inner_smul_right,he]
  simp only [mul_one,Real.norm_eq_abs,sq_abs]
  ring

lemma axial_density {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (u : Unit) :
    (2*π) * (a*b) * Radial.g h (a • axis - b • u.val) =
      (Scalar.g h (a-b) - Scalar.g h (a+b)) * density (√(a*b/h)) (latitude u) := by
  let z := √(a*b/h)
  have hz : 0 < z := by unfold z; positivity
  have he : z^2 = a*b/h := sq_sqrt (by positivity)
  have hc : (1-exp (-2*a*b/h)) = exp (-(2*z^2)) * normalizer z := by
    rw [normalizer,mul_sub,mul_one,← exp_add,neg_add_cancel,exp_zero,he]
    congr 2
    ring
  have hd : -(2*z^2) + (z^2*(latitude u + 1)) + (-(a-b)^2/(2*h)) =
      -(a^2+b^2-2*a*b*latitude u)/(2*h) := by
    rw [he]
    field_simp
    ring
  rw [← Scalar.reflect,hc,Scalar.g,Radial.g,axial_distance,← hd,
    exp_add,exp_add]
  change _ = _ * density z _
  rw [density]
  have hs : (√(2*π*h))^2 = 2*π*h := sq_sqrt (by positivity)
  have hn := normalizer_pos hz
  field_simp
  rw [hs,he]
  field_simp

end Polygon.Hinge.Tent.FourBridge.Spherical
