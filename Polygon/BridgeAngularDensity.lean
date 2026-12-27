import Polygon.BridgeRadialFactor

/-! # The endpoint sampler for bounded Borel observations -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

open CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def tilted (ε : ℝ) :=
  (volume.restrict (Icc (-1:ℝ) 1)).withDensity (fun u => ENNReal.ofReal (density ε u))

lemma density_cont (ε : ℝ) : Continuous (density ε) := by unfold density; fun_prop

instance tilted_finite (ε : ℝ) : IsFiniteMeasure (tilted ε) :=
  isFiniteMeasure_withDensity_ofReal ((density_cont ε).integrableOn_Icc).hasFiniteIntegral

lemma tilted_integral {ε : ℝ} (he : 0 < ε) (f : ℝ → ℝ) :
    (∫ x, f x ∂tilted ε) = ∫ x in (-1:ℝ)..1, f x * density ε x := by
  have hp (x : ℝ) : 0 ≤ density ε x :=
    div_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) (normalizer_pos he).le
  rw [tilted,integral_withDensity_eq_integral_toReal_smul
    (density_cont ε).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),integral_Icc_eq_integral_Ioc]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,mul_comm]

lemma tilted_law {ε : ℝ} (he : 0 < ε) :
    MeasurePreserving (cosine ε) uniform (tilted ε) := by
  haveI := Measure.isProbabilityMeasure_map (cosine_meas ε).aemeasurable (μ := uniform)
  refine ⟨cosine_meas ε,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map (cosine_meas ε).aemeasurable f.continuous.aestronglyMeasurable,
    tilted_integral he,uniform,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact cosine_integral he f.continuous

lemma sampled_integral {ε : ℝ} (he : 0 < ε) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ u, f (cosine ε u) ∂uniform) = ∫ x in (-1:ℝ)..1, f x * density ε x := by
  rw [← integral_map (cosine_meas ε).aemeasurable hf.aestronglyMeasurable,
    (tilted_law he).map_eq,tilted_integral he]

theorem weighted_integral {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    {f : ℝ → ℝ} (hf : Measurable f) :
    a*b * (∫ u : Unit, Radial.g h (a • axis - b • u.val) * f (latitude u) ∂surface) =
      (Scalar.g h (a-b) - Scalar.g h (a+b)) *
      ∫ r, f (cosine (√(a*b/h)) r) ∂uniform := by
  let z := √(a*b/h)
  have hz : 0 < z := by unfold z; positivity
  have hi := latitude_integral (hf.mul (density_cont z).measurable)
  simp only [Pi.mul_apply] at hi
  apply mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0)
  rw [sampled_integral hz hf,mul_left_comm (2*π) (Scalar.g _ _ - _),← hi,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  linear_combination f (latitude u) * axial_density ha hb hh u

theorem shell {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    a*b * (∫ u : Unit, Radial.g h (a • axis - b • u.val) ∂surface) =
      Scalar.g h (a-b) - Scalar.g h (a+b) := by
  simpa using weighted_integral ha hb hh (f := fun _ => 1) measurable_const

end Polygon.Hinge.Tent.FourBridge.Spherical
