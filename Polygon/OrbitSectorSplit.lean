import Polygon.OrbitSectorSplitCovariance

/-! # Splitting a scalar bridge into a standard normal and independent loops -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

variable (c : Cut)

lemma mid_meas : Measurable (midpoint c) :=
  (center c).measurable.div_const _

lemma midpoint_law : standardReal.map (midpoint c) = gaussianReal 0 1 := by
  let L := (sqrt (c.a*c.b))⁻¹ • center c
  have he : midpoint c = L := by
    funext γ
    simp [midpoint,L,center_eval,div_eq_mul_inv,mul_comm]
  have hg : HasGaussianLaw L standardReal :=
    (IsGaussian.hasGaussianLaw_id (μ:=standardReal)).map L
  have hv : Var[L; standardReal] = 1 := by
    rw [← covariance_self hg.aemeasurable,covariance_eq_sub (scalar_L2 L) (scalar_L2 L),
      scalar_mean,zero_mul,sub_zero]
    have he' (γ : RPath) : L γ * L γ = (sqrt (c.a*c.b))⁻¹^2 * (center c γ * center c γ) := by
      simp only [L,smul_apply,smul_eq_mul]
      ring
    change (∫ γ, L γ * L γ ∂standardReal) = 1
    simp_rw [he']
    rw [integral_const_mul,variance,inv_pow,sq_sqrt (mul_pos c.ha c.hb).le,
      inv_mul_cancel₀ (mul_pos c.ha c.hb).ne']
  rw [he,hg.map_eq_gaussianReal,scalar_mean,hv,Real.toNNReal_one]

lemma pieces_law : MeasurePreserving (pieces c) standardReal (loops.prod loops) :=
  (loops_law.prod loops_law).comp c.law

theorem split_law : MeasurePreserving
    (fun γ => (midpoint c γ,scalarLoop (c.first γ),scalarLoop (c.second γ))) standardReal
    ((gaussianReal 0 1).prod (loops.prod loops)) := by
  have hi : IndepFun (midpoint c) (pieces c) standardReal :=
    (independent c).comp (show Measurable (fun z : ℝ => z/sqrt (c.a*c.b)) by fun_prop)
      measurable_id
  change MeasurePreserving (fun γ => (midpoint c γ,pieces c γ)) _ _
  refine ⟨(mid_meas c).prodMk (pieces c).measurable,?_⟩
  rw [hi.map_prod_eq_prod_map_map (mid_meas c).aemeasurable (pieces c).measurable.aemeasurable,
    midpoint_law,(pieces_law c).map_eq]

end Hinge.Tent.FourBridge.Scalar
end Polygon
