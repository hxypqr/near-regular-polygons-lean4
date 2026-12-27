import Polygon.CornerRateKernelSplitSegments
import Polygon.CornerRateKernelSplitProduct

/-! The endpoint is independent of the pinned path. A normalized linear
combination of two independent endpoints has the original law, by
rotation invariance of the centered product Gaussian. -/
noncomputable section
namespace Polygon.CornerRate.Kernel.Split
open Set MeasureTheory Filter Topology Real ProbabilityTheory Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

open Motion

local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

def endValue (p : Construction.Pair) := planar p endpoint
def bridge (p : Construction.Pair) := pin (planar p)

lemma end_meas : Measurable endValue := (evalAt endpoint).measurable.comp planar.measurable
lemma bridge_meas : Measurable bridge := continuous_pin.measurable.comp planar.measurable

lemma end_gaussian : HasGaussianLaw endValue standard := standard_raw.gaussian.map lastLinear

lemma end_mean : (∫ v, id v ∂standard.map endValue) = 0 := by
  rw [integral_map end_meas.aemeasurable continuous_id.aestronglyMeasurable]
  apply ext_inner_left ℝ
  intro v
  rw [inner_zero_right]
  let A := InnerProductSpace.toDual ℝ Plane v
  change A (∫ p, endValue p ∂standard) = 0
  rw [← A.integral_comp_comm end_gaussian.integrable]
  exact standard_raw.centered _ _

theorem endpoint_independent : IndepFun endValue bridge standard := by
  apply IndepFun.symm
  apply HasGaussianLaw.indepFun_of_covariance_strongDual
  · exact standard_raw.gaussian.map (pinLinear.prod lastLinear)
  intro A F
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective F
  have he : past endpoint (terminalLine v) = terminalLine v := by
    ext u : 1
    rw [past_apply, min_eq_left (show u ≤ endpoint from u.property.2)]
  have h := covariance_raw (A.comp pinLinear) v endpoint
  rw [he, ContinuousLinearMap.comp_apply, show pinLinear (terminalLine v) = 0 from pin_line v,
    map_zero] at h
  exact h

lemma endpoint_pair :
    MeasurePreserving (fun p => (endValue p, bridge p)) standard
      ((standard.map endValue).prod (standard.map bridge)) :=
  ⟨end_meas.prodMk bridge_meas, endpoint_independent.map_prod_eq_prod_map_map
    end_meas.aemeasurable bridge_meas.aemeasurable⟩

namespace Cut
variable (c : Cut)

def mix (v : Plane × Plane) : Plane := √c.b • v.1 - √c.a • v.2

lemma mix_preserving :
    MeasurePreserving c.mix ((standard.map endValue).prod (standard.map endValue))
      (standard.map endValue) := by
  haveI := end_gaussian.isGaussian_map
  let μ := standard.map endValue
  let θ := -arccos (√c.b)
  have hc : cos θ = √c.b := by
    rw [show θ = -arccos (√c.b) from rfl, cos_neg,
      cos_arccos (by linarith [Real.sqrt_nonneg c.b])]
    exact (sqrt_le_iff.mpr ⟨zero_le_one, by linarith [c.total,c.ha]⟩)
  have hs : sin θ = -√c.a := by
    rw [show θ = -arccos (√c.b) from rfl, sin_neg, sin_arccos, sq_sqrt c.hb.le,
      show 1 - c.b = c.a by linarith [c.total]]
  let R : Plane × Plane →L[ℝ] Plane × Plane := ContinuousLinearMap.rotation θ
  have hR : MeasurePreserving R (μ.prod μ) (μ.prod μ) :=
    ⟨R.measurable, IsGaussian.map_rotation_eq_self end_mean θ⟩
  have he : c.mix = Prod.fst ∘ R := by
    funext v
    simp only [mix, R, Function.comp_apply, ContinuousLinearMap.rotation_apply, hc, hs,
      neg_smul, sub_eq_add_neg]
  rw [he]
  exact (measurePreserving_fst (μ := μ) (ν := μ)).comp hR

lemma pair_bridge_preserving :
    MeasurePreserving
      (fun p : Construction.Pair × Construction.Pair =>
        (c.mix (endValue p.1, endValue p.2), (bridge p.1, bridge p.2)))
      (standard.prod standard)
      ((standard.map endValue).prod ((standard.map bridge).prod (standard.map bridge))) :=
  (c.mix_preserving.prod (MeasurePreserving.id _)).comp
    (twin (f := endValue) (g := bridge) endpoint_pair)

end Cut
end Polygon.CornerRate.Kernel.Split

