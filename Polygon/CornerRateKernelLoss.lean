import Polygon.CornerRateKernelLossLaw
import Polygon.CornerRateKernelLossPath

/-! The deficit of the total mass of the killed kernel is uniformly
quadratic in time on points at a fixed distance from the exterior. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Real Metric
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Motion

namespace Loss

def fourth : ℝ := ∫ p, ‖planar p‖ ^ 4 ∂standard

lemma fourth_nonneg : 0 ≤ fourth := integral_nonneg fun _ => by positivity

lemma integrable_fourth : Integrable (fun p => ‖planar p‖ ^ 4) standard :=
  MemLp.integrable_norm_pow (p := 4) (standard_raw.gaussian.memLp (by simp)) (by simp)

private lemma average_loss (f : Construction.Pair → ℝ) (hf : Integrable f standard)
    (c a b : ℝ) (h : ∀ p, 1 - f p ≤ c * (a + b * ‖planar p‖ ^ 4)) :
    1 - (∫ p, f p ∂standard) ≤ c * (a + b * fourth) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  have hi : Integrable (fun p => 1 - f p) standard := (integrable_const _).sub hf
  have hb : Integrable (fun p => b * ‖planar p‖ ^ 4) standard := integrable_fourth.const_mul _
  have hj : Integrable (fun p => c * (a + b * ‖planar p‖ ^ 4)) standard :=
    ((integrable_const _).add hb).const_mul _
  have H := integral_mono hi hj h
  rw [integral_sub (integrable_const _) hf, integral_const_mul,
    integral_add (integrable_const _) hb, integral_const_mul] at H
  simpa only [integral_const, probReal_univ, one_smul, fourth] using H

lemma inner_loss {r t : ℝ} {K : Body} {x : Plane}
    (hr : 0 < r) (ht : 0 < t) (h : ball x r ⊆ interior K.pts) (p : Construction.Pair) :
    1 - standard.real (survives K t x (x + √(2*t) • planar p endpoint)) ≤
      (32 * t^2 / r^4) * (‖planar p‖ ^ 4 + 16 * fourth) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let S := survives K t x (x + √(2*t) • planar p endpoint)
  have hs : MeasurableSet S :=
    ((open_survives K t).preimage (continuous_const.prodMk continuous_id :
      Continuous fun q : Construction.Pair => ((x, x + √(2*t) • planar p endpoint), q))).measurableSet
  rw [← integral_indicator_one (μ := standard) hs]
  exact average_loss _ ((integrable_const (1 : ℝ)).indicator hs) _ _ _ (indicator_loss hr ht h p)

set_option maxHeartbeats 500000 in
lemma outer_loss {r t : ℝ} {K : Body} {x : Plane}
    (hr : 0 < r) (ht : 0 < t) (h : ball x r ⊆ interior K.pts) :
    1 - (∫ y, killed K t x y) ≤ (32 * t^2 / r^4) * (16 * fourth + 1 * fourth) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let f := fun p => standard.real (survives K t x (x + √(2*t) • planar p endpoint))
  have hm : Measurable (fun p => planar p endpoint) :=
    (evalAt _).measurable.comp planar.measurable
  have hf : Measurable f := (measurable_scaled_survival K t x).comp hm
  have hi : Integrable f standard := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [mass_as_expectation K ht x]
  refine average_loss f hi _ _ _ fun p => ?_
  rw [one_mul, add_comm (16 * fourth)]
  exact inner_loss hr ht h p

end Loss

/-- The constant is independent of the domain and the starting point. -/
theorem mass_loss {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Body) (x : Plane), ball x r ⊆ interior K.pts →
      ∀ t : ℝ, 0 < t → 1 - (∫ y, killed K t x y) ≤ C * t ^ 2 := by
  have hm := Loss.fourth_nonneg
  refine ⟨32 / r^4 * (17 * Loss.fourth) + 1, by positivity, ?_⟩
  intro K x h t ht
  refine (Loss.outer_loss hr ht h).trans ?_
  calc
    _ = 32 / r^4 * (17 * Loss.fourth) * t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end Polygon.CornerRate.Kernel
