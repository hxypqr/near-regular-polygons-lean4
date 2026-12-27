import Polygon.CornerRateBrownianModification
import Polygon.CornerRateBrownianProjective

/-! Construct the standard scalar Wiener probability measure on the
unit interval without any stochastic input. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel ProjectiveMotion.cubeSpace ProjectiveMotion.cubeBorel

theorem scalar_exists : ∃ ν : Measure RPath, Scalar ν := by
  obtain ⟨μ,h⟩ := ProjectiveMotion.pre_exists
  let B := ProjectiveMotion.evaluate
  change IsPreBrownianReal B μ at h
  obtain ⟨X,he⟩ := ApproxMotion.modification h
  haveI := h.isGaussianProcess.isProbabilityMeasure
  refine ⟨μ.map X,?_⟩
  have hc (t : T) : (∫ ω, X ω t ∂μ) = 0 :=
    (integral_congr_ae (he t)).trans (h.integral_eval _)
  have hg : HasGaussianLaw (X) μ :=
    path_gaussian ((h.isGaussianProcess.comp_right clock).congr fun t => (he t).symm) hc
  refine ⟨hg.isGaussian_map,?_,?_⟩
  · intro t
    rw [integral_map hg.aemeasurable
      (show Continuous (fun γ : RPath => γ t) by fun_prop).aestronglyMeasurable]
    exact hc t
  intro t s
  have hi : Continuous (fun γ : RPath => γ t * γ s) := by fun_prop
  rw [integral_map hg.aemeasurable hi.aestronglyMeasurable]
  have hp := h.covariance_eval (clock t) (clock s)
  rw [covariance_eq_sub (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,h.integral_eval,zero_mul,sub_zero] at hp
  exact (integral_congr_ae ((he t).mul (he s))).trans hp

end Polygon.CornerRate.Construction
