import Polygon.CornerRateScalar

/-! A real Brownian motion gives a centered Gaussian Borel probability
on path space. Only almost sure continuity of the input is used. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def clock (t : T) : ℝ≥0 := ⟨t.val,t.property.1⟩

lemma clock_continuous : Continuous clock := by
  unfold clock
  fun_prop

open Classical in
def restricted (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : RPath :=
  if h : Continuous (fun t => B t ω) then
    ⟨fun t => B (clock t) ω,h.comp clock_continuous⟩
  else 0

def scalarLaw (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Measure RPath := μ.map (restricted B)

structure Scalar (ν : Measure RPath) : Prop where
  gaussian : IsGaussian ν
  centered : ∀ t, (∫ γ, γ t ∂ν) = 0
  product : ∀ t s, (∫ γ, γ t * γ s ∂ν) = (min t s).val

theorem scalar (h : IsBrownianReal B μ) : Scalar (scalarLaw μ B) := by
  haveI := h.isGaussianProcess.isProbabilityMeasure
  have he (t : T) : (fun ω => restricted B ω t) =ᵐ[μ] B (clock t) := by
    filter_upwards [h.cont] with ω hω
    simp [restricted,hω]
  have hc (t : T) : (∫ ω, restricted B ω t ∂μ) = 0 :=
    (integral_congr_ae (he t)).trans (h.integral_eval _)
  have hg : HasGaussianLaw (restricted B) μ :=
    path_gaussian ((h.isGaussianProcess.comp_right clock).congr fun t => (he t).symm) hc
  refine ⟨hg.isGaussian_map,?_,?_⟩
  · intro t
    rw [scalarLaw,integral_map hg.aemeasurable
      (show Continuous (fun γ : RPath => γ t) by fun_prop).aestronglyMeasurable]
    exact hc t
  intro t s
  have hi : Continuous (fun γ : RPath => γ t * γ s) := by fun_prop
  rw [scalarLaw,integral_map hg.aemeasurable hi.aestronglyMeasurable]
  have hp := h.covariance_eval (clock t) (clock s)
  rw [covariance_eq_sub (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,h.integral_eval,zero_mul,sub_zero] at hp
  exact (integral_congr_ae ((he t).mul (he s))).trans hp

end Polygon.CornerRate.Construction
