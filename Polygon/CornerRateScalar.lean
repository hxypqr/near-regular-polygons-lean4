import Polygon.CornerRateGaussLimit
import Polygon.CornerRateGaussMesh

/-! A continuous process with centered Gaussian finite-dimensional
marginals has a Gaussian law as a random element of C([0,1]). -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → RPath}

def approximate (X : Ω → RPath) (n : ℕ) (ω : Ω) :=
  (mesh n).lift (fun i => X ω i.val)

theorem path_gaussian (hp : IsGaussianProcess (fun u ω => X ω u) μ)
    (hc : ∀ u, (∫ ω, X ω u ∂μ) = 0) : HasGaussianLaw X μ := by
  haveI := hp.isProbabilityMeasure
  have h (n : ℕ) : HasGaussianLaw (approximate X n) μ :=
    (hp.hasGaussianLaw (mesh n).nodes).map (mesh n).lift
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (h n).aemeasurable) (ae_of_all μ fun ω => mesh_limit (X ω))
  have he (n : ℕ) : (∫ ω, approximate X n ω ∂μ) = 0 := by
    let S := fun ω => (mesh n).nodes.restrict (fun u => X ω u)
    have hg : HasGaussianLaw S μ := hp.hasGaussianLaw _
    have hz : (∫ ω, S ω ∂μ) = 0 := by
      ext i
      let L : ((mesh n).nodes → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      change L (∫ ω, S ω ∂μ) = 0
      rw [← L.integral_comp_comm hg.integrable]
      exact hc i.val
    change (∫ ω, (mesh n).lift (S ω) ∂μ) = _
    rw [(mesh n).lift.integral_comp_comm hg.integrable,hz,map_zero]
  constructor
  apply isGaussian_of_map_eq_gaussianReal
  intro A
  let Y := fun n => A ∘ approximate X n
  have hg (n : ℕ) : HasGaussianLaw (Y n) μ := (h n).map A
  have hv (n : ℕ) : μ.map (Y n) = gaussianReal 0 (Var[Y n; μ]).toNNReal := by
    have ha : (∫ ω, Y n ω ∂μ) = 0 := by
      change (∫ ω, A (approximate X n ω) ∂μ) = _
      rw [A.integral_comp_comm (h n).integrable,he,map_zero]
    rw [(hg n).map_eq_gaussianReal,ha]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 ((A ∘ X) ω)) :=
    ae_of_all μ (fun ω => (A.continuous.tendsto _).comp (mesh_limit (X ω)))
  have heq : (μ.map X).map A = μ.map (A ∘ X) := by
    ext S hs
    rw [Measure.map_apply A.measurable hs,
      Measure.map_apply_of_aemeasurable hm (A.measurable hs),
      Measure.map_apply_of_aemeasurable (A.measurable.comp_aemeasurable hm) hs]
    rfl
  rw [heq]
  exact ⟨0,centered_limit (fun n => (hg n).aemeasurable) hlim _ hv⟩

end Polygon.CornerRate.Construction
