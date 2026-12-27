import Polygon.HeatSampleBasis

/-! # Analytic recovery from independent sample coordinates

When the sample count equals the coordinate dimension, an injective first
derivative gives a local analytic inverse. The same inverse recovers every
analytic observable of the coordinates. -/

noncomputable section
namespace Polygon.HeatSample
open Filter Topology
variable {ι : Type} [Fintype ι] {m : ℕ}

theorem analytic_recover (hm : Fintype.card ι = m) (F : (ι → ℝ) → Fin m → ℝ)
    (ha : AnalyticAt ℝ F 0) (hd : Function.Injective (fderiv ℝ F 0)) :
    ∃ g : (Fin m → ℝ) → ι → ℝ, AnalyticAt ℝ g (F 0) ∧
      ∀ᶠ y in 𝓝 (0 : ι → ℝ), g (F y) = y := by
  have hdim : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (Fin m → ℝ) := by
    simp [hm]
  let e := ((fderiv ℝ F 0).toLinearMap.linearEquivOfInjective hd hdim).toContinuousLinearEquiv
  have he : HasStrictFDerivAt F e.toContinuousLinearMap 0 := ha.hasStrictFDerivAt
  let H := he.toOpenPartialHomeomorph F
  have h₀ : (0 : ι → ℝ) ∈ H.source := he.mem_toOpenPartialHomeomorph_source
  exact ⟨H.symm,H.analyticAt_symm' (i := e) h₀ ha rfl,H.eventually_left_inverse h₀⟩

theorem germ_comp (hm : Fintype.card ι = m) (F : (ι → ℝ) → Fin m → ℝ)
    (ha : AnalyticAt ℝ F 0) (hd : Function.Injective (fderiv ℝ F 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℝ) → E) (hf : AnalyticAt ℝ f 0) :
    ∃ ψ : (Fin m → ℝ) → E, AnalyticAt ℝ ψ (F 0) ∧
      ∀ᶠ y in 𝓝 (0 : ι → ℝ), ψ (F y) = f y := by
  obtain ⟨g,hg,he⟩ := analytic_recover hm F ha hd
  have hf' : AnalyticAt ℝ f (g (F 0)) := by rwa [he.self_of_nhds]
  exact ⟨f ∘ g,hf'.comp hg,he.mono fun _ hy => congrArg f hy⟩

end Polygon.HeatSample
