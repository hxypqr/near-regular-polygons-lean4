import Polygon.CornerRateGaussianPath

/-! Sufficient inputs directly on ordinary Brownian motion. Reflection
may be realized on any probability space by a second path with the same
law. Only its behavior at the hitting event and the terminal time is used. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential

attribute [local instance] pathSpace pathBorel

namespace Motion

def hitSet (θ t : ℝ) : Set BridgePath := {γ | ∃ u, t ≤ face θ (γ u)}

lemma hitSet_closed (θ t : ℝ) : IsClosed (hitSet θ t) := by
  let S := {p : BridgePath × Icc (0:ℝ) 1 | t ≤ face θ (p.1 p.2)}
  have hc : Continuous (fun p : BridgePath × Icc (0:ℝ) 1 => p.1 p.2) := by fun_prop
  have hS : IsClosed S := isClosed_le continuous_const
    ((face θ).continuous_of_finiteDimensional.comp hc)
  have h : hitSet θ t = Prod.fst '' S := by
    ext γ
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(γ,u),hu,rfl⟩
    · rintro ⟨⟨f,u⟩,hu,rfl⟩
      exact ⟨u,hu⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ hS

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

structure BrownianReflection (B : Motion L) : Prop where
  gaussianPath : B.GaussianPath
  start : ∀ᵐ ω ∂L.μ, B.W ω startTime = 0
  reflect : ∀ θ t : ℝ, 0 < t → ∃ W' : Ω → BridgePath,
    Measurable W' ∧ L.μ.map W' = L.μ.map B.W ∧
    ∀ᵐ ω ∂L.μ, (W' ω ∈ hitSet θ t ↔ ω ∈ B.hits θ t) ∧
      (ω ∈ B.hits θ t → face θ (W' ω endpoint) = 2*t - B.last θ ω)

namespace BrownianReflection
variable (D : B.BrownianReflection)
include D

theorem reflection : B.Reflection where
  start := D.start
  terminal := D.gaussianPath.terminal
  independent := D.gaussianPath.independent
  reflected θ t ht S hS := by
    obtain ⟨W',hm,he,h⟩ := D.reflect θ t ht
    let E := hitSet θ t ∩ (fun γ : BridgePath => face θ (γ endpoint)) ⁻¹' S
    have hc : Continuous (fun γ : BridgePath => face θ (γ endpoint)) :=
      (face θ).continuous_of_finiteDimensional.comp (continuous_eval_const _)
    have hE : MeasurableSet E :=
      (hitSet_closed θ t).measurableSet.inter (hc.measurable hS)
    change L.μ (B.W ⁻¹' E) = _
    rw [← Measure.map_apply B.path_measurable hE,← he,Measure.map_apply hm hE]
    apply measure_congr
    filter_upwards [h] with ω hω
    apply propext
    change (W' ω ∈ hitSet θ t ∧ face θ (W' ω endpoint) ∈ S) ↔
      (ω ∈ B.hits θ t ∧ 2*t - B.last θ ω ∈ S)
    rw [hω.1]
    exact and_congr_right fun hh => by rw [hω.2 hh]

theorem tail : ProjectionTail L := D.reflection.tail

end BrownianReflection
end Motion

def brownian_geometry {Ω : Type} [MeasurableSpace Ω] {L : Law Ω}
    {K : Body} {n : ℕ} (hn : 3 ≤ n) (hK : Regular n K)
    (B : Motion L) (D : B.BrownianReflection) (h : ClassicalPolygon) :
    Geometry n K Ω := reflection_geometry hn hK B D.reflection h

end Polygon.CornerRate
