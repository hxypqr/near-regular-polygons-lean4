import Polygon.CornerRatePast

/-! At any deterministic time, the projected remaining increment is
symmetric and independent of the path up to that time. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

def projected (θ : ℝ) (b : Time) := (face θ).toContinuousLinearMap.comp (inc b)

lemma projected_apply (θ : ℝ) (b : Time) (γ : BridgePath) :
    projected θ b γ = face θ (γ endpoint) - face θ (γ b) :=
  map_sub (face θ) _ _

namespace Wiener
variable (D : B.Wiener)
include D

theorem symmetric (θ : ℝ) (b : Time) :
    L.μ.map (projected θ b ∘ B.W) = L.μ.map (-(projected θ b ∘ B.W)) := by
  have h := D.gaussian.map (projected θ b)
  have hi (u : Time) : Integrable (fun ω => face θ (B.W ω u)) L.μ :=
    (D.gaussian.map ((face θ).toContinuousLinearMap.comp (evalAt u))).integrable
  have hm : (∫ ω, (projected θ b ∘ B.W) ω ∂L.μ) = 0 := by
    simp only [Function.comp_apply,projected_apply]
    rw [integral_sub (hi endpoint) (hi b),D.centered,D.centered,sub_self]
  rw [h.map_eq_gaussianReal,h.neg.map_eq_gaussianReal,variance_neg]
  simp only [Pi.neg_apply,integral_neg,hm,neg_zero]

theorem past_symmetry (θ : ℝ) (b : Time) :
    L.μ.map (fun ω => (past b (B.W ω), projected θ b (B.W ω))) =
      L.μ.map (fun ω => (past b (B.W ω), -projected θ b (B.W ω))) := by
  haveI := L.prob
  let X := past b ∘ B.W
  let Y := projected θ b ∘ B.W
  have hi : IndepFun X Y L.μ :=
    (D.independent b).comp measurable_id (face θ).continuous_of_finiteDimensional.measurable
  have hn : IndepFun X (-Y) L.μ := hi.comp measurable_id measurable_neg
  have hm : Measurable X := (past b).measurable.comp B.path_measurable
  have hy : Measurable Y := (projected θ b).measurable.comp B.path_measurable
  change L.μ.map (fun ω => (X ω, Y ω)) = L.μ.map (fun ω => (X ω, (-Y) ω))
  rw [hi.map_prod_eq_prod_map_map hm.aemeasurable hy.aemeasurable,
    hn.map_prod_eq_prod_map_map hm.aemeasurable hy.neg.aemeasurable]
  exact congrArg ((L.μ.map X).prod) (D.symmetric θ b)

end Wiener
end Polygon.CornerRate.Motion
