import Polygon.CornerRateCameron

/-! The path-space law of Brownian motion before any large-deviation
or reflection results are available. -/

noncomputable section
namespace Polygon.CornerRate.Cameron
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory ShapeRate
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → BridgePath}

structure Raw (μ : Measure Ω) (W : Ω → BridgePath) : Prop where
  measurable : Measurable W
  gaussian : HasGaussianLaw W μ
  centered : ∀ (v : Plane) (b : Motion.Time), (∫ ω, ⟪v,W ω b⟫ ∂μ) = 0
  second : ∀ (v : Plane) (b u : Motion.Time),
    (∫ ω, ⟪v,W ω b⟫ • W ω u ∂μ) = (min u b).val • v

namespace Raw
variable (D : Raw μ W)
include D

lemma mean (t : Motion.Time) (v : Plane) :
    (∫ γ, observe t v γ ∂μ.map W) = 0 := by
  rw [integral_map D.measurable.aemeasurable (observe t v).continuous.aestronglyMeasurable]
  exact D.centered v t

lemma centeredLaw : (∫ γ, id γ ∂μ.map W) = 0 := by
  haveI := D.gaussian.isGaussian_map
  have hi := (IsGaussian.hasGaussianLaw_id (μ := μ.map W)).integrable
  ext t : 1
  apply ext_inner_left ℝ
  intro v
  change (observe t v) (∫ γ, id γ ∂μ.map W) = ⟪v,(0:Plane)⟫
  rw [inner_zero_right]
  rw [← (observe t v).integral_comp_comm hi]
  exact D.mean t v

lemma kernel : Kernel (μ.map W) := by
  haveI := D.gaussian.isGaussian_map
  intro t v s w
  have hg := IsGaussian.hasGaussianLaw_id (μ := μ.map W)
  have hm (a : A) : MemLp a 2 (μ.map W) := (hg.map a).memLp_two
  rw [covariance_eq_sub (hm _) (hm _),D.mean,D.mean,zero_mul,sub_zero,
    integral_map D.measurable.aemeasurable ((hm _).integrable_mul (hm _)).aestronglyMeasurable]
  let X := fun ω => ⟪w,W ω s⟫
  let Y := fun ω => W ω t
  have hx : MemLp X 2 μ := (D.gaussian.map (observe s w)).memLp_two
  have hy : MemLp Y 2 μ := (D.gaussian.map (Motion.evalAt t)).memLp_two
  have hi : Integrable (fun ω => ⟪w,W ω s⟫ • W ω t) μ :=
    memLp_one_iff_integrable.mp (hy.smul hx)
  let F := InnerProductSpace.toDual ℝ Plane v
  have h := F.integral_comp_comm hi
  rw [D.second,map_smul,smul_eq_mul] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with ω
  change F (W ω t) * ⟪w,W ω s⟫ = F (⟪w,W ω s⟫ • W ω t)
  rw [map_smul,smul_eq_mul,mul_comm]

end Raw
end Polygon.CornerRate.Cameron
