import Polygon.CornerRateKernelIntegrals
import Polygon.CornerRateKernelAnnuli
import Polygon.CornerRateKernelLebesgue
import Polygon.CornerRateKernelLayers

/-! # Approximate identity at almost every starting point
The Gaussian upper bound gives convergence against an arbitrary
Dirichlet energy vector, including vectors with no pointwise continuity. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Topology Set Real Tail.Physical Metric
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
variable {K : Body}

def Represents (K : Body) (w : ℝ → Plane → H K) : Prop :=
  ∀ t > 0, ∀ x, killed K t x =ᵐ[volume] ⇑(embed K (w t x))

lemma osc_limit {w : ℝ → Plane → H K} (h : Represents K w) (v : H K) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun t => ∫ y, killed K t x y * |embed K v y - embed K v x|)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  haveI : IsProbabilityMeasure Construction.standard :=
    Construction.standard_raw.gaussian.isProbabilityMeasure
  filter_upwards [lebesgue (embed_integrable v)] with x hx
  obtain ⟨⟨C,_,hb⟩,hl⟩ := hx
  let f := fun y => |embed K v y - embed K v x|
  let m := fun r => ∫ y in closedBall x r, f y
  have hf (y) : 0 ≤ f y := abs_nonneg _
  have hi : LocallyIntegrable f volume :=
    by
      intro z
      obtain ⟨s,hs,his⟩ := ((embed_integrable v).locallyIntegrable.sub
        (locallyIntegrable_const (embed K v x))) z
      exact ⟨s,hs,his.abs⟩
  have hm (r) : 0 ≤ m r := integral_nonneg hf
  obtain ⟨hs,ht⟩ := layers hm hb hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (hp : 0 < t)
    exact integral_nonneg fun y => mul_nonneg (pos_kernel K hp x y) (hf y)
  filter_upwards [self_mem_nhdsWithin] with t (hp : 0 < t)
  refine annuli (x:=x) hp hf hi (osc_integrable hp v _ (h t hp x)) ?_ (hs t hp)
  intro y
  apply mul_le_mul_of_nonneg_right _ (hf y)
  exact mul_le_of_le_one_right (by positivity) (by simp)

end Polygon.CornerRate.Kernel
