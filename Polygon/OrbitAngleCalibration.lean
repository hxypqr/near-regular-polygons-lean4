import Polygon.TailArcAngle

/-! # Calibration of the corner coefficient from a bridge maximum pair

The maxima concern two scalar projections of the standard pinned
path. The argument uses neither a spectral statement about sectors
nor estimates of heat kernels at the vertices of an arbitrary polygon.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set Tangential Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def bridge : Law Construction.Pair := Construction.standardLaw Kernel.heat_diagonal

lemma compact (ω : Construction.Pair) : IsCompact (bridge.path ω) :=
  (Construction.standardMotion Kernel.heat_diagonal).compact ω

lemma tail : ProjectionTail bridge := Construction.standardProjection Kernel.heat_diagonal

theorem classical_of_maxima (h : ∀ δ ∈ Ioo 0 π, ProjectionPair bridge δ) :
    ClassicalPolygon := by
  intro m θ δ F
  have hlim := F.corner_limit (L:=bridge) (Tail.Fan.angleBounds F.tangentBody) compact
  rw [fan_expected (tail.mean compact) (tail.second compact) θ δ F.gap
    (fun i => h _ (F.gap i))] at hlim
  have he (i) : Angles.ratio (δ i) = π/(π-δ i) := by
    rw [Angles.ratio,show 1-δ i/π = (π-δ i)/π by field_simp,inv_div]
  simp_rw [he,one_div,inv_div] at hlim
  have ht : Tendsto (fun t : ℝ => sqrt (2*t)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hl.const_mul 2).sqrt
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact show 0 < sqrt (2*t) by positivity
  have h' := (hlim.comp ht).div_const (2*π)
  rw [mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply,scale_bridge (show 0 < sqrt (2*t) by positivity),
    sq_sqrt (show 0 ≤ 2*t by positivity),mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end CornerRate.Angle
end Polygon
