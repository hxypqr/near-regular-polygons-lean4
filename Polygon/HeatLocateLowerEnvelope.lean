import Polygon.HeatLocateLowerContinuity
import Polygon.HeatLocateLowerRadii

/-! A common integrable pathwise majorant for the normalized second heat
remainder along a convergent family. It holds for every positive scale. -/
noncomputable section
namespace Polygon.HeatSample
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion CornerRate
variable {P : ℕ → Body} {K : Body}

namespace Lower
variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} 

def residue (L : Law Ω) (K : Body) (s : ℝ) : Ω → ℝ :=
  deviation L K (fun ω => surfaceIntegral (planar_measure.planar.surface K).ν (L.path ω)) s

theorem residue_integral (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (K : Body) {s : ℝ} (hs : 0 < s) :
    Integrable (residue L K s) L.μ ∧ (∫ ω, residue L K s ω ∂L.μ) = corner K s := by
  haveI := L.prob
  let D := planar_measure.planar.surface K
  haveI := D.finite
  have hi : Integrable (fun ω => surfaceIntegral D.ν (L.path ω)) L.μ :=
    (support_prod D.ν hc (ht.mean hc)).integral_prod_right
  have he := surface_mean hc (ht.mean hc) D.total
  have hm := sample_integrable L K hs
  have ha : Integrable (fun _ : Ω => area K) L.μ := integrable_const _
  refine ⟨(((hm.sub ha).add (hi.const_mul s)).div_const (s^2)),?_⟩
  change (∫ ω, (sample K s L.path ω - area K + s * surfaceIntegral D.ν (L.path ω)) / s^2 ∂L.μ) = _
  have hh : Integrable (fun ω => sample K s L.path ω - area K) L.μ := hm.sub ha
  rw [integral_div, integral_add hh (hi.const_mul s),integral_sub hm ha,
    integral_const_mul,he,← L.formula K hs,integral_const,probReal_univ,one_smul,corner]
  ring

theorem envelope (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0))
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L) :
    ∃ B : Ω → ℝ, Integrable B L.μ ∧
      ∀ᶠ i in atTop, ∀ s : ℝ, 0 < s → ∀ ω, ‖residue L (P i) s ω‖ ≤ B ω := by
  obtain ⟨c,r,R,hr,hR,hi⟩ := common_radii h
  obtain ⟨ha,hp⟩ := area_perimeter_limit h
  let C := max (2*R/r) (2/r)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2/r) (le_max_right _ _)
  let M := C^2 * volume.real (closedBall (0:Plane) 1) +
    ((area K + 1) * C^2 + (perimeter K + 1) * C)
  refine ⟨_, (boxRadius_sq_integrable (ht.second hc)).const_mul M,?_⟩
  filter_upwards [hi,ha.eventually (gt_mem_nhds (lt_add_one _)),
    hp.eventually (gt_mem_nhds (lt_add_one _))] with i hi' ha' hp' s hs ω
  let D := physicalAt planar_measure.planar
    (show Essential (P i) ∅ from fun _ _ => empty_subset _) hr hR hi'.1 hi'.2
  have hd : D.constant ≤ M := by
    exact add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_right ha'.le (sq_nonneg C))
      (mul_le_mul_of_nonneg_right hp'.le hC.le))
  exact (D.bound L (hc ω) hs).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))

theorem uniform_bound (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0))
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in atTop, ∀ s : ℝ, 0 < s → |corner (P i) s| ≤ M := by
  obtain ⟨B,hB,hb⟩ := envelope h hc ht
  refine ⟨|∫ ω, B ω ∂L.μ|,abs_nonneg _,?_⟩
  filter_upwards [hb] with i hi s hs
  rw [← (residue_integral hc ht (P i) hs).2,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hB (Eventually.of_forall (hi s hs))).trans (le_abs_self _)

end Lower
end Polygon.HeatSample

