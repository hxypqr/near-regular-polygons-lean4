import Polygon.CornerRateKernelMollifyBound
import Polygon.CornerRateKernelEnergy

/-! A distributional test inequality implies membership in the Dirichlet
energy space, with the sharp bound on the squared norm. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set Metric MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Convolution Pointwise

namespace Mollification

def bump (i : ℕ) : ContDiffBump (0 : Plane) :=
  let ε := 1 / ((i : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

lemma support {K : Body} {f : Plane → ℝ} (hf : ∀ x, x ∉ K.pts → f x = 0) (i : ℕ) :
    tsupport (smoothen (bump i) f) ⊆ cthickening 1 K.pts := by
  refine closure_minimal ?_ isClosed_cthickening
  unfold smoothen
  refine (support_convolution_subset (lsmul ℝ ℝ)).trans ?_
  rw [(bump i).support_normed_eq]
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hz' : z ∈ K.pts := by_contra fun h => hz (hf z h)
  apply mem_cthickening_of_dist_le _ z _ _ hz'
  have hr : (bump i).rOut ≤ 1 := by
    change 1 / ((i : ℝ) + 1) ≤ 1
    exact div_le_self zero_le_one (by simp)
  rw [dist_eq_norm, add_sub_cancel_right]
  exact (mem_ball_zero_iff.mp hy).le.trans hr

lemma smooth {K : Body} {f : Plane → ℝ} (hi : Integrable f volume)
    (hf : ∀ x, x ∉ K.pts → f x = 0) (i : ℕ) : Trials.Smooth (smoothen (bump i) f) :=
  ⟨(bump i).hasCompactSupport_normed.contDiff_convolution_left _
      (bump i).contDiff_normed hi.locallyIntegrable,
    K.compact.cthickening.of_isClosed_subset (isClosed_tsupport _) (support hf i)⟩

lemma ae_limit {f : Plane → ℝ} (hi : Integrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun i => smoothen (bump i) f x) atTop (𝓝 (f x)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump) (K := 2) ?_ ?_ hi.locallyIntegrable
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine Eventually.of_forall fun i => ?_
  change (bump i).rOut ≤ 2 * ((bump i).rOut / 2)
  linarith

end Mollification

open Mollification

theorem energy_of_lap_bound (K : Body) (f : Plane → ℝ) (hi : Integrable f volume)
    (hf : ∀ x, x ∉ K.pts → f x = 0) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ u : Plane → ℝ, ∀ hu : Trials.Smooth u, ∀ z : Plane,
      2 * (-(∫ x, f x * Strict.lap u (x + z))) ≤ M + ‖(Strict.pair hu).2‖ ^ 2) :
    ∃ w : Tail.Physical.H K, f =ᵐ[volume] ⇑(Tail.Physical.embed K w) ∧ ‖w‖ ≤ Real.sqrt M :=
  energy_of_smooth_limit K f hf (fun i => smoothen (bump i) f) (smooth hi hf)
    (Mollification.support hf) (fun i => energy _ hi (smooth hi hf i) hM hb) (ae_limit hi)

end Polygon.CornerRate.Kernel
