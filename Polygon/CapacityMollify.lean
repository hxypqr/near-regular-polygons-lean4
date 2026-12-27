import Polygon.Basic

/-! Approximation by smooth functions preserving a Lipschitz bound. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped NNReal ContDiff Convolution

theorem mollify {f : Plane → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith L g ∧
      ∀ x, dist (g x) (f x) ≤ L*ε := by
  let φ : ContDiffBump (0 : Plane) := ⟨ε / 2,ε,half_pos hε,half_lt_self hε⟩
  let g := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hi (x : Plane) : Integrable (fun y => φ.normed volume y * f (x-y)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (n := ⊤)).continuous hf.continuous.locallyIntegrable x
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hf.continuous.locallyIntegrable,?_,?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm]
    change ‖(∫ z, φ.normed volume z * f (x-z)) - ∫ z, φ.normed volume z * f (y-z)‖ ≤ _
    rw [← integral_sub (hi x) (hi y)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have ht := (φ.integrable_normed (μ := volume)).mul_const ((L : ℝ)*dist x y)
    refine (integral_mono ((hi x).sub (hi y)).norm ht ?_).trans_eq ?_
    · intro z
      simp only [Pi.sub_apply,← mul_sub,norm_mul,Real.norm_eq_abs,
        abs_of_nonneg (φ.nonneg_normed (μ := volume) z)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed z)
      simpa only [dist_sub_right,Real.dist_eq] using hf.dist_le_mul (x-z) (y-z)
    rw [integral_mul_const,φ.integral_normed,one_mul]
  intro x
  apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  exact fun y hy => (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.coe_nonneg)

end Polygon.Capacity.Dirichlet
