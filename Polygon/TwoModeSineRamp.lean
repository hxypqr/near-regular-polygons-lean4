import Mathlib

/-! # A smooth truncation of small positive values with uniformly bounded slope -/
noncomputable section
namespace Polygon.Trials
open Real Set MeasureTheory Filter
open scoped ContDiff Topology

namespace HalfWave
variable {l δ t x : ℝ}

def ramp (t : ℝ) := t * Real.smoothTransition (t - 1)

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  unfold ramp
  fun_prop

theorem ramp_zero (ht : t ≤ 1) : ramp t = 0 := by
  rw [ramp,smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht),mul_zero]

theorem ramp_high (ht : 2 ≤ t) : ramp t = t := by
  rw [ramp,smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1),mul_one]

theorem ramp_bound : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → ‖deriv ramp t‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn
    (ramp_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun t ht => ?_⟩
  rcases le_or_gt t 2 with h|h
  · exact (hM t ⟨ht,h⟩).trans (le_max_left _ _)
  have he : ramp =ᶠ[𝓝 t] id := by
    filter_upwards [lt_mem_nhds h] with y hy using ramp_high hy.le
  rw [he.deriv_eq,deriv_id,norm_one]
  exact le_max_right _ _

def clip (δ t : ℝ) := δ * ramp (t/δ)

theorem clip_smooth (δ : ℝ) : ContDiff ℝ ∞ (clip δ) :=
  contDiff_const.mul (ramp_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => t/δ) by fun_prop))

theorem clip_zero (hδ : 0 < δ) (ht : t ≤ δ) : clip δ t = 0 := by
  rw [clip,ramp_zero ((div_le_iff₀ hδ).mpr (by simpa)),mul_zero]

theorem clip_high (hδ : 0 < δ) (ht : 2*δ ≤ t) : clip δ t = t := by
  rw [clip,ramp_high ((le_div_iff₀ hδ).mpr ht),mul_div_cancel₀ _ hδ.ne']

theorem clip_le (hδ : 0 < δ) (t : ℝ) : ‖clip δ t‖ ≤ ‖t‖ := by
  rw [clip,ramp,← mul_assoc,mul_div_cancel₀ _ hδ.ne',norm_mul,
    Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (smoothTransition.le_one _)

theorem clip_deriv (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (clip δ) (deriv ramp (t/δ)) t := by
  have hd := (ramp_smooth.differentiable (by simp) (t/δ)).hasDerivAt
  have he := (hd.comp t ((hasDerivAt_id' t).div_const δ)).const_mul δ
  have eq : δ * (deriv ramp (t/δ) * (1/δ)) = deriv ramp (t/δ) := by
    field_simp
  rw [eq] at he
  exact he

end HalfWave
end Polygon.Trials
