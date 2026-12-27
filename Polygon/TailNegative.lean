import Polygon.TailMoment

/-! A pole behind the vertex of the sector contributes zero. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

variable {v : ℂ} {a t : ℝ}

lemma moment_negative (hv : OnRay v) (ha : a < 0) :
    Tendsto (moment v a 1) atTop (𝓝 0) := by
  let C := ‖v‖ * 1 / (|a|/2)^1
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hg := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0).integrable.mul_const C
  have h : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ‖pole v a 1 t s‖ ≤ exp (-t*s) * C := by
    filter_upwards with s
    refine (pole_bound hv ha.ne 1 t s).trans ?_
    have he : exp (t*a) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le ha.le)
    unfold C
    gcongr
  refine (norm_integral_le_of_norm_le hg h).trans ?_
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
  simp

theorem jump_negative (ha : a < 0) (ht : 0 < t) : jump a 1 t = 0 := by
  have hh := (moment_negative lo_on ha).sub (moment_negative hi_on ha)
  rw [sub_zero] at hh
  refine tendsto_nhds_unique tendsto_const_nhds (hh.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact jump_const ha.ne hr ht

end Polygon.Tail
