import Polygon.TailDifference

/-! Continuity at time zero after cancellation between opposite levels. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory
variable {v : ℂ} {a t : ℝ}

lemma diff_phase (v : ℂ) (a t s : ℝ) :
    phase v a t s * diff v a s = pole v a 1 t s -
      Complex.exp (2*t*(a:ℂ)) * pole v (-a) 1 t s := by
  have he : Complex.exp (2*t*(a:ℂ)) * phase v (-a) t s = phase v a t s := by
    rw [phase,phase,← Complex.exp_add]
    unfold shift
    push_cast
    congr 1
    ring
  rw [diff,pole,pole,pow_one,pow_one,mul_sub,← mul_div_assoc,
    ← mul_div_assoc,← mul_div_assoc,mul_left_comm (Complex.exp _) v,he,mul_comm _ v]

lemma diff_limit (hv : OnRay v) (ha : 0 < a) :
    Tendsto (fun t : ℝ => moment v a 1 t -
      Complex.exp (2*t*(a:ℂ)) * moment v (-a) 1 t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ s in Ioi (0:ℝ), diff v a s)) := by
  have hin := ((diff_int hv ha).norm.const_mul (exp a)).integrableOn (s := Ioi 0)
  have hh : Tendsto (fun t : ℝ => ∫ s in Ioi (0:ℝ), phase v a t s * diff v a s)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ s in Ioi (0:ℝ), diff v a s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => exp a * ‖diff v a s‖)
      (Eventually.of_forall fun t => (Continuous.mul (by unfold phase shift;fun_prop)
        (diff_cont hv ha)).aestronglyMeasurable) ?_ hin ?_
    · filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)]
        with t ht ht'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul,phase_norm hv]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (norm_nonneg _)
      nlinarith [mul_nonneg (mem_Ioi.mp ht).le (mem_Ioi.mp hs).le,ht'.2]
    · filter_upwards with s
      have ht : Continuous (fun t : ℝ => phase v a t s * diff v a s) := by
        unfold phase
        fun_prop
      simpa only [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using
        (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [moment,moment,← integral_const_mul,
    ← integral_sub (pole_int hv ha.ne' 1 ht)
      ((pole_int hv (neg_ne_zero.mpr ha.ne') 1 ht).integrable.const_mul _)]
  exact integral_congr_ae (ae_of_all _ (diff_phase v a t))

end Polygon.Tail
