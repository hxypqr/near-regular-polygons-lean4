import Polygon.OrbitAngleLaplace

/-! A single Fubini computation applies to both the geometric and
the diffracted terms of the Sommerfeld representation. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

variable {μ : Measure ℝ} {X g : ℝ → ℝ} {a u : ℝ}

lemma param_continuous (hX : Continuous X) (h : ∀ x, X x ≤ 1)
    (hc : Continuous g) (hg : Integrable g μ) (hu : 0 < u) :
    ContinuousAt (fun u => ∫ x, exp (u*X x) * g x ∂μ) u := by
  refine continuousAt_of_dominated ?_ ?_ (hg.norm.const_mul (exp (u+1))) ?_
  · exact Eventually.of_forall fun v => (show Continuous (fun x => exp (v*X x)*g x) by
      fun_prop).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds hu,gt_mem_nhds (lt_add_one u)] with v hv hv'
    exact ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        ((mul_le_of_le_one_right hv.le (h x)).trans hv'.le)) (norm_nonneg _)
  exact ae_of_all _ fun x => by fun_prop

theorem transform [SigmaFinite μ] (hX : Continuous X) (h : ∀ x, X x ≤ 1)
    (hc : Continuous g) (hg : Integrable g μ) (ha : 1 < a) :
    IntegrableOn (fun u => exp (-(a*u)) * ∫ x, exp (u*X x) * g x ∂μ) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), exp (-(a*u)) * ∫ x, exp (u*X x) * g x ∂μ) =
      ∫ x, g x / (a - X x) ∂μ := by
  let F (u x : ℝ) := exp ((X x-a)*u) * g x
  have he (u : ℝ) : exp (-(a*u)) * (∫ x, exp (u*X x) * g x ∂μ) = ∫ x, F u x ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    rw [show (X x-a)*u = -(a*u)+u*X x by ring,exp_add,mul_assoc]
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod μ) := by
    have hf := integrableOn_exp_mul_Ioi (sub_neg.mpr ha) 0
    have hj : Continuous (Function.uncurry F) := by unfold Function.uncurry F;fun_prop
    refine (hf.mul_prod hg.norm).mono' hj.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi)] with z hz
    change ‖exp ((X z.2-a)*z.1) * g z.2‖ ≤ exp ((1-a)*z.1) * ‖g z.2‖
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub (h _) le_rfl) (le_of_lt hz))) (norm_nonneg _)
  simp_rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  unfold F
  rw [integral_mul_const,integral_exp_mul_Ioi (sub_neg.mpr ((h x).trans_lt ha)),
    mul_zero,exp_zero,← neg_sub a (X x),neg_div_neg_eq]
  ring

end Polygon.CornerRate.Angle.Sommerfeld
