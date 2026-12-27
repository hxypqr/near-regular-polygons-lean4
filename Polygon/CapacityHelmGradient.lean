import Polygon.CapacityHelmConvolution

/-! Every fixed-radius local mean is a global smooth extension with
uniform Lipschitz bounds on all first directional derivatives. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff NNReal

local instance grad_haar : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def mollify (f : Plane → ℝ) (Λ r : ℝ) (x : Plane) :=
  mean (center f Λ x) r * weight⁻¹

variable {r Λ M : ℝ} {f : Plane → ℝ} {L : ℝ≥0} {U : Set Plane} {x v : Plane}

lemma mollify_smooth (hr : 0 < r) (hf : Continuous f) (Λ : ℝ) :
    ContDiff ℝ ∞ (mollify f Λ r) :=
  (mean_smooth (lift_cont Λ hf) hr).mul contDiff_const

lemma mollify_eq (hr : 0 < r) (hΛ : 0 ≤ Λ) (hf : Continuous f) (he : Equation U f Λ)
    (hb : closedBall x r ⊆ U) : mollify f Λ r x = f x := by
  rw [mollify,mean_value hf he hΛ hr hb,mul_inv_cancel_right₀ weight_pos.ne']

lemma mollify_deriv (hr : 0 < r) (hf : Continuous f) (Λ : ℝ) (x v : Plane) :
    fderiv ℝ (mollify f Λ r) x v = weight⁻¹ * gradMean (lift f Λ) r x (v,0) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let T := ContinuousLinearMap.inl ℝ Plane ℝ
  have hm : HasFDerivAt (mollify f Λ r)
      (weight⁻¹ • (gradMean (lift f Λ) r x).comp T) x := by
    rw [grad_eq]
    have hs := (cp_h hr).hasFDerivAt_convolution_right L
      ((lift_cont Λ hf).locallyIntegrable (μ:=volume)) ((smooth_h r).of_le (by simp)) (x,0)
    unfold mollify center
    simp_rw [mean_eq]
    exact (hs.comp x T.hasFDerivAt).mul_const _
  rw [hm.fderiv]
  rfl

def modulus (L : ℝ≥0) (M r : ℝ) : ℝ≥0 :=
  (weight⁻¹ * L * ∫ p, cost M r p).toNNReal

theorem derivative_lip (hr : 0 < r) (hM : Λ ≤ M) (hf : LipschitzWith L f) (hv : ‖v‖ = 1) :
    LipschitzWith (modulus L M r) (fun p => fderiv ℝ (mollify f Λ r) p v) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm_sub,mollify_deriv hr hf.continuous,mollify_deriv hr hf.continuous,← mul_sub,
    norm_mul,Real.norm_of_nonneg (inv_pos.mpr weight_pos).le]
  let D := gradMean (lift f Λ) r p - gradMean (lift f Λ) r q
  have ht : ‖D (v,0)‖ ≤ ‖D‖ := by
    simpa [Prod.norm_def,hv] using D.le_opNorm (v,0)
  have hh := mul_le_mul_of_nonneg_left (ht.trans (grad_bound hr hM hf p q)) (inv_pos.mpr weight_pos).le
  refine hh.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact le_of_eq (by ring)

end Polygon.Strict.Helm.Lift
