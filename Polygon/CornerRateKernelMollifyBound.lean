import Polygon.StrictGreen

/-! Integrating translated test inequalities against a nonnegative bump
transfers the Laplacian estimate to the mollified function. -/

noncomputable section
namespace Polygon.CornerRate.Kernel.Mollification
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped ContDiff Convolution RealInnerProductSpace

def smoothen (φ : ContDiffBump (0 : Plane)) (f : Plane → ℝ) : Plane → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma average (φ : ContDiffBump (0 : Plane)) {f v : Plane → ℝ}
    (hi : Integrable f volume) (hv : Trials.Smooth v) {B : ℝ}
    (hb : ∀ z : Plane, 2 * (-(∫ x, f x * v (x + z))) ≤ B) :
    2 * (-(∫ x, smoothen φ f x * v x)) ≤ B := by
  let F := fun x z => φ.normed volume z * f (x - z) * v x
  have hφ := φ.integrable_normed (μ := volume)
  have h₀ : Integrable (fun p : Plane × Plane => φ.normed volume p.2 * f (p.1 - p.2))
      (volume.prod volume) := hφ.convolution_integrand (lsmul ℝ ℝ) hi
  obtain ⟨C, hC⟩ := hv.cp.exists_bound_of_continuous hv.cd.continuous
  have hF : Integrable (Function.uncurry F) (volume.prod volume) :=
    h₀.mul_bdd (hv.cd.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hC p.1)
  have he (z : Plane) :
      (∫ x, F x z) = φ.normed volume z * ∫ x, f x * v (x + z) := by
    rw [← integral_add_right_eq_self (fun x => F x z) z, ← integral_const_mul]
    simp only [F, add_sub_cancel_right, mul_assoc]
  have hf (x : Plane) : (∫ z, F x z) = smoothen φ f x * v x :=
    integral_mul_const _ _
  calc
    _ = ∫ z, (-2 : ℝ) * (∫ x, F x z) := by
      rw [integral_const_mul, ← integral_integral_swap hF]
      simp_rw [hf]
      ring
    _ ≤ ∫ z, φ.normed volume z * B := by
      have hfi : Integrable (fun z => ∫ x, F x z) volume := hF.integral_prod_right
      refine integral_mono (hfi.const_mul _) (hφ.mul_const B) (fun z => ?_)
      rw [he]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb z) (φ.nonneg_normed z))
      exact le_of_eq (by ring)
    _ = B := by rw [integral_mul_const, φ.integral_normed, one_mul]

lemma energy (φ : ContDiffBump (0 : Plane)) {f : Plane → ℝ} (hi : Integrable f volume)
    (hu : Trials.Smooth (smoothen φ f)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ u : Plane → ℝ, ∀ hu : Trials.Smooth u, ∀ z : Plane,
      2 * (-(∫ x, f x * Strict.lap u (x + z))) ≤ M + ‖(Strict.pair hu).2‖ ^ 2) :
    ‖(Strict.pair hu).2‖ ≤ Real.sqrt M := by
  have h := average φ hi (Strict.lap_smooth hu) (hb _ hu)
  have he := Strict.green_smooth hu hu
  rw [real_inner_self_eq_norm_sq, Strict.mass_inner] at he
  rw [← he] at h
  exact (Real.le_sqrt (norm_nonneg _) hM).mpr (by linarith)

end Polygon.CornerRate.Kernel.Mollification
