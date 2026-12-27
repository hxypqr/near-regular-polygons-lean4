import Polygon.Strip

/-! # Integration over translated cutoff profiles -/

noncomputable section
namespace Polygon.Trials.Slab
open MeasureTheory Filter Set
open scoped ContDiff

def shifted (H g : Plane → ℝ) (f : ℝ → ℝ) (q : Plane × ℝ) := g q.1 * f (H q.1 - q.2)

theorem shifted_average {H g : Plane → ℝ} {f : ℝ → ℝ} (hH : Continuous H)
    (hg : Continuous g) (hgi : Integrable g) (hf : Continuous f) (hfi : Integrable f) :
    Integrable (shifted H g f) (volume.prod volume) ∧
      (∫ q, shifted H g f q ∂volume.prod volume) = (∫ p, g p) * ∫ r, f r := by
  have hm : Continuous (shifted H g f) := by
    unfold shifted
    fun_prop
  have hi : Integrable (shifted H g f) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall (fun p => (hfi.comp_sub_left (H p)).const_mul (g p))
    apply (hgi.norm.mul_const (∫ r, ‖f r‖)).congr
    refine Eventually.of_forall (fun p => ?_)
    simp only [shifted,norm_mul,integral_const_mul]
    rw [integral_sub_left_eq_self (fun r => ‖f r‖) volume (H p)]
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [shifted,integral_const_mul,integral_sub_left_eq_self,integral_mul_const]

variable {φ : ℝ → ℝ}

lemma square_integrable (hs : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun r => (φ r)^2) := by
  apply (hs.pow 2).integrable_of_hasCompactSupport
  simpa only [pow_two,Pi.mul_def] using (show HasCompactSupport (φ*φ) from hc.mul_left)

theorem cross_zero (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun r => φ r * deriv φ r) ∧ (∫ r, φ r * deriv φ r) = 0 := by
  have hd := hs.continuous_deriv (by simp)
  have hi : Integrable (fun r => φ r * deriv φ r) :=
    (hs.continuous.mul hd).integrable_of_hasCompactSupport
      (show HasCompactSupport (φ * deriv φ) from hc.mul_right)
  have hj : Integrable (fun r => deriv φ r * φ r) :=
    (hd.mul hs.continuous).integrable_of_hasCompactSupport
      (show HasCompactSupport (deriv φ * φ) from hc.mul_left)
  have hq : Integrable (fun r => φ r * φ r) := by
    simpa only [pow_two] using square_integrable hs.continuous hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=(1:ℝ)) (f:=φ) (g:=φ)
    hj hi hq (fun t _ => hs.differentiable (by simp) t) (fun t _ => hs.differentiable (by simp) t)
  change (∫ r, φ r * deriv φ r) = -(∫ r, deriv φ r * φ r) at h
  simp_rw [show ∀ r, deriv φ r * φ r = φ r * deriv φ r from fun r => mul_comm _ _] at h
  exact ⟨hi,by linarith⟩

end Polygon.Trials.Slab
