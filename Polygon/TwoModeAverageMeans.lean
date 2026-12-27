import Polygon.TwoModeAveragePoint
import Polygon.TwoModeAverageShift

/-! # Exact mass and energy identities averaged over all slab positions -/

noncomputable section
namespace Polygon.Trials.Slab
open MeasureTheory Filter
open scoped ContDiff

variable (x v : Plane) {φ : ℝ → ℝ} {u : Plane → ℝ}

lemma height_continuous : Continuous (height x v) :=
  (show Differentiable ℝ (height x v) from
    fun p => (height_deriv x v p).differentiableAt).continuous

theorem average_mass (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : Smooth u) :
    Integrable (fun a => mass (localized x v φ u a)) ∧
      (∫ a, mass (localized x v φ u a)) = mass u * ∫ r, (φ r)^2 := by
  let f := shifted (height x v) (fun p => (u p)^2) (fun r => (φ r)^2)
  obtain ⟨hi,he⟩ := shifted_average (height_continuous x v) (hu.cd.continuous.pow 2)
    hu.mass_int (hs.continuous.pow 2) (square_integrable hs.continuous hc)
  have hx : (fun a => mass (localized x v φ u a)) = fun a => ∫ p, f (p,a) := by
    funext a
    unfold mass
    apply integral_congr_ae
    filter_upwards with p
    simp only [localized,Pi.mul_apply,Function.comp_apply,f,shifted,mul_pow,mul_comm]
  rw [hx]
  exact ⟨hi.integral_prod_right,(integral_prod_symm _ hi).symm.trans he⟩

theorem average_energy (hv : ‖v‖ = 1) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hu : Smooth u) :
    Integrable (fun a => energy (localized x v φ u a)) ∧
      (∫ a, energy (localized x v φ u a)) =
        energy u * (∫ r, (φ r)^2) + mass u * ∫ r, (deriv φ r)^2 := by
  have hH := height_continuous x v
  have hd := hs.continuous_deriv (by simp)
  have hu' := hu.cd.continuous_fderiv (by simp)
  let c := fun p => 2 * fderiv ℝ u p v * u p
  have hcc : Continuous c :=
    (continuous_const.mul (hu'.clm_apply continuous_const)).mul hu.cd.continuous
  have hci : Integrable c := hcc.integrable_of_hasCompactSupport
    (show HasCompactSupport ((fun p => 2 * fderiv ℝ u p v) * u) from hu.cp.mul_left)
  obtain ⟨hcross,hzero⟩ := cross_zero hs hc
  obtain ⟨ha,ha'⟩ := shifted_average hH (hu'.norm.pow 2) hu.energy_int
    (hs.continuous.pow 2) (square_integrable hs.continuous hc)
  obtain ⟨hb,hb'⟩ := shifted_average hH (hu.cd.continuous.pow 2) hu.mass_int
    (hd.pow 2) (square_integrable hd hc.deriv)
  obtain ⟨hf,hf'⟩ := shifted_average hH hcc hci (hs.continuous.mul hd) hcross
  let F := fun q : Plane × ℝ => ‖fderiv ℝ (localized x v φ u q.2) q.1‖^2
  have he : F = shifted (height x v) (fun p => ‖fderiv ℝ u p‖^2) (fun r => (φ r)^2) +
      shifted (height x v) (fun p => (u p)^2) (fun r => (deriv φ r)^2) +
      shifted (height x v) c (fun r => φ r * deriv φ r) :=
    funext (fun q => pointwise_energy x v hv hs hu q.2 q.1)
  have hi : Integrable F (volume.prod volume) := by
    rw [he]
    exact (ha.add hb).add hf
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ a, ∫ p, F (p,a)) = _
  rw [← integral_prod_symm F hi,he]
  erw [integral_add' (ha.add hb) hf,integral_add' ha hb,ha',hb',hf',hzero,mul_zero,add_zero]
  rfl

end Polygon.Trials.Slab
