import Polygon.CapacityHelmHorizontal
import Polygon.CapacityHelmHeight
import Polygon.CapacityHelmLiftSmooth

/-! The two sliced integration identities cancel. Thus the normalized
averages of the lifted solution have zero derivative in the radius. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open MeasureTheory Filter Topology Metric Set

variable {r Λ : ℝ} {x : Plane} {f : Plane → ℝ} {U : Set Plane}

def center (f : Plane → ℝ) (Λ : ℝ) (x : Plane) := translate (lift f Λ) x

lemma center_cont (Λ : ℝ) (hf : Continuous f) (x : Plane) :
    Continuous (center f Λ x) := translate_cont (lift_cont Λ hf) x

lemma center_apply (f : Plane → ℝ) (Λ : ℝ) (x y : Plane) (s : ℝ) :
    center f Λ x (y,s) = f (y+x) * height Λ s := by simp [center,translate,lift]

lemma horizontal_part (hf : Continuous f) (he : Equation U f Λ)
    (hr : 0 < r) (hb : closedBall x r ⊆ U) :
    (∫ p, center f Λ x p * horiz r p) = -Λ * ∫ p, center f Λ x p * bump r p := by
  have hc := center_cont Λ hf x
  rw [Measure.volume_eq_prod Plane ℝ,integral_prod_symm _ (mul_integrable hc (cont_horizontal r) (cp_horiz hr)),
    integral_prod_symm _ (mul_integrable hc (cont_bump r) (cp_bump hr)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  simp_rw [center_apply,mul_comm (f _ ) (height Λ _),mul_assoc]
  rw [integral_const_mul,integral_const_mul,horiz_integral he hr hb]
  ring

lemma vertical_part (hf : Continuous f) (hΛ : 0 ≤ Λ) (hr : 0 < r) (x : Plane) :
    (∫ p, center f Λ x p * vertical r p) = Λ * ∫ p, center f Λ x p * bump r p := by
  have hc := center_cont Λ hf x
  rw [Measure.volume_eq_prod Plane ℝ,integral_prod _ (mul_integrable hc (cont_vertical r) (cp_vertical hr)),
    integral_prod _ (mul_integrable hc (cont_bump r) (cp_bump hr)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp_rw [center_apply,mul_assoc]
  rw [integral_const_mul,integral_const_mul,axis_integral hΛ hr]
  ring

theorem harmonic (hf : Continuous f) (he : Equation U f Λ) (hΛ : 0 ≤ Λ)
    (hr : 0 < r) (hb : closedBall x r ⊆ U) :
    HasDerivAt (mean (center f Λ x)) 0 r := by
  have hm := mean_deriv hr (center_cont Λ hf x)
  rwa [horizontal_part hf he hr hb,vertical_part hf hΛ hr,neg_mul,neg_add_cancel,zero_div] at hm

end Polygon.Strict.Helm.Lift
