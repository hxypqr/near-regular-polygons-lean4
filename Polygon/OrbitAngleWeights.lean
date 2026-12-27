import Polygon.OrbitAngleLimit
import Polygon.OrbitAngleGaussian

/-! # Area and reflected half-plane contributions in distance coordinates -/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set

def coeff (δ t : ℝ) := eps t / sin δ ^ 2

def weight (δ t : ℝ) := gaussian (coeff δ t) (coeff δ t) (coeff δ t * cos δ)

def image (δ t : ℝ) (z : ℝ × ℝ) := weight δ t z * exp (-2*z.1^2)

variable {δ t : ℝ}

lemma coeff_lt (hd : δ ∈ Ioo 0 π) (ht : 0 < t) :
    |coeff δ t * cos δ| < coeff δ t := by
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  have hb := eps_pos ht
  have ha : 0 < coeff δ t := by unfold coeff; positivity
  have hc : |cos δ| < 1 := by
    nlinarith [sin_sq_add_cos_sq δ,sq_abs (cos δ),sq_pos_of_pos hs]
  rw [abs_mul,abs_of_pos ha]
  exact mul_lt_of_lt_one_right ha hc

lemma weight_int (hd : δ ∈ Ioo 0 π) (ht : 0 < t) :
    Integrable (weight δ t) quadrant := gaussian_int (coeff_lt hd ht) le_rfl

lemma weight_bound (hd : δ ∈ Ioo 0 π) (ht : 0 < t) (z : ℝ × ℝ) :
    ‖weight δ t z‖ ≤ 1 := by
  have hc := abs_lt.mp (coeff_lt hd ht)
  rw [weight,gaussian,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc.2.le) (sq_nonneg (z.1+z.2)),
    mul_nonneg (show 0 ≤ coeff δ t + coeff δ t * cos δ by linarith) (sq_nonneg (z.1-z.2))]

lemma weight_lim (δ : ℝ) (z : ℝ × ℝ) :
    Tendsto (fun t => weight δ t z) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun t => weight δ t z) := by
    simp only [weight,gaussian,coeff,eps]; fun_prop
  simpa [weight,gaussian,coeff,eps] using (h.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))

lemma weight_eval (hd : δ ∈ Ioo 0 π) (ht : 0 < t) :
    (∫ z, weight δ t z ∂quadrant) = sin δ * ((π-δ)/(2*eps t)) := by
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  have hp := eps_pos ht
  have he : coeff δ t * coeff δ t - (coeff δ t * cos δ)^2 = (eps t / sin δ)^2 := by
    unfold coeff
    field_simp
    linear_combination -(sin_sq_add_cos_sq δ)
  have htan : coeff δ t * cos δ / (eps t / sin δ) = tan (π/2 - δ) := by
    rw [coeff,tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub]
    field_simp
  rw [weight,quadrant_gaussian (coeff_lt hd ht) le_rfl (div_pos hp hs) he,htan,
    arctan_tan (by linarith [hd.2]) (by linarith [hd.1])]
  field_simp
  ring

lemma image_eq (δ t : ℝ) :
    image δ t = gaussian (coeff δ t+2) (coeff δ t) (coeff δ t * cos δ) := by
  funext z
  simp only [image,weight,gaussian,← exp_add]
  ring_nf

lemma image_int (hd : δ ∈ Ioo 0 π) (ht : 0 < t) : Integrable (image δ t) quadrant := by
  rw [image_eq]
  exact gaussian_int (coeff_lt hd ht) (by linarith)

lemma image_eval (hd : δ ∈ Ioo 0 π) (ht : 0 < t) :
    (∫ z, image δ t z ∂quadrant) = sin δ *
      ((π/2 + arctan (sinh t / cosh t * (cos δ / sin δ)))/(2*sinh (2*t))) := by
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  have hh := sinh_pos_iff.mpr (show 0 < 2*t by positivity)
  have he : (coeff δ t+2) * coeff δ t - (coeff δ t * cos δ)^2 = (sinh (2*t) / sin δ)^2 := by
    unfold coeff
    field_simp
    linear_combination -(eps t)^2 * (sin_sq_add_cos_sq δ) + (sin δ)^2 * (eps_sq t)
  have htan : coeff δ t * cos δ / (sinh (2*t) / sin δ) =
      sinh t / cosh t * (cos δ / sin δ) := by
    have hs' := sinh_pos_iff.mpr ht
    have hc := cosh_pos t
    rw [coeff,eps,sinh_two_mul]
    field_simp
  rw [image_eq,quadrant_gaussian (coeff_lt hd ht) (by linarith) (div_pos hh hs) he,htan]
  field_simp

end CornerRate.Angle
end Polygon
