import Polygon.OrbitWordParamConeIncidence

/-! # Closed heat response in physical radii and angular separations -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Angle.Geometric
variable {x y : Plane} {t : ℝ}

def rayResponse (t ω r s ψ : ℝ) :=
  exp (-((r^2+s^2)/(4*t))) / (2*t*ω*π) *
    sheet (π/ω) (r*s/(2*t)) (π*ψ/ω)

lemma azimuth_scale {r : ℝ} (hr : 0 < r) (x : Plane) :
    azimuth (r • x) = azimuth x := by
  rw [azimuth,azimuth,norm_smul,Real.norm_of_nonneg hr.le,PiLp.smul_apply,smul_eq_mul,
    ← mul_neg,mul_div_mul_left _ _ hr.ne']

lemma eval_azimuth (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) :
    eval δ (‖x‖^2) (azimuth x / (π-δ)) = x := by
  rw [eval,mul_div_cancel₀ _ (sub_pos.mpr hd.2).ne']
  exact (azimuth_data hd hx).2.2

lemma angular_unit (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) :
    azimuth x/(π-δ) ∈ Ioo (0:ℝ) 1 :=
  let ha := (azimuth_data hd hx).2.1
  let hp := sub_pos.mpr hd.2
  ⟨div_pos ha.1 hp,(div_lt_one hp).mpr ha.2⟩

lemma ratio_eq (δ : ℝ) : Angles.ratio δ = π/(π-δ) := by
  rw [Angles.ratio,show 1-δ/π = (π-δ)/π by field_simp,inv_div]

lemma raw_half (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) (hy : y ∈ cone δ)
    (h₁ : admissible (π-δ) (azimuth x - azimuth y))
    (h₂ : admissible (π-δ) (azimuth x + azimuth y)) :
    kernel δ (1/2) x y = exp (-((‖x‖^2+‖y‖^2)/2))/((π-δ)*π) *
      (sheet (π/(π-δ)) (‖x‖*‖y‖) (π*(azimuth x-azimuth y)/(π-δ)) -
       sheet (π/(π-δ)) (‖x‖*‖y‖) (π*(azimuth x+azimuth y)/(π-δ))) := by
  have he := circle_images hd (pow_pos (azimuth_data hd hx).1 2)
    (pow_pos (azimuth_data hd hy).1 2) (angular_unit hd hx) (angular_unit hd hy)
  rw [circle,eval_azimuth hd hx,eval_azimuth hd hy,ratio_eq,
      sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _),neg_div,
      ← mul_div_assoc,← mul_div_assoc,← sub_div,← add_div,← mul_sub,← mul_add] at he
  exact he h₁ h₂

theorem ray_kernel (hd : δ ∈ Ioo 0 π) (ht : 0 < t)
    (hx : x ∈ cone δ) (hy : y ∈ cone δ)
    (h₁ : admissible (π-δ) (azimuth x - azimuth y))
    (h₂ : admissible (π-δ) (azimuth x + azimuth y)) :
    kernel δ t x y =
      rayResponse t (π-δ) ‖x‖ ‖y‖ (azimuth x - azimuth y) -
      rayResponse t (π-δ) ‖x‖ ‖y‖ (azimuth x + azimuth y) := by
  let r := (sqrt (2*t))⁻¹
  have hr : 0 < r := by unfold r;positivity
  have hz := raw_half hd ((cone_scale δ hr x).mpr hx) ((cone_scale δ hr y).mpr hy)
  rw [azimuth_scale hr,azimuth_scale hr,norm_smul,norm_smul,Real.norm_of_nonneg hr.le] at hz
  have hs : r^2 = (2*t)⁻¹ := by unfold r;rw [inv_pow,sq_sqrt (by positivity)]
  have hp : (r*‖x‖) * (r*‖y‖) = ‖x‖*‖y‖/(2*t) := by
    rw [div_eq_mul_inv,← hs];ring
  have he : ((r*‖x‖)^2+(r*‖y‖)^2)/2 = (‖x‖^2+‖y‖^2)/(4*t) := by
    rw [mul_pow,mul_pow,hs];field_simp;ring
  rw [← besselSeries_eq hd ht,besselSeries,besselHalf_eq hd,hz h₁ h₂,hp,he,
    rayResponse,rayResponse,← mul_sub,← mul_assoc]
  congr 1
  field_simp

end Polygon.CornerRate.Sector
