import Polygon.OrbitHexWaveSommerfeldTop
import Polygon.OrbitHexWaveSommerfeldContour

/-! Closing the upper contour gives the elementary Poisson-resolvent
identity, including its normalization from the order-one case. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

variable {ν r : ℝ}

lemma damp_integrable (hν : 0 < ν) :
    IntegrableOn (fun y => exp (-(ν*y))) (Ioi (0:ℝ)) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0

lemma wall_int (hν : 0 < ν) (r : ℝ) :
    IntegrableOn (fun y => exp (-(ν*y)) / (cosh r + cosh y)) (Ioi (0:ℝ)) := by
  have hc : Continuous (fun y => exp (-(ν*y)) / (cosh r + cosh y)) :=
    Continuous.div (by fun_prop) (by fun_prop)
      (fun y => (add_pos (cosh_pos r) (cosh_pos y)).ne')
  refine (damp_integrable hν).mono' hc.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (div_nonneg (exp_pos _).le (add_pos (cosh_pos r) (cosh_pos y)).le)]
  exact div_le_self (exp_pos _).le (by linarith [one_le_cosh r,cosh_pos y])

lemma identity (hν : 0 < ν) (hr : 0 < r) :
    (∫ x in Ioc (0:ℝ) π, (cos (ν*x) - exp (-(ν*r))) / (cosh r - cos x)) =
      sin (ν*π) * ∫ y in Ioi (0:ℝ), exp (-(ν*y)) / (cosh r + cosh y) := by
  have h := (top_limit hν hr).add
    ((intervalIntegral_tendsto_integral_Ioi 0 (wall_int hν r) tendsto_id).const_mul (sin (ν*π)))
  rw [zero_add] at h
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [id_eq,intervalIntegral.integral_of_le hT]
  exact (contour ν hr hT).symm

lemma den_pos (hr : 0 < r) (x : ℝ) : 0 < cosh r - cos x :=
  sub_pos.mpr ((cos_le_one x).trans_lt (one_lt_cosh.mpr hr.ne'))

lemma inv_int (hr : 0 < r) :
    IntegrableOn (fun x => 1 / (cosh r - cos x)) (Ioc (0:ℝ) π) := by
  have hc : Continuous (fun x => 1 / (cosh r - cos x)) :=
    continuous_const.div (by fun_prop) (fun x => (den_pos hr x).ne')
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma poisson (hr : 0 < r) :
    (∫ x in Ioc (0:ℝ) π, 1 / (cosh r - cos x)) = π / sinh r := by
  have h := identity zero_lt_one hr
  simp only [one_mul,sin_pi,zero_mul] at h
  have he (x : ℝ) : (cos x - exp (-r)) / (cosh r - cos x) =
      sinh r * (1 / (cosh r - cos x)) - 1 := by
    rw [← cosh_sub_sinh]
    have hd := (den_pos hr x).ne'
    field_simp
    ring
  simp_rw [he] at h
  rw [integral_sub ((inv_int hr).const_mul _) (integrable_const _),
    integral_const_mul,setIntegral_const,Real.volume_real_Ioc_of_le pi_pos.le,
    sub_zero,smul_eq_mul,mul_one] at h
  exact (eq_div_iff (sinh_pos_iff.mpr hr).ne').mpr ((mul_comm _ _).trans (sub_eq_zero.mp h))

theorem resolvent (hν : 0 < ν) (hr : 0 < r) :
    (∫ x in Ioc (0:ℝ) π, cos (ν*x) / (cosh r - cos x)) -
      sin (ν*π) * (∫ y in Ioi (0:ℝ), exp (-(ν*y)) / (cosh r + cosh y)) =
        π * (exp (-(ν*r)) / sinh r) := by
  have h := identity hν hr
  have hi : IntegrableOn (fun x => cos (ν*x) / (cosh r - cos x)) (Ioc (0:ℝ) π) := by
    have hc : Continuous (fun x => cos (ν*x) / (cosh r - cos x)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun x => (den_pos hr x).ne')
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have he (x : ℝ) : (cos (ν*x) - exp (-(ν*r))) / (cosh r - cos x) =
      cos (ν*x) / (cosh r - cos x) - exp (-(ν*r)) * (1 / (cosh r - cos x)) := by ring
  simp_rw [he] at h
  rw [integral_sub hi ((inv_int hr).const_mul _),integral_const_mul,poisson hr] at h
  rw [← h]
  ring

end Polygon.CornerRate.Angle.Sommerfeld
