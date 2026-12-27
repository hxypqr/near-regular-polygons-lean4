import Polygon.CapacityBesselPlane
import Polygon.CapacityBesselPolar

/-! The chain rule for the radial and angular second derivatives
of a planar function in a sector chart. -/
noncomputable section
namespace Polygon.Capacity.Bessel.Chart
open Real Set Filter Topology Strict

variable (S : Chart) {f : Plane → ℝ} {r t : ℝ}

def pull (f : Plane → ℝ) (r t : ℝ) := f (S.point r t) / S.ρ^S.ν

lemma regular (h : ContDiffAt ℝ 2 f (S.point r t)) :
    ContDiffAt ℝ 2 (Function.uncurry (S.pull f)) (r,t) :=
  (h.comp (r,t) (S.smooth r t)).div_const _

lemma first_dr (h : ContDiffAt ℝ 2 f (S.point r t)) :
    dr (S.pull f) r t =
      fderiv ℝ f (S.point r t) (S.ρ • ray (S.angle t)) / S.ρ^S.ν := by
  have hu := dr_has ((S.regular h).differentiableAt (by norm_num))
  exact hu.unique (((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (f := fun x => S.point x t) r (S.point_dr r t)).div_const _)

lemma first_dt (h : ContDiffAt ℝ 2 f (S.point r t)) :
    dt (S.pull f) r t =
      fderiv ℝ f (S.point r t) ((S.ρ*r/S.ν) • tangent (S.angle t)) / S.ρ^S.ν := by
  have hu := dt_has ((S.regular h).differentiableAt (by norm_num))
  exact hu.unique (((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (f := S.point r) t (S.point_dt r t)).div_const _)

lemma second_dr (h : ContDiffAt ℝ 2 f (S.point r t)) :
    dr (dr (S.pull f)) r t =
      fderiv ℝ (fderiv ℝ f) (S.point r t) (S.ρ • ray (S.angle t))
        (S.ρ • ray (S.angle t)) / S.ρ^S.ν := by
  have hr : ContDiffAt ℝ 1 (Function.uncurry (dr (S.pull f))) (r,t) :=
    ((S.regular h).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((1:ℝ),(0:ℝ))))
  have hv := dr_has (hr.differentiableAt one_ne_zero)
  have hf := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd := hf.comp_hasDerivAt (f := fun y => S.point y t) r (S.point_dr r t)
  have hx := (hd.clm_apply (hasDerivAt_const r (S.ρ • ray (S.angle t)))).div_const (S.ρ^S.ν)
  rw [map_zero,add_zero] at hx
  apply hv.unique
  apply hx.congr_of_eventuallyEq
  filter_upwards [(S.point_dr r t).continuousAt.eventually (h.eventually (by simp))]
    with y hy
  exact S.first_dr hy

lemma second_dt (h : ContDiffAt ℝ 2 f (S.point r t)) :
    dt (dt (S.pull f)) r t =
      (fderiv ℝ (fderiv ℝ f) (S.point r t) ((S.ρ*r/S.ν) • tangent (S.angle t))
        ((S.ρ*r/S.ν) • tangent (S.angle t)) +
      fderiv ℝ f (S.point r t) ((S.ρ*r/S.ν) • ((1/S.ν) • (-ray (S.angle t))))) / S.ρ^S.ν := by
  have hr : ContDiffAt ℝ 1 (Function.uncurry (dt (S.pull f))) (r,t) :=
    ((S.regular h).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0:ℝ),(1:ℝ))))
  have hv := dt_has (hr.differentiableAt one_ne_zero)
  have hf := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd := hf.comp_hasDerivAt (f := S.point r) t (S.point_dt r t)
  have hx := (hd.clm_apply ((S.tangent_dt t).const_smul (S.ρ*r/S.ν))).div_const (S.ρ^S.ν)
  apply hv.unique
  apply hx.congr_of_eventuallyEq
  filter_upwards [(S.point_dt r t).continuousAt.eventually (h.eventually (by simp))]
    with y hy
  exact S.first_dt hy

theorem lap_polar (h : ContDiffAt ℝ 2 f (S.point r t)) :
    r^2 * dr (dr (S.pull f)) r t + r * dr (S.pull f) r t + S.ν^2 * dt (dt (S.pull f)) r t =
      (S.ρ*r)^2 * lap f (S.point r t) / S.ρ^S.ν := by
  rw [S.second_dr h,S.first_dr h,S.second_dt h,← trace_lap h (S.angle t)]
  have hn := (zero_lt_one.trans_le S.low).ne'
  have hp := (rpow_pos_of_pos S.radius_pos S.ν).ne'
  simp only [map_smul,smul_apply,map_neg,smul_eq_mul]
  field_simp
  ring

end Polygon.Capacity.Bessel.Chart
