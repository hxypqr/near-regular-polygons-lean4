import Polygon.StrictGreen

/-! Planar coordinates and the rotation-invariance of the Hessian
trace for the sector calculation. -/

noncomputable section
namespace Polygon.Capacity.Bessel
open Real Strict

def ray (θ : ℝ) : Plane := cos θ • axis 0 + sin θ • axis 1
def tangent (θ : ℝ) : Plane := (-sin θ) • axis 0 + cos θ • axis 1

lemma ray_deriv (θ : ℝ) : HasDerivAt ray (tangent θ) θ := by
  simpa only [ray,tangent,mul_one] using!
    (((hasDerivAt_id' θ).cos.smul_const (axis 0)).fun_add
      ((hasDerivAt_id' θ).sin.smul_const (axis 1)))

lemma tangent_deriv (θ : ℝ) : HasDerivAt tangent (-ray θ) θ := by
  simpa only [ray,tangent,mul_one, neg_add, neg_smul] using!
    (((hasDerivAt_id' θ).sin.neg.smul_const (axis 0)).fun_add
      ((hasDerivAt_id' θ).cos.smul_const (axis 1)))

lemma trace_ray (A : Plane →L[ℝ] Plane →L[ℝ] ℝ) (θ : ℝ) :
    A (ray θ) (ray θ) + A (tangent θ) (tangent θ) =
      A (axis 0) (axis 0) + A (axis 1) (axis 1) := by
  simp only [ray,tangent,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  linear_combination (A (axis 0) (axis 0) + A (axis 1) (axis 1)) * cos_sq_add_sin_sq θ

lemma trace_lap {f : Plane → ℝ} {p : Plane} (h : ContDiffAt ℝ 2 f p) (θ : ℝ) :
    let A := fderiv ℝ (fderiv ℝ f) p
    A (ray θ) (ray θ) + A (tangent θ) (tangent θ) = lap f p := by
  have hD (i : Fin 2) :
      D i (D i f) p = fderiv ℝ (fderiv ℝ f) p (axis i) (axis i) := by
    have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hh := hd.clm_apply (hasFDerivAt_const (axis i) p (𝕜 := ℝ))
    change fderiv ℝ (fun q => fderiv ℝ f q (axis i)) p (axis i) = _
    rw [hh.fderiv]
    simp
  dsimp only
  rw [trace_ray,lap,Pi.add_apply,hD,hD]

structure Chart where
  vertex : Plane
  β : ℝ
  ρ : ℝ
  ν : ℝ
  radius_pos : 0 < ρ
  low : 1 ≤ ν
  high : ν ≤ 4

namespace Chart
variable (S : Chart)

def angle (t : ℝ) := S.β + t / S.ν

def point (r t : ℝ) := S.vertex + (S.ρ*r) • ray (S.angle t)

lemma smooth (r t : ℝ) : ContDiffAt ℝ 2 (Function.uncurry S.point) (r,t) := by
  unfold Function.uncurry point angle ray
  fun_prop

lemma point_dr (r t : ℝ) : HasDerivAt (fun x => S.point x t) (S.ρ • ray (S.angle t)) r := by
  simpa only [point,mul_one] using!
    (((hasDerivAt_id' r).const_mul S.ρ).smul_const (ray (S.angle t))).const_add S.vertex

lemma angle_deriv (t : ℝ) : HasDerivAt S.angle (1 / S.ν) t :=
  ((hasDerivAt_id' t).div_const S.ν).const_add S.β

lemma point_dt (r t : ℝ) :
    HasDerivAt (S.point r) ((S.ρ*r/S.ν) • tangent (S.angle t)) t := by
  have h := (((ray_deriv (S.angle t)).scomp t (S.angle_deriv t)).const_smul (S.ρ*r)).const_add S.vertex
  simpa only [point, Function.comp_apply, Pi.smul_apply, smul_smul,mul_one_div] using! h

lemma tangent_dt (t : ℝ) :
    HasDerivAt (fun x => tangent (S.angle x)) ((1/S.ν) • (-ray (S.angle t))) t :=
  (tangent_deriv (S.angle t)).scomp t (S.angle_deriv t)

end Chart
end Polygon.Capacity.Bessel
