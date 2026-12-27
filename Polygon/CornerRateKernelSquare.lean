import Polygon.CornerRateKernelSplitPoint

/-! # Gaussian normalization under bridge subdivision

The intermediate spatial variable is a translated and rescaled standard
normal vector. Its Jacobian cancels exactly against the free heat factors. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Set Topology Real Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {s t : ℝ}

set_option maxHeartbeats 750000 in
lemma complete_square (hs : 0 < s) (ht : 0 < t) (u w : Plane) :
    -‖(s/(s+t)) • u + w‖^2 / (4*s) + -‖(-t/(s+t)) • u + w‖^2 / (4*t) =
    -‖u‖^2/(4*(s+t)) + -‖w‖^2/(4*s*t/(s+t)) := by
  rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_left,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]
  field_simp
  ring

lemma split_exponent (hs : 0 < s) (ht : 0 < t) (x y v : Plane) :
    -(dist x (splitPoint s t x y v))^2 / (4*s) +
    -(dist (splitPoint s t x y v) y)^2 / (4*t) =
    -(dist x y)^2/(4*(s+t)) + -(‖v‖^2)/2 := by
  let w := √(2*s*t/(s+t)) • v
  have e₁ : splitPoint s t x y v - x = (s/(s+t)) • (y-x) + w := by
    unfold splitPoint w
    abel
  have e₂ : splitPoint s t x y v - y = (-t/(s+t)) • (y-x) + w := by
    rw [show -t/(s+t) = s/(s+t) - 1 by field_simp; ring,sub_smul,one_smul]
    unfold splitPoint w
    abel
  rw [dist_comm x (splitPoint _ _ _ _ _),dist_comm x y,dist_eq_norm,dist_eq_norm,
    dist_eq_norm,e₁,e₂,complete_square hs ht]
  congr 1
  unfold w
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (by positivity)]
  field_simp
  ring

set_option maxHeartbeats 900000 in
lemma split_density (K : Body) (hs : 0 < s) (ht : 0 < t) (x y v : Plane) :
    (2*s*t/(s+t)) * (killed K s x (splitPoint s t x y v) *
      killed K t (splitPoint s t x y v) y) =
      exp (-(dist x y)^2/(4*(s+t)))/(4*π*(s+t)) *
      (exp (-(‖v‖^2)/2)/(2*π) *
        (standard.real (survives K s x (splitPoint s t x y v)) *
         standard.real (survives K t (splitPoint s t x y v) y))) := by
  unfold killed
  have he := congrArg Real.exp (split_exponent hs ht x y v)
  rw [Real.exp_add,Real.exp_add] at he
  have algebra (a b c d e f : ℝ) (h : a*b = c*d) :
      (2*s*t/(s+t))*(a/(4*π*s)*e * (b/(4*π*t)*f)) =
      c/(4*π*(s+t))*(d/(2*π)*(e*f)) := by
    field_simp
    linear_combination 4*e*f*h
  exact algebra _ _ _ _ _ _ he

lemma split_integral (K : Body) (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    (∫ z, killed K s x z * killed K t z y) =
      exp (-(dist x y)^2/(4*(s+t)))/(4*π*(s+t)) *
      ∫ v : Plane, exp (-(‖v‖^2)/2)/(2*π) *
        (standard.real (survives K s x (splitPoint s t x y v)) *
         standard.real (survives K t (splitPoint s t x y v) y)) := by
  let F := fun z => killed K s x z * killed K t z y
  have hp : 0 < 2*s*t/(s+t) := by positivity
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun z => F (x + (s/(s+t)) • (y-x) + z)) √(2*s*t/(s+t)) (hR := by positivity)
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,sq_sqrt hp.le,
    integral_add_left_eq_self] at he
  calc
    _ = (2*s*t/(s+t)) * ∫ v : Plane, F (splitPoint s t x y v) := by
      unfold splitPoint
      rw [he,mul_inv_cancel_left₀ hp.ne']
    _ = _ := by
      rw [← integral_const_mul,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (split_density K hs ht x y))

end Polygon.CornerRate.Kernel
