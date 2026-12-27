import Polygon.OrbitWordParamConeImages
import Polygon.OrbitWordParamConeScaling

/-! # The direct and diffracted responses of an actual Dirichlet sector -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Angle.Geometric

lemma product_term (n : ℕ) (a b : ℝ) :
    basisFun n a * basisFun n b =
      cos ((n+1:ℝ)*(π*a-π*b)) - cos ((n+1:ℝ)*(π*a+π*b)) := by
  rw [basisFun,basisFun,Square.Sine.wave,Square.Sine.wave,Nat.cast_succ,
    mul_sub (n+1:ℝ) (π*a) (π*b),mul_add (n+1:ℝ) (π*a) (π*b),cos_sub,cos_add,
    ← mul_assoc (n+1:ℝ) π a,← mul_assoc (n+1:ℝ) π b]
  linear_combination sin ((n+1:ℝ)*π*a) * sin ((n+1:ℝ)*π*b) * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma coefficient_form (δ u v a b : ℝ) (n : ℕ) :
    separation δ u v n * basisFun n a * basisFun n b =
      (exp (-(u+v)/2)/((π-δ)*π)) *
        (term (Angles.ratio δ) (sqrt u*sqrt v) (π*a-π*b) n -
         term (Angles.ratio δ) (sqrt u*sqrt v) (π*a+π*b) n) := by
  rw [mul_assoc,product_term,separation,coeff,Angle.order,term,term,
    mul_comm (Angles.ratio δ) (n+1:ℝ),← mul_assoc (exp _) (_ / _) _,
    show exp (sqrt u * sqrt v - (u+v)/2) * (exp (-(sqrt u * sqrt v))/(π-δ)) =
      exp (-(u+v)/2)/(π-δ) by
        rw [← mul_div_assoc,← exp_add]; ring_nf]
  have hp := pi_ne_zero
  rw [← div_div]
  field_simp

theorem circle_images (hd : δ ∈ Ioo 0 π) (hu : 0 < u) (hv : 0 < v)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (h₁ : regular (Angles.ratio δ) (π*a-π*b))
    (h₂ : regular (Angles.ratio δ) (π*a+π*b)) :
    circle δ u v a b = (exp (-(u+v)/2)/((π-δ)*π)) *
      (sheet (Angles.ratio δ) (sqrt u*sqrt v) (π*a-π*b) -
       sheet (Angles.ratio δ) (sqrt u*sqrt v) (π*a+π*b)) :=
  synthesis (Angle.ratio_one hd) (mul_pos (sqrt_pos.mpr hu) (sqrt_pos.mpr hv)) h₁ h₂
    ((full_series hd hu hv ha hb).congr_fun fun n => (coefficient_form _ _ _ _ _ n).symm)

end Polygon.CornerRate.Sector
