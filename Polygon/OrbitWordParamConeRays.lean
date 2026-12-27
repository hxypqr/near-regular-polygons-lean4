import Polygon.OrbitWordParamConeRayKernel

/-! # Image distances and finite geometrical contributions -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Angle.Geometric Angle.Sommerfeld
variable {ω r s t : ℝ}

def imageAngle (ω ψ : ℝ) (j : ℤ) := (π*ψ/ω+j*(2*π))/(π/ω)

def imageDistance (r s θ : ℝ) := sqrt (r^2+s^2-2*r*s*cos θ)

lemma imageAngle_eq (hω : 0 < ω) (ψ : ℝ) (j : ℤ) :
    imageAngle ω ψ j = ψ + 2*j*ω := by
  unfold imageAngle
  field_simp

lemma imageDistance_sq (hr : 0 < r) (hs : 0 < s) (θ : ℝ) :
    imageDistance r s θ ^ 2 = r^2+s^2-2*r*s*cos θ := by
  apply sq_sqrt
  nlinarith [sq_nonneg (r-s),mul_nonneg (mul_pos hr hs).le (sub_nonneg.mpr (cos_le_one θ))]

def imageSum (ω ψ : ℝ) (g : ℝ → ℝ) :=
  ∑ j ∈ sheets (π/ω) (π*ψ/ω), if |imageAngle ω ψ j| < π then g (imageAngle ω ψ j) else 0

lemma ray_response (ht : 0 < t) (hω : 0 < ω) (hr : 0 < r) (hs : 0 < s) (ψ : ℝ) :
    rayResponse t ω r s ψ =
      imageSum ω ψ (fun θ => exp (-(imageDistance r s θ ^ 2/(4*t)))/(4*π*t)) +
        -(exp (-((r^2+s^2)/(4*t))) / (2*t*ω*π)) *
          diffraction (π/ω) (r*s/(2*t)) (π/ω*π) (π*ψ/ω) 0 := by
  rw [rayResponse,sheet,mul_sub,neg_mul,sub_eq_add_neg]
  congr 1
  rw [images,← mul_assoc,Finset.mul_sum,imageSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold imageAngle
  split_ifs
  · rw [imageDistance_sq hr hs,show ∀ θ : ℝ,
        -((r^2+s^2-2*r*s*cos θ)/(4*t)) = -((r^2+s^2)/(4*t)) + r*s/(2*t)*cos θ by
          intro θ;ring,exp_add]
    field_simp
    norm_num
  · rw [mul_zero]

end Polygon.CornerRate.Sector
