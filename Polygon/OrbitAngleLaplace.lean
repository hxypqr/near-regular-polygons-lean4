import Polygon.OrbitAngleBessel
import Polygon.OrbitAngleLimit

/-! # Summation of the damped angular modes of a sector -/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set

def damped (ν t u : ℝ) := exp (-(cosh (2*t)*u)) * bessel ν u

variable {ν t q : ℝ}

lemma exp_parameter {t : ℝ} (ht : 0 < t) : exp (-(2*t)) ∈ Ioo (0:ℝ) 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩

lemma hyperbolic (ht : 0 < t) :
    1 < cosh (2*t) ∧ 2*exp (-(2*t))*sinh (2*t) = 1-exp (-(2*t))^2 ∧
    2*exp (-(2*t))*cosh (2*t) = 1+exp (-(2*t))^2 := by
  have hp := eps_pos ht
  rw [eps_identity] at hp
  refine ⟨by linarith,?_⟩
  rw [sinh_eq,cosh_eq,exp_neg]
  constructor <;> field_simp

theorem damped_transform (hν : 1 ≤ ν) (ht : 0 < t) :
    IntegrableOn (damped ν t) (Ioi (0:ℝ)) volume ∧
    (∫ u in Ioi (0:ℝ), damped ν t u) = exp (-(2*t)*ν) / sinh (2*t) := by
  let r := exp (-(2*t))
  obtain ⟨hh,h₁,h₂⟩ := hyperbolic ht
  have hr : r ∈ Ioo (0:ℝ) 1 := exp_parameter ht
  have hp := Gamma_pos_of_pos (by linarith : 0 < ν+1)
  have hb := beta_pos hν
  have hs := sinh_pos_iff.mpr (show 0 < 2*t by positivity)
  obtain ⟨hi,he⟩ := bessel_transform hν hh
  refine ⟨hi,?_⟩
  have eq : (∫ s in (-1:ℝ)..1, psi ν s / (cosh (2*t)-s)^(ν+1)) =
      (2*r)^(ν+1) * (beta ν / (1-r^2)) := by
    rw [← poisson hr hν,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    have hd : 0 < cosh (2*t) - s := by linarith [hs.2]
    have hq : 0 < 2*r := mul_pos (by norm_num) hr.1
    have h : 1-2*r*s+r^2 = 2*r*(cosh (2*t)-s) := by
      unfold r
      linarith
    dsimp only
    rw [h,mul_rpow hq.le hd.le]
    field_simp
  unfold damped
  rw [he,eq,exp_mul]
  change 2*r*sinh (2*t) = 1-r^2 at h₁
  rw [← h₁,mul_rpow (by norm_num) hr.1.le,rpow_add_one (by norm_num : (2:ℝ) ≠ 0),
    rpow_add_one hr.1.ne']
  have hr' := hr.1
  change _ = r ^ ν / _
  field_simp

end CornerRate.Angle
end Polygon
