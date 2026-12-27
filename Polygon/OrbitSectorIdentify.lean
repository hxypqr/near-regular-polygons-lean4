import Polygon.OrbitSectorTransform
import Polygon.OrbitSectorComponent
import Polygon.OrbitSectorLaplace

/-! # Identification from Gaussian initial data

Only the profiles at positive integer Gaussian exponents are used.
The potential Bessel kernel is determined at every positive radius by
these moments and interior continuity.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

def profile (ν c B v : ℝ) :=
  B * exp (-(c^2+v)/2) * Angle.bessel ν (c*sqrt v)

def evolved (ν c B β : ℝ) :=
  B * c^ν * (1/(1+2*β))^(ν+1) * exp (-(β*c^2)/(1+2*β))

variable {ν c β : ℝ}

private lemma elementary (hβ : 0 < β) (ν c B : ℝ) :
    (B * exp (-(c^2)/2)) * (c^ν / 2^ν * (1/(β+1/2))^(ν+1) * exp (c^2/(4*(β+1/2)))) =
    2 * evolved ν c B β := by
  have hp : (1/(β+1/2))^(ν+1) = 2^ν * 2 * (1/(1+2*β))^(ν+1) := by
    rw [show (1:ℝ)/(β+1/2) = 2*(1/(1+2*β)) by field_simp; ring,
      mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),rpow_add (by norm_num : (0:ℝ) < 2),
      rpow_one]
  have he : exp (-(β*c^2)/(1+2*β)) = exp (-(c^2)/2) * exp (c^2/(4*(β+1/2))) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [evolved,hp,he]
  field_simp

lemma profile_transform (hν : 1 ≤ ν) (hc : 0 ≤ c) (hβ : 0 < β) (B : ℝ) :
    IntegrableOn (weighted ν β (profile ν c B)) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), weighted ν β (profile ν c B) v) = 2 * evolved ν c B β := by
  have h := weighted_bessel hν (by linarith : 0 < β+1/2) hc
  have he : weighted ν β (profile ν c B) = fun v =>
      (B * exp (-(c^2)/2)) *
        (v^(ν/2) * exp (-((β+1/2)*v)) * Angle.bessel ν (c*sqrt v)) := by
    funext v
    rw [weighted,profile,show -(c^2+v)/2 = -(c^2)/2+ -(v/2) by ring,
      show -((β+1/2)*v) = -(β*v)+ -(v/2) by ring,exp_add,exp_add]
    ring
  rw [he]
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul,h.2,elementary hβ]

theorem identify {f : ℝ → ℝ} {v B : ℝ} (hν : 1 ≤ ν) (hc : 0 ≤ c) (hv : 0 < v)
    (hf : ContinuousAt f v) (hi : ∀ β > 0, IntegrableOn (weighted ν β f) (Ioi 0))
    (hm : ∀ k : ℕ, (∫ t in Ioi (0:ℝ), weighted ν (k+1) f t) = 2 * evolved ν c B (k+1)) :
    f v = profile ν c B v := by
  have hc' : Continuous (profile ν c B) :=
    (show Continuous (fun v : ℝ => B * exp (-(c^2+v)/2)) by fun_prop).mul
      ((bessel_cont hν).comp (continuous_const.mul continuous_sqrt))
  have hw : Continuous (fun t => exp (-(1*t)) * t^(ν/2)) :=
    (show Continuous (fun t : ℝ => exp (-(1*t))) by fun_prop).mul
      (continuous_rpow_const (by linarith : 0 ≤ ν/2))
  let F := weighted ν 1 f - weighted ν 1 (profile ν c B)
  have hF : IntegrableOn F (Ioi (0:ℝ)) :=
    (hi 1 zero_lt_one).sub (profile_transform hν hc zero_lt_one B).1
  have hFc : ContinuousAt F v :=
    (hw.continuousAt.mul hf).sub (hw.continuousAt.mul hc'.continuousAt)
  have he : F v = 0 := by
    apply moment_unique hF hFc hv
    intro k
    have hp : 0 < (k:ℝ)+1 := by positivity
    have hm' := profile_transform hν hc hp B
    have id : (fun t : ℝ => exp (-t)^k * F t) = fun t =>
        weighted ν (k+1) f t - weighted ν (k+1) (profile ν c B) t := by
      funext t
      simp only [F, Pi.sub_apply,weighted,one_mul,← exp_nat_mul,
        show -(((k:ℝ)+1)*t) = ((k:ℝ)*(-t))+(-t) by ring,exp_add]
      ring
    rw [id,integral_sub (hi _ hp) hm'.1,hm,hm'.2,sub_self]
  change exp (-(1*v)) * v^(ν/2) * f v - exp (-(1*v)) * v^(ν/2) * profile ν c B v = 0 at he
  exact mul_left_cancel₀ (by positivity) (sub_eq_zero.mp he)

end CornerRate.Sector
end Polygon
