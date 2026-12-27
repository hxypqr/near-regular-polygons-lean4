import Polygon.OrbitHexWaveSommerfeldExchange
import Polygon.OrbitHexWaveSommerfeldResolvent
import Polygon.OrbitSectorComponent
import Polygon.OrbitSectorLaplace

/-! Equality of the Laplace transforms of the two terms in the cone
kernel and of the Poisson definition of the modified Bessel function. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

def geometric (ν u : ℝ) :=
  ∫ x in Ioc (0:ℝ) π, exp (u*cos x) * cos (ν*x)

def diffracted (ν u : ℝ) :=
  ∫ y in Ioi (0:ℝ), exp (u*(-cosh y)) * exp (-(ν*y))

def error (ν u : ℝ) :=
  geometric ν u - sin (ν*π) * diffracted ν u - π * bessel ν u

variable {ν r a u : ℝ}

lemma cos_int (ν : ℝ) : IntegrableOn (fun x => cos (ν*x)) (Ioc (0:ℝ) π) :=
  ((show Continuous (fun x => cos (ν*x)) by fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma hyp_le (x : ℝ) : -cosh x ≤ 1 := by linarith [cosh_pos x]

lemma error_continuous (hν : 1 ≤ ν) (hu : 0 < u) : ContinuousAt (error ν) u := by
  have hp : 0 < ν := zero_lt_one.trans_le hν
  have h₁ : ContinuousAt (geometric ν) u :=
    param_continuous continuous_cos cos_le_one (by fun_prop) (cos_int ν) hu
  have h₂ : ContinuousAt (diffracted ν) u :=
    param_continuous continuous_cosh.neg hyp_le (by fun_prop) (damp_integrable hp) hu
  exact (h₁.sub (h₂.const_mul _)).sub ((Sector.bessel_cont hν).continuousAt.const_mul _)

lemma bessel_laplace (hν : 1 ≤ ν) (hr : 0 < r) :
    IntegrableOn (fun u => exp (-(cosh r * u)) * bessel ν u) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), exp (-(cosh r * u)) * bessel ν u) = exp (-(ν*r)) / sinh r := by
  have h := damped_transform hν (half_pos hr)
  unfold damped at h
  simpa only [show 2*(r/2) = r by ring,neg_mul,
    show r*ν = ν*r by ring] using h

theorem error_laplace (hν : 1 ≤ ν) (ha : 1 < a) :
    IntegrableOn (fun u => exp (-(a*u)) * error ν u) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), exp (-(a*u)) * error ν u) = 0 := by
  have hp : 0 < ν := zero_lt_one.trans_le hν
  obtain ⟨r,hr,rfl⟩ : ∃ r, 0 < r ∧ a = cosh r :=
    ⟨arcosh a,arcosh_pos ha,(cosh_arcosh ha.le).symm⟩
  obtain ⟨h₁,e₁⟩ := transform continuous_cos cos_le_one (by fun_prop) (cos_int ν) ha
  obtain ⟨h₂,e₂⟩ := transform continuous_cosh.neg hyp_le (by fun_prop) (damp_integrable hp) ha
  obtain ⟨h₃,e₃⟩ := bessel_laplace hν hr
  have he (u : ℝ) : exp (-(cosh r*u)) * error ν u =
      exp (-(cosh r*u)) * geometric ν u -
      sin (ν*π) * (exp (-(cosh r*u)) * diffracted ν u) -
      π * (exp (-(cosh r*u)) * bessel ν u) := by unfold error;ring
  simp_rw [he]
  unfold geometric diffracted
  simp only [Pi.neg_apply,sub_neg_eq_add] at h₂ e₂
  have hs : IntegrableOn (fun u => exp (-(cosh r*u)) * geometric ν u -
      sin (ν*π) * (exp (-(cosh r*u)) * diffracted ν u)) (Ioi (0:ℝ)) :=
    h₁.sub (h₂.const_mul (sin (ν*π)))
  refine ⟨hs.sub (h₃.const_mul π),?_⟩
  exact (integral_sub hs (h₃.const_mul π)).trans (by
    unfold geometric diffracted
    rw [integral_sub h₁ (h₂.const_mul (sin (ν*π))),integral_const_mul,
      integral_const_mul,e₁,e₂,e₃]
    exact sub_eq_zero.mpr (resolvent hp hr))

end Polygon.CornerRate.Angle.Sommerfeld
