import Polygon.OrbitHexWaveSommerfeldCore

/-! The three finite edge values in the pole-subtracted contour. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory
open Complex (I)

variable {r T : ℝ}

lemma bottom (ν : ℝ) (hr : 0 < r) (x : ℝ) :
    (quotient ν r x).re = (cos (ν*x) - exp (-(ν*r))) / (cosh r - cos x) := by
  have h : (x:ℂ) ≠ r*I := by
    intro e
    have hi := congrArg Complex.im e
    simp at hi
    linarith
  rw [quotient_eq _ _ h,← Complex.ofReal_cos,← Complex.ofReal_sub,Complex.div_ofReal_re]
  simp [phase,Complex.exp_re]

lemma right (ν r y : ℝ) :
    (quotient ν r (π + y*I)).im = sin (ν*π) * (exp (-(ν*y)) / (cosh r + cosh y)) := by
  have h : (π:ℂ) + y*I ≠ r*I := by
    intro e
    have hi := congrArg Complex.re e
    simp [pi_pos.ne'] at hi
  have hc : Complex.cos (π + y*I) = -(cosh y:ℂ) := by
    rw [Complex.cos_add_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,cos_pi,sin_pi]
    simp
  rw [quotient_eq _ _ h,hc,sub_neg_eq_add,← Complex.ofReal_add,Complex.div_ofReal_im]
  simp [phase,Complex.exp_im]
  ring

lemma left (ν r y : ℝ) (hy : y ≠ r) : (quotient ν r (y*I)).im = 0 := by
  rw [quotient_eq _ _ (mul_left_injective₀ Complex.I_ne_zero |>.ne
    (Complex.ofReal_injective.ne hy)),phase_axis,Complex.cos_mul_I,← Complex.ofReal_cosh,
    ← Complex.ofReal_sub,← Complex.ofReal_sub,← Complex.ofReal_div,Complex.ofReal_im]

lemma horizontal (ν : ℝ) (hr : 0 < r) :
    (∫ x in Ioc (0:ℝ) π, quotient ν r x).re =
      ∫ x in Ioc (0:ℝ) π, (cos (ν*x) - exp (-(ν*r))) / (cosh r - cos x) := by
  have hc : ContinuousOn (fun x : ℝ => quotient ν r x) (Icc (0:ℝ) π) := by
    intro x hx
    exact ((regular hr ν (z:=(x:ℂ)) hx le_rfl).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hi := (hc.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact (Complex.reCLM.integral_comp_comm hi).symm.trans
    (integral_congr_ae (ae_of_all _ (bottom ν hr)))

lemma vertical (ν : ℝ) (hr : 0 < r) (b : ℝ) (hb : b ∈ Icc (0:ℝ) π) (T : ℝ) :
    (∫ y in Ioc (0:ℝ) T, quotient ν r (b + y*I)).im =
      ∫ y in Ioc (0:ℝ) T, (quotient ν r (b + y*I)).im := by
  have hc : ContinuousOn (fun y : ℝ => quotient ν r (b+y*I)) (Icc (0:ℝ) T) := by
    intro y hy
    have h : Continuous (fun y : ℝ => (b:ℂ)+y*I) := by fun_prop
    exact ((regular hr ν (z:=(b:ℂ)+y*I) (by simpa using hb)
      (by simpa using hy.1)).continuousAt.comp (f:=fun y : ℝ => (b:ℂ)+y*I) h.continuousAt).continuousWithinAt
  have hi := (hc.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact (Complex.imCLM.integral_comp_comm hi).symm

lemma contour (ν : ℝ) (hr : 0 < r) (hT : 0 ≤ T) :
    (∫ x in Ioc (0:ℝ) π, (cos (ν*x) - exp (-(ν*r))) / (cosh r - cos x)) =
      (∫ x in Ioc (0:ℝ) π, quotient ν r (x + T*I)).re +
      sin (ν*π) * ∫ y in Ioc (0:ℝ) T, exp (-(ν*y)) / (cosh r + cosh y) := by
  have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (quotient ν r) 0 (π+T*I) (by
      intro z hz
      simp only [Complex.zero_re,Complex.zero_im,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,
        add_zero,zero_add,uIcc_of_le pi_pos.le,uIcc_of_le hT] at hz
      exact (regular hr ν hz.1 hz.2.1).differentiableWithinAt)
  have h := congrArg Complex.re hz
  simp only [Complex.zero_re,Complex.zero_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,
    add_zero,zero_add,Complex.ofReal_zero,zero_mul,intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_of_le hT,smul_eq_mul,Complex.sub_re,Complex.I_mul_re] at h
  have hl := vertical ν hr 0 ⟨le_rfl,pi_pos.le⟩ T
  simp only [Complex.ofReal_zero,zero_add] at hl
  have hzero : (∫ y in Ioc (0:ℝ) T, (quotient ν r (y*I)).im) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ y ∂volume, y ≠ r from by simp [ae_iff])]
      with y hy using left ν r y hy
  rw [horizontal ν hr,vertical ν hr π ⟨pi_pos.le,le_rfl⟩ T,hl,hzero] at h
  simp_rw [right,integral_const_mul] at h
  linarith

end Polygon.CornerRate.Angle.Sommerfeld
