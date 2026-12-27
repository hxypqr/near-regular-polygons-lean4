import Polygon.OrbitHexWaveInversion

/-! A quantitative stationary phase estimate in the seven normal
coordinates. The error uses one weighted Fourier moment only. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Quadratic
open Real Filter Topology MeasureTheory Finset

variable {h : ℝ} {a A : V → ℂ}

def weight (A : V → ℂ) := ∫ ξ, |Q ξ| * ‖A ξ‖

theorem Symbol.dual_error (S : Symbol a A) (hh : 0 < h) :
    ‖(∫ ξ, phase (-h * Q ξ) * A ξ) - a 0‖ ≤ h * weight A := by
  have ha : a 0 = ∫ ξ, A ξ := by simp [S.synthesis,pairing,phase]
  have hi : Integrable (fun ξ => phase (-h * Q ξ) * A ξ) := by
    refine S.frequency.norm.mono'
      ((show Continuous (fun ξ => phase (-h * Q ξ)) by unfold phase Q;fun_prop).aestronglyMeasurable.mul
        S.frequency.aestronglyMeasurable) ?_
    filter_upwards with ξ
    simp [norm_phase]
  rw [ha,← integral_sub hi S.frequency,weight,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hi.sub S.frequency).norm (S.moment.const_mul h) ?_)
  filter_upwards with ξ
  change ‖phase (-h * Q ξ) * A ξ - A ξ‖ ≤ _
  rw [← sub_one_mul,norm_mul]
  have he : ‖phase (-h * Q ξ) - 1‖ ≤ h * |Q ξ| := by
    rw [phase,mul_comm _ Complex.I]
    simpa only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hh] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=-h * Q ξ))
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (le_of_eq (by ring))

def oscillation (a : V → ℂ) (h : ℝ) :=
  ((↑(2*π*h):ℂ)^3)⁻¹ * ∫ x, phase (Q x/h) * a x

lemma factor_scale (hh : 0 < h) :
    ((↑(2*π*h):ℂ)^3)⁻¹ * factor h 0 = (↑(√(2*π*h)):ℂ) * phase (3*π/4) := by
  rw [factor_zero hh,← mul_assoc]
  congr 1
  rw [← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_mul]
  congr 1
  have hp : 0 < 2*π*h := by positivity
  rw [show (7:ℕ) = 2*3 + 1 from rfl,pow_succ (√(2*π*h)),pow_mul,sq_sqrt hp.le]
  field_simp

theorem Symbol.stationary (S : Symbol a A) (hh : 0 < h) :
    ‖oscillation a h - (√(2*π*h) : ℝ) • (phase (3*π/4) * a 0)‖ ≤
      √(2*π*h) * (h * weight A) := by
  rw [oscillation,S.inversion hh,← mul_assoc,factor_scale hh,Complex.real_smul,← mul_assoc,
    ← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    norm_phase,mul_one]
  exact mul_le_mul_of_nonneg_left (S.dual_error hh) (by positivity)

end Polygon.Hexagon.Packet.Quadratic
