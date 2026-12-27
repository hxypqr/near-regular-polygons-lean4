import Polygon.OrbitWordParamInversion

/-! # Uniform stationary phase for the (3r−2)-dimensional quadratic form -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {h : ℝ} {a A : V m → ℂ}

def weight (A : V m → ℂ) := ∫ ξ, |Q ξ| * ‖A ξ‖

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

def amplitude (m : ℕ) (h : ℝ) := (2*π*h)^(((m:ℝ)+1)/2-1)

def stationaryTerm (m : ℕ) (h : ℝ) (z : ℂ) :=
  amplitude m h • (phase (((m:ℝ)+1)*π/4) * z)

def oscillation (a : V m → ℂ) (h : ℝ) :=
  ((↑(2*π*h):ℂ)^(m+1))⁻¹ * ∫ x, phase (Q x/h) * a x

lemma factor_scale (hh : 0 < h) :
    ((↑(2*π*h):ℂ)^(m+1))⁻¹ * factor m h 0 =
      (↑(amplitude m h):ℂ) * phase (((m:ℝ)+1)*π/4) := by
  rw [factor_zero hh,← mul_assoc]
  congr 1
  rw [← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_mul]
  congr 1
  have hp : 0 < 2*π*h := by positivity
  rw [sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast,
    ← Real.rpow_neg hp.le,← Real.rpow_add hp,amplitude]
  congr 1
  push_cast
  ring

lemma amplitude_pos (m : ℕ) (hh : 0 < h) : 0 < amplitude m h := by unfold amplitude;positivity

theorem Symbol.stationary (S : Symbol a A) (hh : 0 < h) :
    ‖oscillation a h - stationaryTerm m h (a 0)‖ ≤ amplitude m h * (h * weight A) := by
  rw [oscillation,S.inversion hh,← mul_assoc,factor_scale hh,stationaryTerm,Complex.real_smul,
    ← mul_assoc,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (amplitude_pos m hh).le,
    norm_phase,mul_one]
  exact mul_le_mul_of_nonneg_left (S.dual_error hh) (amplitude_pos m hh).le

end Polygon.Transfer.NormalForm
