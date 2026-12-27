import Mathlib

/-! # Rayleigh identity for a positive half wave -/
noncomputable section
namespace Polygon.Trials
open Real Set MeasureTheory Filter
open scoped ContDiff Topology

namespace HalfWave
variable {l δ t x : ℝ}

def mode (l x : ℝ) := sin (π/l*x)

def slope (l x : ℝ) := cos (π/l*x) * (π/l)

theorem mode_smooth (l : ℝ) : ContDiff ℝ ∞ (mode l) := by
  unfold mode
  fun_prop

theorem mode_deriv (l x : ℝ) : HasDerivAt (mode l) (slope l x) x :=
  ((hasDerivAt_id' x).const_mul (π/l)).sin.congr_deriv (by simp [slope])

theorem mode_pos (hl : 0 < l) (hx : x ∈ Ioo 0 l) : 0 < mode l x := by
  apply sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hx.1)
  exact (mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < π/l)).trans_eq
    (div_mul_cancel₀ _ hl.ne')

theorem mode_end (hl : 0 < l) : mode l l = 0 := by
  rw [mode,div_mul_cancel₀ _ hl.ne',sin_pi]

theorem mass_pos (hl : 0 < l) : 0 < ∫ x in Ioo 0 l, mode l x ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hl.le]
  have hx : l/2 ∈ Ioo 0 l := ⟨half_pos hl,half_lt_self hl⟩
  exact intervalIntegral.integral_pos hl ((mode_smooth l).continuous.pow 2).continuousOn
    (fun x _ => sq_nonneg _) ⟨_,Ioo_subset_Icc_self hx,sq_pos_of_pos (mode_pos hl hx)⟩

theorem energy (hl : 0 < l) :
    (∫ x in Ioo 0 l, slope l x ^ 2) = π^2/l^2 * ∫ x in Ioo 0 l, mode l x ^ 2 := by
  have hc : Continuous (slope l) := by unfold slope; fun_prop
  have h₁ : Continuous (fun x => slope l x ^ 2) := hc.pow 2
  have h₂ : Continuous (fun x => π^2/l^2 * mode l x ^ 2) :=
    continuous_const.mul ((mode_smooth l).continuous.pow 2)
  have hh (x : ℝ) : HasDerivAt (fun x => mode l x * slope l x)
      (slope l x ^ 2 - π^2/l^2 * mode l x ^ 2) x := by
    have h := (mode_deriv l x).mul (((hasDerivAt_id' x).const_mul (π/l)).cos.mul_const (π/l))
    apply h.congr_deriv
    simp only [mode,slope]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=l) (fun x _ => hh x) ((h₁.sub h₂).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,mode_end hl,show mode l 0 = 0 by simp [mode],
    zero_mul,zero_mul,sub_zero,intervalIntegral.integral_of_le hl.le,
    intervalIntegral.integral_of_le hl.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at he
  exact sub_eq_zero.mp he

end HalfWave
end Polygon.Trials
