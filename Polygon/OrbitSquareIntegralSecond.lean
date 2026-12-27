import Polygon.OrbitSquareIntegralValues

/-! The two diagonal moments of order two in the direct energy term. -/
noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
variable {m n i j : ℕ}
attribute [local fun_prop] wave_cont

def xxss (m : ℕ) := ∫ x in Icc (0:ℝ) 1, center x^2 * (wave m x * wave m x)
def xxcc (m : ℕ) := ∫ x in Icc (0:ℝ) 1, center x^2 * (slope m x * slope m x)

lemma slope_square (hm : 0 < m) :
    (∫ x in Icc (0:ℝ) 1, slope m x * slope m x) = freq m^2/2 := by
  have he (x : ℝ) : slope m x * slope m x = freq m^2 * cos (m * π * x)^2 := by
    unfold slope freq
    ring
  simp_rw [he, integral_const_mul, cos_square hm]
  ring

def momentPrimitive (m : ℕ) (x : ℝ) :=
  center x^2 * (wave m x * slope m x) - center x * (wave m x * wave m x)

lemma momentPrimitive_deriv (m : ℕ) (x : ℝ) : HasDerivAt (momentPrimitive m)
    (center x^2 * (slope m x^2 - freq m^2 * wave m x^2) - wave m x * wave m x) x := by
  convert! (((center_deriv x).pow 2).fun_mul
    ((wave_deriv m x).fun_mul (slope_deriv m x))).fun_sub
    ((center_deriv x).fun_mul ((wave_deriv m x).fun_mul (wave_deriv m x))) using 1
  rw [Pi.pow_apply]
  ring

lemma xxss_eval (hm : 0 < m) : xxss m = 1/24 - 1/(4*freq m^2) := by
  have hd (x : ℝ) : HasDerivAt (fun t =>
      freq m^2/3 * center t^3 - momentPrimitive m t)
      (2*freq m^2 * (center x^2 * (wave m x * wave m x)) + wave m x * wave m x) x := by
    convert! (((center_deriv x).pow 3).const_mul (freq m^2/3)).fun_sub
      (momentPrimitive_deriv m x) using 1
    linear_combination (center x)^2 * slope_wave m x
  have hh := integral_boundary (by fun_prop) hd
  rw [integral_pair (by fun_prop) (by fun_prop), integral_const_mul,
    orthogonal_Icc hm hm, if_pos rfl] at hh
  simp only [momentPrimitive, wave_zero, wave_one, center] at hh
  have hne : freq m ≠ 0 := by unfold freq; positivity
  field_simp
  unfold xxss center
  linarith

lemma xxcc_eval (m : ℕ) (hm : 0 < m) : xxcc m = freq m^2/24 + 1/4 := by
  have hd (x : ℝ) : HasDerivAt (fun t =>
      -(freq m^2/3 * center t^3 + momentPrimitive m t))
      (-2 * (center x^2 * (slope m x * slope m x)) + wave m x * wave m x) x := by
    convert! ((((center_deriv x).pow 3).const_mul (freq m^2/3)).fun_add
      (momentPrimitive_deriv m x)).neg using 1
    linear_combination -(center x)^2 * slope_wave m x
  have hh := integral_boundary (by fun_prop) hd
  rw [integral_pair (by fun_prop) (by fun_prop), integral_const_mul,
    orthogonal_Icc hm hm, if_pos rfl] at hh
  simp only [momentPrimitive, wave_zero, wave_one, center] at hh
  unfold xxcc center
  linarith

end Polygon.Square.Sine
