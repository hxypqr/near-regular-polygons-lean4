import Polygon.OrbitSquareIntegralMoments

/-! Evaluation of the weighted moments, including the resonant cases. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
variable {m n i j : ℕ}
attribute [local fun_prop] wave_cont

lemma slope_wave (m : ℕ) (x : ℝ) :
    slope m x^2 + freq m^2 * wave m x^2 = freq m^2 := by
  unfold slope
  change (freq m * cos (freq m * x))^2 + freq m^2 * sin (freq m * x)^2 = _
  linear_combination (freq m)^2 * sin_sq_add_cos_sq (freq m * x)

lemma sc_diag (m : ℕ) : sc m m = 0 := by
  have hd (x : ℝ) :
      HasDerivAt (fun t => wave m t * wave m t / 2) (slope m x * wave m x) x := by
    convert! (((wave_deriv m x).fun_mul (wave_deriv m x)).div_const 2) using 1
    ring
  rw [sc, integral_boundary (by fun_prop) hd]
  simp [wave_one, wave_zero]

lemma xsc_diag (hm : 0 < m) : xsc m m = -1/4 := by
  have hd (x : ℝ) :
      HasDerivAt (fun t => center t * (wave m t * wave m t))
        (wave m x * wave m x + 2 * (center x * (slope m x * wave m x))) x := by
    convert! (center_deriv x).fun_mul
      ((wave_deriv m x).fun_mul (wave_deriv m x)) using 1
    ring
  have hb := integral_boundary (by fun_prop) hd
  rw [integral_pair (by fun_prop) (by fun_prop), orthogonal_Icc hm hm, if_pos rfl,
    integral_const_mul, wave_one, wave_zero] at hb
  unfold xsc
  linarith

lemma xss_diag (hm : 0 < m) : xss m m = 0 := by
  have hd (x : ℝ) : HasDerivAt
      (fun t => center t * (wave m t * slope m t) - wave m t^2 / 2 -
        freq m^2/2 * center t^2)
      ((-2 * freq m^2) * (center x * (wave m x * wave m x))) x := by
    convert! (((center_deriv x).fun_mul ((wave_deriv m x).fun_mul (slope_deriv m x))).fun_sub
      (((wave_deriv m x).pow 2).div_const 2)).fun_sub
      (((center_deriv x).pow 2).const_mul (freq m^2/2)) using 1
    linear_combination -center x * slope_wave m x
  have hb := integral_boundary (by fun_prop) hd
  rw [integral_const_mul, wave_one, wave_zero] at hb
  have hne : -2 * freq m^2 ≠ 0 := by unfold freq; positivity
  apply mul_left_cancel₀ hne
  unfold xss
  rw [hb]
  unfold center
  ring

lemma sc_same (h : i%2 = m%2) : sc m i = 0 := by
  by_cases he : i=m
  · subst i; exact sc_diag _
  have hp : Even (m+i) := Nat.even_iff.mpr (by omega)
  apply mul_left_cancel₀ (neg_ne_zero.mpr (gap_ne he))
  rw [flux_sc, hp.neg_one_pow]
  ring

lemma sc_diff (h : i%2 ≠ m%2) :
    sc m i = 2 * freq m * freq i / gap m i := by
  have hp : Odd (m+i) := Nat.odd_iff.mpr (by omega)
  have hn := gap_ne (show i ≠ m by omega)
  have he := flux_sc m i
  rw [hp.neg_one_pow] at he
  apply (eq_div_iff hn).mpr
  linarith

lemma xsc_same (h : i%2 = m%2) (he : i ≠ m) :
    xsc m i = -(freq m * freq i) / gap m i := by
  have hp : Even (m+i) := Nat.even_iff.mpr (by omega)
  have hh := (flux_xsc m i).resolve_right he
  rw [hp.neg_one_pow] at hh
  apply (eq_div_iff (gap_ne he)).mpr
  linarith

lemma xsc_diff (h : i%2 ≠ m%2) : xsc m i = 0 := by
  have hp : Odd (m+i) := Nat.odd_iff.mpr (by omega)
  have he : i ≠ m := by omega
  apply mul_left_cancel₀ (gap_ne he)
  rw [(flux_xsc m i).resolve_right he, hp.neg_one_pow]
  ring

lemma xss_same (hm : 0 < m) (h : i%2 = m%2) : xss m i = 0 := by
  by_cases he : i=m
  · subst i; exact xss_diag hm
  have hh := flux_xss m i
  rw [sc_same h] at hh
  apply mul_left_cancel₀ (gap_ne he)
  linarith

lemma xss_diff (h : i%2 ≠ m%2) :
    xss m i = -4 * freq m * freq i / gap m i^2 := by
  have he : i ≠ m := by omega
  have hh := flux_xss m i
  rw [sc_diff h] at hh
  have hg := gap_ne he
  field_simp at hh ⊢
  linarith

lemma xxsc_eval (he : i ≠ m) :
    xxsc m i = sc m i / 4 - 2 * (freq i^2+3*freq m^2)*sc m i/gap m i^2 := by
  have hg := gap_ne he
  field_simp
  linarith [flux_xxsc m i]

end Polygon.Square.Sine
