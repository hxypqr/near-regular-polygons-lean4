import Mathlib

/-! Taylor coefficients for the triangle angle sums. -/

noncomputable section
namespace Polygon.Triangle
open Real Filter
open scoped Topology

def f (x : ℝ) := 1/x
def g (x : ℝ) := Real.cot (x/2)

lemma f_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt f (-(f x)^2) x := by
  have h := (hasDerivAt_id' x).inv hx
  unfold f
  simp only [one_div]
  simpa only [inv_pow,Pi.inv_def, neg_div,one_div] using h

lemma f_deriv₂ {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv f) (2*(f x)^3) x := by
  have he : deriv f =ᶠ[𝓝 x] -(f^2) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (f_deriv hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! ((f_deriv hx).pow 2).neg using 1
  norm_num
  ring

lemma f_deriv₃ {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (deriv f)) (-6*(f x)^4) x := by
  have he : deriv (deriv f) =ᶠ[𝓝 x] fun y => 2*(f y)^3 := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (f_deriv₂ hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! ((f_deriv hx).pow 3).const_mul (2:ℝ) using 1
  norm_num
  ring

lemma g_deriv {x : ℝ} (hx : Real.sin (x/2) ≠ 0) :
    HasDerivAt g (-(1+(g x)^2)/2) x := by
  have h := (hasDerivAt_id' x).div_const 2
  have hd := h.cos.div h.sin hx
  unfold g
  simp only [Real.cot_eq_cos_div_sin]
  convert! hd using 1
  field_simp
  ring

lemma g_deriv₂ {x : ℝ} (hx : Real.sin (x/2) ≠ 0) :
    HasDerivAt (deriv g) (g x*(1+(g x)^2)/2) x := by
  have hc : ContinuousAt (fun y : ℝ => Real.sin (y/2)) x := by fun_prop
  have he : deriv g =ᶠ[𝓝 x] fun y => -(1+(g y)^2)/2 := by
    filter_upwards [hc.eventually_ne hx] with y hy
    exact (g_deriv hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! ((((g_deriv hx).pow 2).const_add (1:ℝ)).neg.div_const 2) using 1
  norm_num
  ring

lemma g_deriv₃ {x : ℝ} (hx : Real.sin (x/2) ≠ 0) :
    HasDerivAt (deriv (deriv g)) (-(1+3*(g x)^2)*(1+(g x)^2)/4) x := by
  have hc : ContinuousAt (fun y : ℝ => Real.sin (y/2)) x := by fun_prop
  have he : deriv (deriv g) =ᶠ[𝓝 x] fun y => g y*(1+(g y)^2)/2 := by
    filter_upwards [hc.eventually_ne hx] with y hy
    exact (g_deriv₂ hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! ((g_deriv hx).mul (((g_deriv hx).pow 2).const_add (1:ℝ))).div_const 2 using 1
  norm_num
  ring

/-- Quadratic and cubic coefficients at the equilateral angle. -/
theorem f_at_equilateral :
    iteratedDeriv 2 f (π/3) = 54/π^3 ∧ iteratedDeriv 3 f (π/3) = -486/π^4 := by
  have hp : π/3 ≠ 0 := by positivity
  change iteratedDeriv (1+1) f (π/3) = _ ∧ iteratedDeriv (2+1) f (π/3) = _
  rw [iteratedDeriv_succ (n:=2), iteratedDeriv_succ (n:=1), iteratedDeriv_one]
  rw [(f_deriv₂ hp).deriv, (f_deriv₃ hp).deriv]
  unfold f
  constructor <;> ring

theorem g_at_equilateral :
    iteratedDeriv 2 g (π/3) = 2*√3 ∧ iteratedDeriv 3 g (π/3) = -10 := by
  have hp : Real.sin (π/3/2) ≠ 0 := by
    rw [show π/3/2=π/6 by ring,Real.sin_pi_div_six]
    norm_num
  have he : g (π/3) = √3 := by
    rw [g,Real.cot_eq_cos_div_sin,show π/3/2=π/6 by ring,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  change iteratedDeriv (1+1) g (π/3) = _ ∧ iteratedDeriv (2+1) g (π/3) = _
  rw [iteratedDeriv_succ (n:=2), iteratedDeriv_succ (n:=1), iteratedDeriv_one]
  rw [(g_deriv₂ hp).deriv, (g_deriv₃ hp).deriv, he, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  constructor <;> ring

def quadratic (u : ℝ → ℝ) : ℝ := iteratedDeriv 2 u (π/3) / 2
def cubic (u : ℝ → ℝ) : ℝ := iteratedDeriv 3 u (π/3) / 6

def determinant : ℝ := quadratic f * cubic g - cubic f * quadratic g

theorem determinant_eq : determinant = 9*(9*√3-5*π)/π^4 := by
  unfold determinant quadratic cubic
  rw [f_at_equilateral.1, f_at_equilateral.2, g_at_equilateral.1, g_at_equilateral.2]
  field_simp
  ring

theorem determinant_neg : determinant < 0 := by
  have h : 9*√3 < 5*π := by
    have h₁ : (9*√3)^2 = 243 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.pi_gt_d2,Real.sqrt_nonneg 3]
  rw [determinant_eq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr h)) (by positivity)

end Polygon.Triangle
