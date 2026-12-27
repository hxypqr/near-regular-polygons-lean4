import Polygon.Basic

/-! # Quadrant Gaussian integration with a mixed term

The substitution y = tx and integration first in x reduce the
quadrant integral to an arctangent.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)
abbrev quadrant : Measure (ℝ × ℝ) := ray.prod ray

def gaussian (a b c : ℝ) (z : ℝ × ℝ) :=
  exp (-(a*z.1^2 + b*z.2^2 - 2*c*z.1*z.2))

lemma gaussian_int {a b c : ℝ} (h : |c| < b) (ha : b ≤ a) :
    Integrable (gaussian a b c) quadrant := by
  have hr : Integrable (fun x : ℝ => exp (-(b-|c|)*x^2)) ray :=
    (integrable_exp_neg_mul_sq (sub_pos.mpr h)).integrableOn
  apply (hr.mul_prod hr).mono' (show Continuous (gaussian a b c) by
    unfold gaussian; fun_prop).aestronglyMeasurable
  filter_upwards with z
  rw [gaussian,Real.norm_of_nonneg (exp_pos _).le,← exp_add,exp_le_exp]
  have hz := mul_nonneg (abs_nonneg c) (sq_nonneg (|z.1| - |z.2|))
  have hc := le_abs_self (c*z.1*z.2)
  rw [abs_mul,abs_mul] at hc
  rw [sub_sq,sq_abs,sq_abs] at hz
  nlinarith only [hz,hc,mul_le_mul_of_nonneg_right ha (sq_nonneg z.1)]

private lemma radial_int {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => x * exp (-(r*x^2))) ray ∧
    (∫ x, x * exp (-(r*x^2)) ∂ray) = 1 / (2*r) := by
  let g := fun x : ℝ => -exp (-(r*x^2))/(2*r)
  have hc : Continuous g := by unfold g; fun_prop
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt g (x * exp (-(r*x^2))) x := by
    intro x _
    have hh := (((((hasDerivAt_id' x).pow 2).const_mul r).neg.exp).neg.div_const (2*r))
    convert! hh using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    field_simp
    ring
  have hp : ∀ x ∈ Ioi (0:ℝ), 0 ≤ x * exp (-(r*x^2)) := fun x hx =>
    mul_nonneg (le_of_lt hx) (exp_pos _).le
  have hl : Tendsto g atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => -(r*x^2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hr)
    simpa only [g,Function.comp_apply,Function.comp_def,neg_zero,zero_div] using (tendsto_exp_atBot.comp ht).neg.div_const (2*r)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc.continuousWithinAt hd hp hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt hd hp hl]
  simp [g,neg_div]

private lemma slopes {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (he : a*b-c^2=d^2) :
    (∀ t : ℝ, 0 < a+b*t^2-2*c*t) ∧
    Integrable (fun t => 1/(2*(a+b*t^2-2*c*t))) ray ∧
    (∫ t, 1/(2*(a+b*t^2-2*c*t)) ∂ray) = (π/2+arctan (c/d))/(2*d) := by
  have hi (t : ℝ) : b*(a+b*t^2-2*c*t) = d^2+(b*t-c)^2 := by
    linear_combination he
  have hp (t : ℝ) : 0 < a+b*t^2-2*c*t :=
    pos_of_mul_pos_right ((hi t).symm ▸ (show 0 < d^2+(b*t-c)^2 by positivity)) hb.le
  let g := fun t => arctan ((b*t-c)/d)/(2*d)
  have hc : Continuous g := by unfold g; fun_prop
  have hder : ∀ t ∈ Ioi (0:ℝ), HasDerivAt g (1/(2*(a+b*t^2-2*c*t))) t := by
    intro t _
    have hh := ((((hasDerivAt_id' t).const_mul b).sub_const c).div_const d).arctan.div_const (2*d)
    convert! hh using 1
    have ht := hp t
    have hu : 1+((b*t-c)/d)^2 = b*(a+b*t^2-2*c*t)/d^2 := by
      rw [hi]
      field_simp
    rw [hu]
    generalize a+b*t^2-2*c*t = r at ht ⊢
    field_simp
  have hn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ 1/(2*(a+b*t^2-2*c*t)) := fun t _ =>
    (one_div_pos.mpr (mul_pos (by norm_num) (hp t))).le
  have hl : Tendsto g atTop (𝓝 (π/2/(2*d))) := by
    have ht : Tendsto (fun t : ℝ => (b*t-c)/d) atTop atTop := by
      apply tendsto_atTop.2
      intro y
      filter_upwards [eventually_ge_atTop ((y*d+c)/b)] with t ht
      exact (le_div_iff₀ hd).mpr (by linarith [(div_le_iff₀ hb).mp ht])
    exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp ht).div_const (2*d)
  refine ⟨hp,integrableOn_Ioi_deriv_of_nonneg hc.continuousWithinAt hder hn hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt hder hn hl]
  simp [g,neg_div,add_div]

theorem quadrant_gaussian {a b c d : ℝ} (h : |c| < b) (ha : b ≤ a)
    (hd : 0 < d) (he : a*b-c^2=d^2) :
    (∫ z, gaussian a b c z ∂quadrant) = (π/2+arctan (c/d))/(2*d) := by
  obtain ⟨hp,hi,hu⟩ := slopes ((abs_nonneg c).trans_lt h) hd he
  let f := fun x t : ℝ => x * exp (-((a+b*t^2-2*c*t)*x^2))
  have hf : Integrable (Function.uncurry f) quadrant := by
    apply (integrable_prod_iff' (show Continuous (Function.uncurry f) by
      unfold f Function.uncurry; fun_prop).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (radial_int (hp t)).1,?_⟩
    apply hi.congr
    filter_upwards with t
    rw [← (radial_int (hp t)).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact (Real.norm_of_nonneg (mul_nonneg hx.le (exp_pos _).le)).symm
  rw [integral_prod _ (gaussian_int h ha),← hu]
  calc
    _ = ∫ x, ∫ t, f x t ∂ray ∂ray := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hc := integral_comp_mul_left_Ioi (fun y => gaussian a b c (x,y)) 0 hx
      rw [mul_zero,smul_eq_mul] at hc
      rw [show (∫ y, gaussian a b c (x,y) ∂ray) =
        x * (∫ t, gaussian a b c (x,x*t) ∂ray) by
          rw [hc,mul_inv_cancel_left₀ hx.ne'],← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      simp only [gaussian,f]
      ring_nf
    _ = _ := by
      rw [integral_integral_swap hf]
      exact integral_congr_ae (Eventually.of_forall fun t => (radial_int (hp t)).2)

end CornerRate.Angle
end Polygon
