import Polygon.Basic

/-! # Uniqueness from integer Laplace moments on the positive half-line -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set
open scoped Polynomial

variable {f : ℝ → ℝ}

private lemma exp_mem {x : ℝ} (hx : 0 < x) : exp (-x) ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)⟩

private lemma test_int (hi : IntegrableOn f (Ioi (0:ℝ))) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x => g (exp (-x)) * f x) (Ioi (0:ℝ)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hg.continuousOn
  unfold IntegrableOn at hi ⊢
  refine (hi.norm.const_mul C).mono'
    (((hg.comp (continuous_exp.comp continuous_neg)).aestronglyMeasurable).mul
      hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ (exp_mem hx)) (norm_nonneg _)

private lemma poly_test (hi : IntegrableOn f (Ioi (0:ℝ)))
    (h : ∀ k : ℕ, (∫ x in Ioi (0:ℝ), exp (-x)^k * f x) = 0) (p : ℝ[X]) :
    (∫ x in Ioi (0:ℝ), p.eval (exp (-x)) * f x) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add,add_mul]
    rw [integral_add (test_int hi p.continuous) (test_int hi q.continuous),hp,hq,add_zero]
  | monomial k a =>
    simp_rw [Polynomial.eval_monomial, mul_assoc a]
    rw [integral_const_mul,h,mul_zero]

private lemma cont_test (hi : IntegrableOn f (Ioi (0:ℝ)))
    (h : ∀ k : ℕ, (∫ x in Ioi (0:ℝ), exp (-x)^k * f x) = 0)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in Ioi (0:ℝ), g (exp (-x)) * f x) = 0 := by
  let N := ∫ x in Ioi (0:ℝ), ‖f x‖
  let A := ∫ x in Ioi (0:ℝ), g (exp (-x)) * f x
  have hn : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  change A = 0
  by_contra ha
  let ε := ‖A‖ / (N+1)
  have he : 0 < ε := div_pos (norm_pos_iff.mpr ha) (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hg.continuousOn ε he
  have he' : ‖A‖ ≤ ε * N := by
    rw [← sub_zero A,← poly_test hi h p]
    unfold A N
    rw [← integral_sub (test_int hi hg) (test_int hi p.continuous),← integral_const_mul]
    apply norm_integral_le_of_norm_le ((show Integrable f (volume.restrict (Ioi (0:ℝ)))
      from hi).norm.const_mul ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hh := hp _ (exp_mem hx)
    rw [← sub_mul,norm_mul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hlt := mul_lt_mul_of_pos_left (lt_add_one N) he
  rw [show ε * (N+1) = ‖A‖ from div_mul_cancel₀ _ (by positivity)] at hlt
  exact hlt.not_ge he'

theorem moment_unique {u : ℝ} (hi : IntegrableOn f (Ioi (0:ℝ)))
    (hc : ContinuousAt f u) (hu : 0 < u)
    (h : ∀ k : ℕ, (∫ x in Ioi (0:ℝ), exp (-x)^k * f x) = 0) : f u = 0 := by
  by_contra hf
  have hl : ContinuousAt (fun y => f u * f (-log y)) (exp (-u)) := by
    refine continuousAt_const.mul (ContinuousAt.comp ?_ (continuousAt_log (exp_pos (-u)).ne').neg)
    simpa using hc
  have he : ∀ᶠ y in 𝓝 (exp (-u)), 0 < f u * f (-log y) :=
    hl.tendsto.eventually (lt_mem_nhds (by simpa using mul_self_pos.mpr hf))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  let g := fun y => max (r - |y - exp (-u)|) 0 * f u
  have hg : Continuous g := by unfold g; fun_prop
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun x => g (exp (-x)) * f x := by
    filter_upwards with x
    change 0 ≤ g (exp (-x)) * f x
    unfold g
    rw [mul_assoc]
    by_cases hx : |exp (-x) - exp (-u)| < r
    · have hx' : 0 < f u * f (-log (exp (-x))) := hr' (by rwa [Metric.mem_ball,Real.dist_eq])
      simp only [log_exp,neg_neg] at hx'
      exact mul_nonneg (le_max_right ..) hx'.le
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)),zero_mul]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp (test_int hi hg)).mp (cont_test hi h hg)
  have ha : ContinuousAt (fun x => g (exp (-x)) * f x) u :=
    (hg.comp (continuous_exp.comp continuous_neg)).continuousAt.mul hc
  have hb : ∀ᶠ x in 𝓝 u, g (exp (-x)) * f x ≠ 0 ∧ x ∈ Ioi (0:ℝ) :=
    (ha.eventually_ne (by simp [g,hr.le,hf,hr.ne'])).and (Ioi_mem_nhds hu)
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp hb
  have hm : volume (Metric.ball u s) = 0 := by
    rw [EventuallyEq,ae_iff] at hz
    rw [Measure.restrict_apply' measurableSet_Ioi] at hz
    apply measure_mono_null _ hz
    intro x hx
    exact ⟨(hs' hx).1,(hs' hx).2⟩
  exact ((Metric.isOpen_ball.measure_pos volume ⟨_,Metric.mem_ball_self hs⟩).ne') hm

end CornerRate.Sector
end Polygon
