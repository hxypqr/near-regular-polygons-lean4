import Polygon.Basic

/-! # Spatial averaging of a uniformly time-integrable scalar family -/

noncomputable section
namespace Polygon.CornerRate.Sector
open MeasureTheory Filter

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {ν : Measure ℝ} [SFinite ν] {f : X → ℂ} {K : X → ℝ → ℂ} {M : ℝ}

lemma exchange (hf : Measurable f) (hi : Integrable f μ)
    (hm : Measurable (Function.uncurry K)) (hk : ∀ᵐ x ∂μ, Integrable (K x) ν)
    (hb : ∀ x, (∫ t, ‖K x t‖ ∂ν) ≤ M) :
    Integrable (fun t => ∫ x, f x * K x t ∂μ) ν ∧
    (∫ t, ‖∫ x, f x * K x t ∂μ‖ ∂ν) ≤ (∫ x, ‖f x‖ ∂μ) * M ∧
    (∫ t, ∫ x, f x * K x t ∂μ ∂ν) = ∫ x, f x * (∫ t, K x t ∂ν) ∂μ := by
  let G : X × ℝ → ℂ := fun z => f z.1 * K z.1 z.2
  have hg : Measurable G := (hf.comp measurable_fst).mul hm
  have h (x : X) : (∫ t, ‖G (x,t)‖ ∂ν) ≤ ‖f x‖ * M := by
    simp only [G,norm_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have hG : Integrable G (μ.prod ν) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hk] with x hx using hx.const_mul (f x)
    · refine (hi.norm.mul_const M).mono'
        (hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg _))]
      exact h x
  refine ⟨hG.integral_prod_right,?_,?_⟩
  · rw [← integral_mul_const]
    calc
      _ ≤ ∫ t, ∫ x, ‖G (x,t)‖ ∂μ ∂ν := by
        apply integral_mono hG.integral_prod_right.norm hG.norm.integral_prod_right
        intro t
        exact norm_integral_le_integral_norm _
      _ = ∫ x, ∫ t, ‖G (x,t)‖ ∂ν ∂μ :=
        (integral_integral_swap (f := fun x t => ‖G (x,t)‖) hG.norm).symm
      _ ≤ _ := integral_mono hG.norm.integral_prod_left (hi.norm.mul_const M) h
  · simp_rw [← integral_const_mul]
    exact (integral_integral_swap (f := fun x t => f x * K x t) hG).symm

end Polygon.CornerRate.Sector
