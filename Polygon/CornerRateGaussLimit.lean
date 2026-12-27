import Mathlib

/-! Almost sure limits of centered scalar normals. One nonzero
frequency near zero controls convergence of all variances. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma char_convergence {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, AEMeasurable (X n) μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) (t : ℝ) :
    Tendsto (fun n => charFun (μ.map (X n)) t) atTop (𝓝 (charFun (μ.map Y) t)) := by
  have hy := aemeasurable_of_tendsto_metrizable_ae atTop hm h
  let f := fun x : ℝ => Complex.exp (t*x*Complex.I)
  have hc : Continuous f := by unfold f; fun_prop
  have he (Z : Ω → ℝ) (hz : AEMeasurable Z μ) :
      charFun (μ.map Z) t = ∫ ω, f (Z ω) ∂μ := by
    rw [charFun_apply_real]
    exact integral_map hz hc.aestronglyMeasurable
  simp_rw [fun n => he (X n) (hm n),he Y hy]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hc.measurable.comp_aemeasurable (hm n)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with ω
    simp [f,Complex.norm_exp]
  filter_upwards [h] with ω hω
  exact (hc.tendsto _).comp hω

lemma normal_char (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 v) t = (↑(exp (-v.val * t^2/2)) : ℂ) := by
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  simp only [Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat,mul_zero,zero_mul,zero_sub,
    neg_mul,neg_div]
  rfl

lemma centered_limit {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, AEMeasurable (X n) μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (v : ℕ → ℝ≥0) (hv : ∀ n, μ.map (X n) = gaussianReal 0 (v n)) :
    ∃ w, μ.map Y = gaussianReal 0 w := by
  have hy := aemeasurable_of_tendsto_metrizable_ae atTop hm h
  haveI := Measure.isProbabilityMeasure_map hy
  have hc := char_convergence hm h
  simp_rw [hv,normal_char] at hc
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), charFun (μ.map Y) t ≠ 0 :=
    ((continuous_charFun.continuousAt (x := (0:ℝ))).eventually_ne (by
      simp [charFun_zero] : charFun (μ.map Y) 0 ≠ 0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,hne⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and hn).exists
  have hl := ((hc a).norm.log (norm_ne_zero_iff.mpr hne)).const_mul (-2/a^2)
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_exp,Real.log_exp] at hl
  let w := -2/a^2 * log ‖charFun (μ.map Y) a‖
  have hlim : Tendsto (fun n => (v n).val) atTop (𝓝 w) := by
    refine hl.congr' (Eventually.of_forall ?_)
    intro n
    field_simp
  have hw : 0 ≤ w := ge_of_tendsto' hlim fun n => (v n).property
  refine ⟨⟨w,hw⟩,Measure.ext_of_charFun ?_⟩
  ext t : 1
  rw [normal_char]
  exact tendsto_nhds_unique (hc t)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((hlim.neg.mul_const (t^2)).div_const 2).rexp))

end Polygon.CornerRate.Construction
