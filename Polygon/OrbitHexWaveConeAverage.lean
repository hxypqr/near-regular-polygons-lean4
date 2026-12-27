import Polygon.OrbitHexWaveConeAnalytic

/-! Integrating against the singular beta density preserves analyticity.
An explicit majorant permits termwise integration on a whole interval. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology MeasureTheory Metric Set FormalMultilinearSeries

private lemma restricted {P : ℝ → Prop} (h : ∀ᶠ u in 𝓝 (0:ℝ), P u) :
    ∀ᶠ u in 𝓝 (0:ℝ), ∀ v ∈ Ioc (0:ℝ) 1, P (u*v) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0:ℝ) hd] with u hu v hv
  apply hδ
  rw [mem_ball,dist_zero_right,norm_mul,Real.norm_of_nonneg hv.1.le]
  rw [mem_ball,dist_zero_right] at hu
  exact (mul_le_of_le_one_right (norm_nonneg _) hv.2).trans_lt hu

private lemma moment_bound (n : ℕ) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    ‖weight v * v^n‖ ≤ weight v := by
  have hw : 0 ≤ weight v := by unfold weight; positivity
  rw [norm_mul,Real.norm_of_nonneg hw,norm_pow,Real.norm_of_nonneg hv.1.le]
  exact mul_le_of_le_one_right hw (pow_le_one₀ hv.1.le hv.2)

lemma analytic_average {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun u => ∫ v in Ioc (0:ℝ) 1, weight v * f (u*v)) 0 := by
  obtain ⟨p,hp⟩ := h
  let c := fun n => (∫ v in Ioc (0:ℝ) 1, weight v * v^n) * p.coeff n
  refine ⟨ofScalars ℝ c, hasFPowerSeriesAt_iff.mpr ?_⟩
  have he := hasFPowerSeriesAt_iff.mp hp
  filter_upwards [he,restricted he] with u hu hv
  simp only [zero_add,smul_eq_mul,coeff_ofScalars] at hu hv ⊢
  let F := fun (n : ℕ) (v : ℝ) => weight v * v^n * (u^n * p.coeff n)
  have hm (n : ℕ) : IntegrableOn (fun v => weight v * v^n) (Ioc (0:ℝ) 1) := by
    refine density.1.mono' ?_ ?_
    · exact Measurable.aestronglyMeasurable (by unfold weight;fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hx using moment_bound n hx
  have hi (n : ℕ) : IntegrableOn (F n) (Ioc (0:ℝ) 1) :=
    (hm n).mul_const _
  have hb : Summable fun n => ∫ v in Ioc (0:ℝ) 1, ‖F n v‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      ?_ (hu.summable.norm.mul_left π)
    intro n
    rw [← density.2,← integral_mul_const]
    refine integral_mono_ae (hi n).norm (density.1.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hx
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (moment_bound n hx) (norm_nonneg _)
  have hd := hasSum_integral_of_summable_integral_norm hi hb
  have hi' (n : ℕ) : (∫ v in Ioc (0:ℝ) 1, F n v) = u^n * c n := by
    unfold F c
    rw [integral_mul_const]
    ring
  have hf : (∫ v in Ioc (0:ℝ) 1, ∑' n, F n v) =
      ∫ v in Ioc (0:ℝ) 1, weight v * f (u*v) := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro v hx
    dsimp only
    rw [← (hv v hx).tsum_eq,← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F
    rw [mul_pow]
    ring
  simp_rw [hi',hf] at hd
  exact hd

theorem angular_average {A B : ℝ} (κ : ℝ) (h : cos A ≠ cos B) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ᶠ u in 𝓝 (0:ℝ), 0 ≤ u → F u = integral A B κ u := by
  obtain ⟨f,hf,he⟩ := angular_extension κ h
  refine ⟨_,analytic_average hf,?_⟩
  filter_upwards [restricted he] with u hu h₀
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro v hv
  dsimp only
  rw [hu v hv (mul_nonneg h₀ hv.1.le)]

end Polygon.Hexagon.Packet.Front
