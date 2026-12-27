import Polygon.BridgePeak

/-! Passing from coupled excursion maxima to one-sided exit
probabilities at every strictly positive threshold. -/
noncomputable section
namespace Polygon.Hinge.Tent
open Filter Topology MeasureTheory Set Metric Real ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Ω → Curve} {V : Ω → ℝ}

lemma gaussian_atomless
    (hV : ∀ l u : ℝ, l ≤ u → μ.real (V ⁻¹' Ioc l u) =
      sqrt (2/π)*(∫ s in l..u, exp (-2*s^2))) (z : ℝ) : μ {ω | V ω = z} = 0 := by
  by_contra he
  let m := μ.real {ω | V ω = z}
  have hm : 0 < m := ENNReal.toReal_pos he (measure_ne_top _ _)
  let c := sqrt (2/π)
  have hc : 0 < c := by unfold c; positivity
  let d := m / (2*c)
  have hd : 0 < d := by unfold d; positivity
  have hle : z-d ≤ z := sub_le_self _ hd.le
  have hsub : {ω | V ω = z} ⊆ V ⁻¹' Ioc (z-d) z := by
    intro ω hω
    change V ω = z at hω
    exact ⟨by linarith,hω.le⟩
  have hb : m ≤ c*d := by
    refine (measureReal_mono hsub).trans ?_
    rw [hV _ _ hle]
    apply mul_le_mul_of_nonneg_left _ hc.le
    have hf : Continuous (fun s : ℝ => exp (-2*s^2)) := by fun_prop
    apply le_trans (intervalIntegral.integral_mono_on hle
      (hf.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ))) ?_)
    · rw [intervalIntegral.integral_const,smul_eq_mul]
      linarith
    · intro x _
      exact exp_le_one_iff.mpr (by nlinarith)
  have hcd : c*d = m/2 := by unfold d; field_simp
  linarith

lemma coupled_tail {f : Ω → ℝ} {g : ℝ → Ω → ℝ}
    (hf : Measurable f) (hg : ∀ ε, Measurable (g ε))
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun ε => g ε ω) (𝓝[>] (0:ℝ)) (𝓝 (f ω)))
    {z : ℝ} (hz : μ {ω | f ω = z} = 0) :
    Tendsto (fun ε => tail μ (g ε) z) (𝓝[>] (0:ℝ)) (𝓝 (tail μ f z)) := by
  let F (v : Ω → ℝ) := {ω | z ≤ v ω}.indicator (fun _ => (1:ℝ))
  have he (v : Ω → ℝ) (hv : Measurable v) : tail μ v z = ∫ ω, F v ω ∂μ := by
    unfold F
    rw [integral_indicator (measurableSet_le measurable_const hv),setIntegral_const,
      smul_eq_mul,mul_one]
    rfl
  simp_rw [he _ hf,fun ε => he (g ε) (hg ε)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun ε =>
      (measurable_const.indicator (measurableSet_le measurable_const (hg ε))).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun ω => by
      simp [F,indicator]
      split <;> simp
  · exact integrable_const _
  · have hz' : ∀ᵐ ω ∂μ, f ω ≠ z := ae_iff.mpr (by simpa using hz)
    filter_upwards [hl,hz'] with ω hw hne
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hne with h|h
    · filter_upwards [hw.eventually (gt_mem_nhds h)] with ε hε
      simp [F,h.not_ge,hε.not_ge]
    · filter_upwards [hw.eventually (lt_mem_nhds h)] with ε hε
      simp [F,h.le,hε.le]

theorem peak_exit (hr : Measurable R) (hv : Measurable V) (hind : IndepFun R V μ)
    (hp : ∀ ω, Pinned (R ω))
    (hV : ∀ l u : ℝ, l ≤ u → μ.real (V ⁻¹' Ioc l u) =
      sqrt (2/π)*(∫ s in l..u, exp (-2*s^2)))
    {Y : ℝ → Ω → Curve} (hY : ∀ ε, Measurable (Y ε))
    {C : ℝ} (hb : ∀ ε, 0 < ε → ∀ ω, dist (Y ε ω) (R ω + V ω • weight) ≤ C*ε)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun ε => tail μ (fun ω => peak (Y ε ω)) z) (𝓝[>] (0:ℝ))
      (𝓝 (tail μ (fun ω => value (R ω) (V ω)) z)) := by
  refine coupled_tail (continuous_value.measurable.comp (hr.prodMk hv))
    (fun ε => continuous_peak.measurable.comp (hY ε)) ?_
    (atomless hr hv hind hp (gaussian_atomless hV) hz)
  filter_upwards with ω
  have ht : Tendsto (fun ε => C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Ioi 0))).const_mul C
  apply (continuous_peak.tendsto (R ω + V ω • weight)).comp
    (f := fun ε => Y ε ω)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hb ε hε ω) ht

end Polygon.Hinge.Tent
