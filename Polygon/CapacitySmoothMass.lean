import Polygon.CapacityTestMass

/-! A sequence of smooth compactly supported tests for a half-open
interval. The values at the two endpoints are deliberately different
so that no hypothesis excluding atoms is needed. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter Real
open scoped Topology ContDiff ENNReal

variable {a b c d : ℝ}

def smoothRamp (c d : ℝ) (j : ℕ) (x : ℝ) :=
  smoothTransition ((x-c)/tol j) * smoothTransition (1-(x-d)/tol j)

lemma smoothRamp_smooth (c d : ℝ) (j : ℕ) : ContDiff ℝ ∞ (smoothRamp c d j) := by
  exact (smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => (x-c)/tol j)
    by fun_prop)).mul (smoothTransition.contDiff.comp
      (show ContDiff ℝ ∞ (fun x : ℝ => 1-(x-d)/tol j) by fun_prop))

lemma smoothRamp_cont (c d : ℝ) (j : ℕ) : Continuous (smoothRamp c d j) :=
  (smoothRamp_smooth c d j).continuous

lemma smoothRamp_bounds (c d : ℝ) (j : ℕ) (x : ℝ) : smoothRamp c d j x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

lemma smoothRamp_left {x : ℝ} (hx : x ≤ c) (d : ℝ) (j : ℕ) : smoothRamp c d j x = 0 := by
  rw [smoothRamp,smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (tol_pos j).le),zero_mul]

lemma smoothRamp_right {x : ℝ} {j : ℕ} (hx : d+tol j ≤ x) (c : ℝ) : smoothRamp c d j x = 0 := by
  have h : 1 ≤ (x-d)/tol j := (le_div_iff₀ (tol_pos j)).mpr (by linarith)
  rw [smoothRamp,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]

lemma smoothRamp_support (ha : a < c) (hb : d < b) :
    ∀ᶠ j in atTop, tsupport (smoothRamp c d j) ⊆ Ioo a b := by
  have ht : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr hb)] with j hj
  refine Subset.trans (closure_minimal ?_ isClosed_Icc)
    (Icc_subset_Ioo ha (show d+tol j < b by linarith))
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (smoothRamp_left h.le _ _)),
    le_of_not_gt (fun h => hx (smoothRamp_right h.le _))⟩

lemma smoothRamp_eventually (c d x : ℝ) :
    ∀ᶠ j in atTop, smoothRamp c d j x = if x ∈ Ioc c d then 1 else 0 := by
  have ht : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases h : x ≤ c
  · exact Eventually.of_forall fun j =>
      (smoothRamp_left h d j).trans (if_neg (fun h' : x ∈ Ioc c d => h'.1.not_ge h)).symm
  by_cases h' : x ≤ d
  · filter_upwards [ht.eventually_lt_const (sub_pos.mpr (not_le.mp h))] with j hj
    have h₁ : 1 ≤ (x-c)/tol j := (le_div_iff₀ (tol_pos j)).mpr (by linarith)
    have h₂ : 1 ≤ 1-(x-d)/tol j := by
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (tol_pos j).le]
    rw [if_pos (show x ∈ Ioc c d from ⟨not_le.mp h,h'⟩),smoothRamp,
      smoothTransition.one_of_one_le h₁,smoothTransition.one_of_one_le h₂,one_mul]
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr (not_le.mp h'))] with j hj
  rw [if_neg (fun he : x ∈ Ioc c d => h' he.2)]
  exact smoothRamp_right (by linarith) _

theorem smoothRamp_integrals (μ : Measure ℝ) {w : ℝ → ℝ} (hw : Integrable w μ) (c d : ℝ) :
    Tendsto (fun j => ∫ x, (smoothRamp c d j x)^2 * w x ∂μ) atTop
      (𝓝 (∫ x in Ioc c d, w x ∂μ)) := by
  rw [← integral_indicator measurableSet_Ioc]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖)
    (fun j => (((smoothRamp_cont c d j).pow 2).aestronglyMeasurable.mul
      hw.aestronglyMeasurable)) hw.norm ?_ ?_
  · intro j
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    have hx := smoothRamp_bounds c d j x
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [smoothRamp_eventually c d x] with j hj
  rw [hj]
  by_cases hx : x ∈ Ioc c d <;> simp [hx]


theorem smooth_mass {a b c d : ℝ} {η : Measure ℝ} {w : ℝ → ℝ}
    (hη : η (Ioo 0 1) < ⊤) (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b) (hb : b < 1)
    (hw : ContinuousOn w (Icc a b))
    (he : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo a b →
      (∫ x in Ioo 0 1, (χ x)^2 ∂η) = ∫ x in a..b, (χ x)^2 * w x) :
    η.real (Ioc c d) = ∫ x in c..d, w x := by
  have hsub : Ioc c d ⊆ Ioo (0:ℝ) 1 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Ioo (ha.trans hac) (hdb.trans hb))
  have hsub' : Ioc c d ⊆ Ioc a b := Ioc_subset_Ioc hac.le hdb.le
  have ht : IsFiniteMeasure (η.restrict (Ioo 0 1)) := ⟨by
    rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter]⟩
  have hl := smoothRamp_integrals (η.restrict (Ioo 0 1)) (integrable_const (1:ℝ)) c d
  have hi : IntegrableOn w (Ioc a b) := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hr := smoothRamp_integrals (volume.restrict (Ioc a b)) hi c d
  simp only [mul_one,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub,
    setIntegral_one_eq_measureReal] at hl
  simp only [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub'] at hr
  rw [intervalIntegral.integral_of_le hcd.le]
  apply tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [smoothRamp_support hac hdb] with j hj
  have h := he _ (smoothRamp_smooth c d j) hj
  rwa [intervalIntegral.integral_of_le (by linarith : a ≤ b)] at h

end Polygon.Capacity.Side
