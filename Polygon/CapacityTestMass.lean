import Polygon.CapacityRamp

/-! Recovering exact interval measurements from smooth-chart tests and
a continuous limiting density. Endpoint atoms stay in the identity. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set MeasureTheory Filter
open scoped Topology ENNReal

theorem test_mass {a b c d : ℝ} {η : Measure ℝ} {w : ℝ → ℝ}
    (hη : η (Ioo 0 1) < ⊤) (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b) (hb : b < 1)
    (hw : ContinuousOn w (Icc a b))
    (he : ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a b, χ x = 0) →
      (∫ x in Ioo 0 1, (χ x)^2 ∂η) = ∫ x in a..b, (χ x)^2 * w x) :
    η.real (Ioc c d) = ∫ x in c..d, w x := by
  have hsub : Ioc c d ⊆ Ioo (0:ℝ) 1 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Ioo (ha.trans hac) (hdb.trans hb))
  have hsub' : Ioc c d ⊆ Ioc a b := Ioc_subset_Ioc hac.le hdb.le
  have ht : IsFiniteMeasure (η.restrict (Ioo 0 1)) := ⟨by
    rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter]⟩
  have hl := ramp_integrals (η.restrict (Ioo 0 1)) (integrable_const (1:ℝ)) c d
  have hi : IntegrableOn w (Ioc a b) := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hr := ramp_integrals (volume.restrict (Ioc a b)) hi c d
  simp only [mul_one,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub,
    setIntegral_one_eq_measureReal] at hl
  simp only [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub'] at hr
  rw [intervalIntegral.integral_of_le hcd.le]
  apply tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [ramp_support hac hdb] with j hj
  have h := he _ (ramp_cont c d j) hj
  rwa [intervalIntegral.integral_of_le (by linarith : a ≤ b)] at h

end Polygon.Capacity.Side
