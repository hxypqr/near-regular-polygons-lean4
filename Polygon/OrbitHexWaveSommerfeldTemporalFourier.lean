import Polygon.OrbitHexWaveSommerfeldTemporalExchange

/-! The Fourier transform of the time-restricted retarded density is
smooth, even at the exceptional angular sheets. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate
open CornerRate.Angle.Sommerfeld
open scoped ContDiff FourierTransform

variable (W : Slab) {δ : ℝ} (x y : Plane)

def material (δ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Ioc W.lo W.hi).indicator (fun u => f u * (Sector.retardedPair δ x y u:ℂ))

lemma material_integrable (hd : δ ∈ Ioo 0 π) {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable (material W x y δ f) := by
  have hp (u) (hu : u ∈ Icc W.lo W.hi) : 0 < testing 1 u := by
    have hu' := W.pos.trans_le hu.1
    unfold testing; positivity
  have hC : Continuous (testing 1) := by unfold testing; fun_prop
  have hc : ContinuousOn (fun u => ‖f u‖ / testing 1 u) (Icc W.lo W.hi) :=
    hf.norm.continuousOn.div hC.continuousOn (fun u hu => (hp u hu).ne')
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi := (Sector.Test.integrable hd x y).mono_set (show Ioc W.lo W.hi ⊆ Ioi (0:ℝ)
    from fun _ hu => W.pos.trans hu.1)
  unfold material
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  refine (hi.abs.const_mul M).mono' (hf.measurable.mul
    (Complex.continuous_ofReal.measurable.comp
      (Sector.retarded_pair_meas hd measurable_const measurable_const measurable_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc W.lo W.hi) from measurableSet_Ioc)]
    with u hu
  have hU := Ioc_subset_Icc_self hu
  have hb := (div_le_iff₀ (hp u hU)).mp ((le_abs_self _).trans (hM u hU))
  change ‖f u * (Sector.retardedPair δ x y u:ℂ)‖ ≤ M * |testing 1 u * Sector.retardedPair δ x y u|
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (hp u hU),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

lemma material_smooth (hd : δ ∈ Ioo 0 π) {f : ℝ → ℂ} (hf : Continuous f) :
    ContDiff ℝ ∞ (𝓕 (material W x y δ f)) := by
  apply Real.contDiff_fourier
  intro n _
  have h := (material_integrable W x y hd (f:=fun v : ℝ => v^n • f v) (by fun_prop)).norm
  refine h.congr (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Ioc W.lo W.hi
  · simp only [material,indicator_of_mem hu,norm_mul,norm_smul,norm_pow,mul_assoc]
  simp [material,hu]

lemma material_eq (f : ℝ → ℂ) (δ : ℝ) (b t : ℝ) :
    (𝓕 (material W x y δ f)) (-b/(2*π)) * phase (-b*t) =
      ∫ u in Ioc W.lo W.hi, phase (b*(u-t)) * (f u * (Sector.retardedPair δ x y u:ℂ)) := by
  rw [Real.fourier_eq',← integral_mul_const,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ Ioc W.lo W.hi
  · rw [smul_eq_mul,Real.inner_apply,material,indicator_of_mem hu,indicator_of_mem hu]
    rw [show b*(u-t) = -2*π*(u*(-b/(2*π))) + -b*t by field_simp; ring,
      phase_add,mul_right_comm]
    rfl
  simp [material,hu]

end Polygon.Hexagon.Packet.Spectral.Temporal
