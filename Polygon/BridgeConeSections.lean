import Polygon.BridgeSphere

/-! # Sections of the unit ball cut out by an axial cone -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

def sectionAt (t x : ℝ) : Set Plane := {y | WithLp.toLp 2 (x,y) ∈ cone t}

lemma section_meas (t x : ℝ) : MeasurableSet (sectionAt t x) :=
  ((cone_open t).preimage ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane).symm.continuous.comp
    (continuous_const.prodMk continuous_id))).measurableSet

lemma section_iff {t x : ℝ} (ht : 0 < t) {y : Plane} : y ∈ sectionAt t x ↔
    0 < x ∧ ‖y‖^2 < 1-x^2 ∧ ‖y‖^2 < (x/t)^2-x^2 := by
  let z : Space := WithLp.toLp 2 (x,y)
  have hs : ‖z‖^2 = x^2 + ‖y‖^2 := axis_square z
  change ‖z‖ < 1 ∧ t*‖z‖ < x ↔ _
  rw [mul_comm,← lt_div_iff₀ ht]
  constructor
  · rintro ⟨hz,hx⟩
    have hxp := (div_pos_iff_of_pos_right ht).mp ((norm_nonneg _).trans_lt hx)
    exact ⟨hxp,by nlinarith [norm_nonneg z],
      by nlinarith [pow_lt_pow_left₀ hx (norm_nonneg z) (by decide : 2 ≠ 0)]⟩
  · rintro ⟨hx,h₁,h₂⟩
    constructor
    · nlinarith
    · nlinarith [div_pos hx ht]

lemma section_empty {t x : ℝ} (ht : 0 < t) (hx : x ∉ Ioc (0:ℝ) 1) : sectionAt t x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hp,hb,_⟩ := (section_iff ht).mp hy
  exact hx ⟨hp,by nlinarith [sq_nonneg ‖y‖]⟩

lemma section_disk {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioc (0:ℝ) 1) (ht' : t ≤ 1) :
    volume.real (sectionAt t x) = π * (min ((x/t)^2) 1 - x^2) := by
  let d := min ((x/t)^2) 1 - x^2
  have hd : 0 ≤ d := by
    have hv : x ≤ x/t := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hx.1.le ht')
    exact sub_nonneg.mpr (le_min (pow_le_pow_left₀ hx.1.le hv 2) (by nlinarith [hx.1,hx.2]))
  have he : sectionAt t x = ball 0 (√d) := by
    ext y
    rw [section_iff ht,mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _)]
    simp only [d,lt_sub_iff_add_lt,lt_min_iff,hx.1,true_and,and_comm]
  rw [he,Measure.real_def,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (sqrt_nonneg _),sq_sqrt hd,
    ENNReal.toReal_ofReal pi_pos.le,mul_comm]

lemma cone_sections (t : ℝ) :
    volume.real (cone t) = ∫ x : ℝ, volume.real (sectionAt t x) := by
  let U := WithLp.toLp 2 ⁻¹' cone t
  have h := WithLp.volume_preserving_toLp ℝ Plane
  have hm : MeasurableSet U := h.measurable (cone_open t).measurableSet
  have hμ : volume U ≠ ⊤ := by
    rw [show volume U = volume (cone t) from
      h.measure_preimage (cone_open t).measurableSet.nullMeasurableSet]
    exact (measure_mono (show cone t ⊆ ball 0 1 from fun _ hz =>
      mem_ball_zero_iff.mpr hz.1)).trans_lt measure_ball_lt_top |>.ne
  rw [← h.measureReal_preimage (cone_open t).measurableSet.nullMeasurableSet,
    ← integral_indicator_one hm,Measure.volume_eq_prod,
    integral_prod _ (integrable_indicator_iff hm |>.mpr (integrableOn_const hμ))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_indicator_one (section_meas t x)]
  rfl

end Polygon.Hinge.Tent.FourBridge.Spherical
