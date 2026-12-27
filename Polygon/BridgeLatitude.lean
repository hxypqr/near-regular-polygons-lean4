import Polygon.BridgeSurfaceArea
import Polygon.BridgeCapArea

/-! # The axial marginal of spherical area -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

lemma closed_area {t : ℝ} (ht : 0 < t) (h : t ≤ 1) :
    surface.real {u : Unit | t ≤ latitude u} = 2*π*(1-t) := by
  refine le_antisymm ?_ ((cap_area ht h).symm.le.trans
    (measureReal_mono (fun u hx => (show t < latitude u from hx).le)))
  have hc : Tendsto (fun r : ℝ => 2*π*(1-r)) (𝓝[<] t) (𝓝 (2*π*(1-t))) :=
    (show Continuous (fun r : ℝ => 2*π*(1-r)) by fun_prop).continuousWithinAt
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
    with r (hr : r < t) (hr' : 0 < r)
  rw [← cap_area hr' (hr.le.trans h)]
  exact measureReal_mono fun _ hx => hr.trans_le hx

lemma latitude_cdf {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    surface.real {u : Unit | latitude u ≤ t} = 2*π*(t+1) := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [← neg_neg t,reflect_latitude,closed_area (neg_pos.mpr h) (by linarith [ht.1])]
    ring
  · have hc : Tendsto (fun r : ℝ => 2*π*(1-r)) (𝓝[>] 0) (𝓝 (2*π*(1-0))) :=
      (show Continuous (fun r : ℝ => 2*π*(1-r)) by fun_prop).continuousWithinAt
    have hlo : 2*π*(1-0) ≤ surface.real {u : Unit | 0 ≤ latitude u} := by
      apply le_of_tendsto hc
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds zero_lt_one)] with r (hr : 0 < r) (hr' : r < 1)
      rw [← cap_area hr hr'.le]
      exact measureReal_mono fun _ hx => hr.le.trans (le_of_lt hx)
    have hu : 2*π*(1-0) ≤ surface.real {u : Unit | 0 < latitude u} := by
      apply le_of_tendsto hc
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds zero_lt_one)] with r (hr : 0 < r) (hr' : r < 1)
      rw [← cap_area hr hr'.le]
      exact measureReal_mono fun _ hx => hr.trans hx
    have he := reflect_latitude 0
    rw [neg_zero] at he
    linarith [complements 0]
  · rw [complements,cap_area h ht.2]
    ring

def band : Measure ℝ := ENNReal.ofReal (2*π) • volume.restrict (Icc (-1:ℝ) 1)

instance band_finite : IsFiniteMeasure band := by
  constructor
  rw [band,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma band_Iic {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    band.real (Iic t) = 2*π*(t+1) := by
  have he : Iic t ∩ Icc (-1:ℝ) 1 = Icc (-1:ℝ) t := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  rw [Measure.real_def,band,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iic,
    he,Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1),sub_neg_eq_add]

theorem latitude_law : MeasurePreserving latitude surface band := by
  refine ⟨latitude_cont.measurable,Measure.ext_of_Iic _ _ fun t => ?_⟩
  rw [Measure.map_apply latitude_cont.measurable measurableSet_Iic]
  by_cases hl : -1 ≤ t
  · let r := min t 1
    have hr : r ∈ Icc (-1:ℝ) 1 := ⟨le_min hl (by norm_num),min_le_right _ _⟩
    have he : latitude ⁻¹' Iic t = {u : Unit | latitude u ≤ r} := by
      ext u
      simp [r,(latitude_mem u).2]
    have hb : band (Iic t) = band (Iic r) := by
      simp only [band,Measure.smul_apply,Measure.restrict_apply measurableSet_Iic]
      congr 2
      ext x
      simp [r]
      tauto
    rw [he,hb]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (latitude_cdf hr).trans (band_Iic hr).symm
  · have he : latitude ⁻¹' Iic t = ∅ :=
      eq_empty_of_forall_notMem fun u hu => hl ((latitude_mem u).1.trans hu)
    have hb : Iic t ∩ Icc (-1:ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => hl (hx.2.1.trans hx.1)
    simp [he,band,Measure.restrict_apply measurableSet_Iic,hb]

end Polygon.Hinge.Tent.FourBridge.Spherical
