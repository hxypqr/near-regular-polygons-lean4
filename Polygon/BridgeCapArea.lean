import Polygon.BridgeConeSections

/-! # Surface area of the caps above a positive latitude -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

def slice (t x : ℝ) := π * (min ((x/t)^2) 1 - x^2)

lemma slice_cont (t : ℝ) : Continuous (slice t) := by unfold slice; fun_prop

lemma cone_integral {t : ℝ} (ht : 0 < t) (h : t ≤ 1) :
    volume.real (cone t) = ∫ x in (0:ℝ)..1, slice t x := by
  rw [cone_sections,intervalIntegral.integral_of_le zero_le_one,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioc (0:ℝ) 1
  · simpa only [indicator_of_mem hx,slice] using section_disk ht hx h
  · simp [section_empty ht hx,hx]

lemma lower_integral {t : ℝ} (ht : 0 < t) :
    (∫ x in (0:ℝ)..t, slice t x) = π * (1/t^2-1) * (t^3/3) := by
  have h : (∫ x in (0:ℝ)..t, slice t x) =
      ∫ x in (0:ℝ)..t, π * (1/t^2-1) * x^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.le] at hx
    have hu := (div_le_one ht).mpr hx.2
    have hv := div_nonneg hx.1 ht.le
    rw [slice,min_eq_left (by nlinarith : (x/t)^2 ≤ 1),div_pow]
    ring
  rw [h,intervalIntegral.integral_const_mul,integral_pow]
  norm_num

lemma upper_integral {t : ℝ} (ht : 0 < t) (h : t ≤ 1) :
    (∫ x in t..1, slice t x) = π * (1-t - (1-t^3)/3) := by
  have he : (∫ x in t..1, slice t x) = ∫ x in t..1, π * (1 - x^2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h] at hx
    have hu := (one_le_div ht).mpr hx.1
    rw [slice,min_eq_right (by nlinarith : 1 ≤ (x/t)^2)]
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (f := fun _ => (1:ℝ)) (g := fun x => x^2) intervalIntegrable_const
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable t 1),
    intervalIntegral.integral_const,integral_pow]
  norm_num

lemma cap_area {t : ℝ} (ht : 0 < t) (h : t ≤ 1) :
    surface.real {u : Unit | t < latitude u} = 2*π*(1-t) := by
  have hc (a b : ℝ) : IntervalIntegrable (slice t) volume a b :=
    (slice_cont t).intervalIntegrable _ _
  rw [cap_measure,cone_integral ht h,
    ← intervalIntegral.integral_add_adjacent_intervals (hc 0 t) (hc t 1),
    lower_integral ht,upper_integral ht h]
  field_simp
  ring

end Polygon.Hinge.Tent.FourBridge.Spherical
