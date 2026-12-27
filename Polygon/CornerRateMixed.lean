import Polygon.CornerRateTranslate
import Polygon.CornerRateApprox

/-! The mixed-area identity for regular polygons. The only geometric
hypothesis compares the widths of the outer polygon with the unit
side lengths. The area formula includes collapsed sides. -/

noncomputable section
namespace Polygon.CornerRate
open Real MeasureTheory Set Tangential

variable {n : ℕ} {h : ℝ → ℝ} {s a : ℝ} {K : Body} {H : Set Plane}

lemma area_strict (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 < width h i) :
    volume.real (shape n h) = areaForm n h := by
  obtain ⟨q,hq⟩ := strict_point hn hh hw
  have hw' (i : Fin n) : 0 ≤ width (shifted h q) i := by
    rw [shifted_width hn]
    exact (hw i).le
  rw [← volume_shifted n h q,area_positive hn (shifted_periodic hh q) hw' hq,
    areaForm_shifted hn hh]

/-- Actual Lebesgue area of the polygon cut out by equally spaced
support lines, including zero widths by approximation from above. -/
theorem shape_area (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 ≤ width h i) :
    volume.real (shape n h) = areaForm n h := by
  apply tendsto_nhds_unique (volume_limit hn h)
  refine (areaForm_limit hn h).congr (fun k => ?_)
  exact (area_strict hn (enlarge_periodic hh n k)
    (fun i => by rw [enlarge_width hn]; exact add_pos_of_nonneg_of_pos (hw i) (step_pos k))).symm

theorem outer_area_formula (hn : 3 ≤ n) (hc : IsCompact H) (hne : H.Nonempty) :
    volume.real (outer n H) = areaForm n (support H) :=
  shape_area hn (support_periodic H)
    (fun _ => width_nonneg hc hne (turn_mem hn) (turn_mem hn) _)

theorem regular_area_formula (hn : 3 ≤ n) (hK : Regular n K) :
    area K = areaForm n (base n) := by
  rw [area,regular_shape hn hK]
  exact shape_area hn (h:=base n) (fun _ => rfl)
    (fun i => by rw [width_base hn]; norm_num)

/-- The erosion identity for every compact nonempty path range. -/
theorem regular_mixed (hn : 3 ≤ n) (hK : Regular n K)
    (hc : IsCompact H) (hne : H.Nonempty) (hs : 0 ≤ s)
    (hshort : ∀ i : Fin n, s * width (support H) i ≤ 1) :
    volume.real (Erosion.erode K.pts s (convexHull ℝ H)) =
      area K - s * (∑ i : Fin n, support H (normal i)) + s^2 * volume.real (outer n H) := by
  have hh : Function.Periodic (shrink n s H) (2*π) := by
    intro θ
    rw [shrink,shrink,support_periodic H]
  have hw (i : Fin n) : 0 ≤ width (shrink n s H) i := by
    rw [width_shrink hn]
    exact sub_nonneg.mpr (hshort i)
  rw [erosion_shape hn hK hc hne hs,shape_area hn hh hw,mixed_form hn,
    regular_area_formula hn hK,outer_area_formula hn hc hne]

theorem regular_disk_exact (hn : 3 ≤ n) (hK : Regular n K)
    (hc : IsCompact H) (hne : H.Nonempty) {t : ℝ}
    (hfit : Fits (regularCut n) t H) :
    volume.real (Erosion.erode K.pts (sqrt (2*t)) (convexHull ℝ H)) =
      area K - sqrt (2*t) * (∑ i : Fin n, support H (normal i)) +
        (sqrt (2*t))^2 * volume.real (outer n H) := by
  obtain ⟨c,r,hr,hs,h⟩ := hfit
  refine regular_mixed hn hK hc hne (sqrt_nonneg _) (fun i => ?_)
  have hw := support_contacts hc hne hr hs (turn_mem hn) (turn_mem hn) (normal i)
  have hh : regularCut n * (factor (turn n) + factor (turn n)) ≤ 2*(1:ℝ) := by
    have hp := zero_lt_one.trans_le (factor_ge_one (turn n))
    change (1 / factor (turn n)) * _ ≤ _
    field_simp
    norm_num
  exact (hw.shorter hr (sqrt_nonneg _) hh h).le

end Polygon.CornerRate
