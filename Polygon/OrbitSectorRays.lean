import Polygon.OrbitSectorControl

/-! # Vanishing of the separated modes on both walls -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Tangential Construction

variable {δ ν β t : ℝ} {x : Plane}

lemma point_azimuth {a v : ℝ} (ha : a ∈ Icc (0:ℝ) π) (hv : 0 < v) :
    azimuth (point a v) = a := by
  have he : ‖point a v‖ = sqrt v :=
    (sqrt_sq (norm_nonneg _)).symm.trans (congrArg sqrt (point_norm _ hv.le))
  rw [azimuth,he,point,xy_one,neg_neg,mul_div_cancel_left₀ _ (sqrt_pos_of_pos hv).ne',
    arccos_cos ha.1 ha.2]

lemma boundary_ray (hd : δ ∈ Ioo 0 π) (hx : x ∈ frontier (cone δ)) (hne : x ≠ 0) :
    azimuth x = 0 ∨ azimuth x = π-δ := by
  have ht : closure (cone δ) ⊆ {z | face 0 z ≤ 0} ∩ {z | face δ z ≤ 0} :=
    closure_minimal (fun z hz => ⟨le_of_lt (show face 0 z < 0 from hz.1),le_of_lt (show face δ z < 0 from hz.2)⟩)
      ((isClosed_le (face 0).continuous_of_finiteDimensional continuous_const).inter
        (isClosed_le (face δ).continuous_of_finiteDimensional continuous_const))
  have h₀ : face 0 x ≤ 0 := (ht hx.1).1
  have hδ : face δ x ≤ 0 := (ht hx.1).2
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  by_cases h : face 0 x = 0
  · have hb : face δ x < 0 :=
      hδ.lt_of_ne fun he => hne (wall_separate hd (by rw [h,map_zero]) (by rw [he,map_zero]))
    let r := -face δ x/sin δ
    have hr : 0 < r := div_pos (neg_pos.mpr hb) hs
    have he : x = point 0 (r^2) := by
      apply wall_separate hd
      · simp [face_point,h]
      rw [face_point,sqrt_sq hr.le,add_zero,show r = -face δ x/sin δ from rfl,
        div_mul_cancel₀ _ hs.ne',neg_neg]
    left
    rw [he,point_azimuth (left_mem_Icc.mpr pi_pos.le) (sq_pos_of_pos hr)]
  have hp := h₀.lt_of_ne h
  have hb : face δ x = 0 :=
    hδ.eq_or_lt.resolve_right fun hz => hx.2 ((cone_open δ).interior_eq.symm ▸
      (show x ∈ cone δ from ⟨hp,hz⟩))
  let r := -face 0 x/sin δ
  have hr : 0 < r := div_pos (neg_pos.mpr hp) hs
  have he : x = point (π-δ) (r^2) := by
    apply wall_separate hd
    · rw [face_point,sqrt_sq hr.le,zero_add,sin_pi_sub,show r = -face 0 x/sin δ from rfl,
        div_mul_cancel₀ _ hs.ne',neg_neg]
    rw [hb,face_point,add_sub_cancel,sin_pi,mul_zero,neg_zero]
  right
  rw [he,point_azimuth ⟨sub_nonneg.mpr hd.2.le,sub_le_self _ hd.1.le⟩ (sq_pos_of_pos hr)]

lemma pulse_wall (hd : δ ∈ Ioo 0 π) (n : ℕ) (hx : x ∈ frontier (cone δ)) :
    pulse (Angle.order (Angles.ratio δ) n) β t x = 0 := by
  by_cases he : x = 0
  · have hp := Angle.order_one (Angle.ratio_one hd) n
    simp [pulse,he,zero_rpow (by linarith : Angle.order (Angles.ratio δ) n ≠ 0)]
  rcases boundary_ray hd hx he with h|h
  · simp [pulse,h]
  rw [pulse,h,order_mul hd,Real.sin_nat_mul_pi]
  simp

end CornerRate.Sector
end Polygon
