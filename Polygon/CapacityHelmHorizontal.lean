import Polygon.CapacityHelmLift
import Polygon.CapacityHelmScale

/-! Slicing the three dimensional test at a fixed height gives a
compactly supported radial test for the two dimensional equation. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open Real MeasureTheory Filter Topology Metric Set

variable {r Λ : ℝ} {x : Plane} {f : Plane → ℝ} {U : Set Plane}

lemma slice_eq (hr : 0 < r) (x : Plane) {s : ℝ} (hs : |s| < r) (y : Plane) :
    a r (y-x,s) = arg x (√(r^2-s^2)) (1/r^2) y := by
  have hl : s^2 < r^2 := by nlinarith [sq_abs s,pow_lt_pow_left₀ hs (abs_nonneg s) (by decide : 2 ≠ 0)]
  rw [arg,sq_sqrt (sub_nonneg.mpr hl.le),a,d]
  field_simp
  ring

lemma horiz_integral (he : Equation U f Λ) (hr : 0 < r) (hb : closedBall x r ⊆ U) (s : ℝ) :
    (∫ y, f (y+x) * horiz r (y,s)) = -Λ * ∫ y, f (y+x) * bump r (y,s) := by
  by_cases hs : |s| < r
  · let R := √(r^2-s^2)
    have hR : 0 < R := sqrt_pos.mpr (by nlinarith [sq_abs s,pow_lt_pow_left₀ hs (abs_nonneg s) (by decide : 2 ≠ 0)])
    have hR' : R ≤ r := (sqrt_le_iff.mpr ⟨hr.le,sub_le_self _ (sq_nonneg s)⟩)
    have ht (y : Plane) : bump r (y,s) = radial x R (1/r^2) (y+x) := by
      simp only [bump,radial,R,Function.comp_apply,← slice_eq hr x hs,add_sub_cancel_right]
    have hu (y : Plane) : horiz r (y,s) = lap (radial x R (1/r^2)) (y+x) := by
      simp only [lap_radial,horiz,R,← slice_eq hr x hs,add_sub_cancel_right]
      rfl
    simp_rw [ht,hu]
    rw [integral_add_right_eq_self (fun y => f y * lap (radial x R (1/r^2)) y) x,
      integral_add_right_eq_self (fun y => f y * radial x R (1/r^2) y) x]
    exact he _ (radial_smooth x hR (by positivity))
      ((radial_support x hR (by positivity)).trans ((closedBall_subset_closedBall hR').trans hb))
  have hp (y : Plane) : r ≤ ‖(y,s)‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact (not_lt.mp hs).trans (le_max_right _ _)
  have hz (y : Plane) : horiz r (y,s) = 0 := by
    simp [horiz,(outside hr (hp y)).2.1,(outside hr (hp y)).2.2]
  have hz' (y : Plane) : bump r (y,s) = 0 := (outside hr (hp y)).1
  simp [hz,hz']

end Polygon.Strict.Helm.Lift
