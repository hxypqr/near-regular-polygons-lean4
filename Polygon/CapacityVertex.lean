import Polygon.Basic

/-! The Hausdorff distance from a polygon to an inscribed body is attained
at a vertex. The open ball about that vertex of this radius is removed. -/
noncomputable section
namespace Polygon.Capacity
open Metric Real
open scoped Pointwise

theorem removed_ball {n : ℕ} {K Q : Body} (hq : NGon n Q) (h : K.pts ⊆ Q.pts) :
    ∃ v ∈ Q.pts.extremePoints ℝ, infDist v K.pts = hausdorffDist K.pts Q.pts ∧
      Disjoint (ball v (hausdorffDist K.pts Q.pts)) K.pts := by
  obtain ⟨v,hv,hm⟩ := hq.1.isCompact.exists_isMaxOn
    (Q.compact.extremePoints_nonempty Q.nonempty) (continuous_infDist_pt K.pts).continuousOn
  let r := infDist v K.pts
  have he : Q.pts.extremePoints ℝ ⊆ K.pts + closedBall (0 : Plane) r := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := K.compact.exists_infDist_eq_dist K.nonempty x
    refine ⟨y,hy,x-y,?_,add_sub_cancel _ _⟩
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm,← hxy]
    exact hm hx
  have hc : Q.pts ⊆ K.pts + closedBall (0 : Plane) r := by
    rw [← closure_convexHull_extremePoints Q.compact Q.convex]
    exact closure_minimal (convexHull_min he (K.convex.add (convex_closedBall _ _)))
      (K.compact.add (isCompact_closedBall _ _)).isClosed
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded Q.nonempty K.nonempty
    Q.compact.isBounded K.compact.isBounded
  have hh : r = hausdorffDist K.pts Q.pts := by
    rw [hausdorffDist_comm]
    refine le_antisymm (infDist_le_hausdorffDist_of_mem (extremePoints_subset hv) hf)
      (hausdorffDist_le_of_mem_dist infDist_nonneg ?_ ?_)
    · intro x hx
      obtain ⟨y,hy,z,hz,rfl⟩ := hc hx
      exact ⟨y,hy,by simpa [mem_closedBall] using hz⟩
    · intro x hx
      exact ⟨x,h hx,by rw [dist_self]; exact infDist_nonneg⟩
  refine ⟨v,hv,hh,Set.disjoint_left.mpr ?_⟩
  intro x hx hk
  rw [mem_ball,dist_comm,← hh] at hx
  exact hx.not_ge (infDist_le_dist_of_mem hk)

/-- Integrating the sector lower bound with its polar area factor. -/
theorem sector_integral {r ν p : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hν : 0 < ν) (hp : 2*ν ≤ p) :
    r^p ≤ p * ∫ s in (0:ℝ)..r, s ^ (2*ν-1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < 2*ν-1)),
    sub_add_cancel,Real.zero_rpow (by positivity : 2*ν ≠ 0),sub_zero]
  refine (rpow_le_rpow_of_exponent_ge hr hr' hp).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

end Polygon.Capacity
