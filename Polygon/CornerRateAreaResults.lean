import Polygon.CornerRateSteiner
import Polygon.CornerRateFiniteBundle

/-! Consequences of the constructed area measure, stated directly in
terms of finite sets of points, the Hausdorff perimeter and volume. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion
open scoped Pointwise NNReal ENNReal

/-- A single finite positive measure works for every finite configuration
of test points. No mixed-area law or weak convergence is assumed. -/
theorem finite_max_integral {X : Set Plane} (hX : Figure X) (s : Finset Plane)
    (hs : s.Nonempty) :
    (∫ θ, s.sup' hs (fun x => face θ x) ∂hX.areaMeasure.ν) =
      volume.real (X + convexHull ℝ (↑s : Set Plane)) - volume.real X -
      volume.real (convexHull ℝ (↑s : Set Plane)) := by
  have hh : Figure (convexHull ℝ (↑s : Set Plane)) :=
    ⟨s.finite_toSet.isCompact_convexHull _,convex_convexHull _ _,
      (show (↑s : Set Plane).Nonempty from hs).mono (subset_convexHull _ _)⟩
  simp_rw [← finite_support]
  exact hX.areaMeasure.formula _ hh

theorem measure_perimeter (K : Body) :
    (figure_body K).areaMeasure.ν.real univ =
      (Measure.hausdorffMeasure 1).real (frontier K.pts) :=
  planar_measure.total K

lemma disk_area : volume.real unitDisk = π := by
  rw [unitDisk,Measure.real,EuclideanSpace.volume_closedBall_fin_two,ENNReal.ofReal_one,
    one_pow,one_mul,ENNReal.toReal_ofReal pi_pos.le]

theorem steiner_formula (K : Body) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (K.pts + closedBall (0:Plane) s) =
      area K + s*perimeter K + π*s^2 := by
  have he : s • unitDisk = closedBall (0:Plane) s := by
    unfold unitDisk
    rcases hs.eq_or_lt with h|h
    · rw [← h,closedBall_zero]
      exact Set.zero_smul_set (nonempty_closedBall.mpr zero_le_one)
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ h.ne',mem_closedBall,mem_closedBall,
      dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),
      inv_mul_le_iff₀ h,mul_one]
  rw [← he,steiner K hs,disk_area,mul_comm (s^2)]

theorem isoperimetric (K : Body) : 4*π*area K ≤ perimeter K^2 := by
  have h := planar_inequality (figure_body K) disk_figure
  rw [disk_area,disk_perimeter K] at h
  unfold area
  linarith only [h]

theorem isoperimetric_rigid (K : Body) (h : perimeter K^2 = 4*π*area K) :
    ∃ r > 0, ∃ c : Plane, K.pts = closedBall c r := by
  let B : Body := ⟨unitDisk,disk_figure.compact,disk_figure.convex,
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩⟩
  have he : crossArea K.pts B.pts ^ 2 = 4 * area K * area B := by
    change crossArea K.pts unitDisk ^ 2 = 4 * area K * volume.real unitDisk
    rw [disk_area,disk_perimeter K,h]
    ring
  obtain ⟨r,hr,v,hv⟩ := planar_equality K B he
  refine ⟨r,hr,-v,?_⟩
  ext x
  have hm : v+x ∈ (fun x => v+x) '' K.pts ↔ x ∈ K.pts := by
    constructor
    · rintro ⟨y,hy,he⟩
      exact (add_left_cancel (show v+y = v+x from he)) ▸ hy
    exact fun hx => ⟨x,hx,rfl⟩
  rw [← hm,hv,mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  change r⁻¹ • (v+x) ∈ closedBall (0:Plane) 1 ↔ _
  rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_eq_norm,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one,
    sub_neg_eq_add,add_comm]

end Polygon.CornerRate
