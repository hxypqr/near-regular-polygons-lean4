import Polygon.PolygonCount
import Polygon.CornerRateSteiner
import Polygon.CornerRateKernelTheorem
import Polygon.CornerRateIntrinsic

/-! # Spectral determination of the regular polygon among finite hulls

Only the first two heat coefficients enter the spectral argument.
The bound on the number of supporting directions supplies the remaining
inequality in the mixed-area argument. -/
noncomputable section
namespace Polygon
open Set Real MeasureTheory Filter Topology CornerRate Erosion
attribute [local instance] CornerRate.Construction.realSpace CornerRate.Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} {K R : Body}

theorem slope_limit (K : Body) :
    Tendsto (slope K) (𝓝[>] 0) (𝓝 (sqrt (π/8)*perimeter K)) := by
  obtain ⟨D⟩ := planar_measure.planar.fans K
  let B := Construction.standardMotion CornerRate.Kernel.heat_diagonal
  have hc : ∀ ω, IsCompact ((Construction.standardLaw CornerRate.Kernel.heat_diagonal).path ω) := by
    intro ω
    rw [B.bridge]
    exact isCompact_range (pin (B.W ω)).continuous
  exact (D.data.bounds hc (Construction.standardProjection CornerRate.Kernel.heat_diagonal)).linear

theorem scaled_limit (K : Body) : Tendsto (scaled K) (𝓝[>] 0) (𝓝 (area K)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (ht.mul (slope_limit K)).const_sub (area K)
  rw [zero_mul,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  rw [slope,mul_div_cancel₀ _ hs'.ne',sub_sub_cancel]

theorem isospectral_area_perimeter (he : eigen K = eigen R) :
    area K = area R ∧ perimeter K = perimeter R := by
  have hs : scaled K = scaled R := by
    funext s
    simp only [scaled, U, heat, he]
  have ha : area K = area R :=
    tendsto_nhds_unique (scaled_limit K) (by rw [hs]; exact scaled_limit R)
  have hl : slope K = slope R := by unfold slope; rw [ha, hs]
  have hp : perimeter K = perimeter R := by
    have h := slope_limit K
    rw [hl] at h
    exact mul_left_cancel₀ (by positivity : Real.sqrt (π/8) ≠ 0)
      (tendsto_nhds_unique h (slope_limit R))
  exact ⟨ha,hp⟩

theorem regular_hull_rigidity (hn : 3 ≤ n) (hR : Regular n R)
    {V : Finset Plane} (hV : V.card ≤ n) (hh : convexHull ℝ (↑V : Set Plane) = K.pts)
    (ha : area K = area R) (hp : perimeter K = perimeter R) : Congruent K R := by
  obtain ⟨D⟩ := planar_measure.planar.fans K
  refine Polytope.regular_of_count hn hR ha hp (D.data.normals planar_equality) ?_
  intro k
  exact (Polytope.fan_card (D.F.order k) hh D.recorded
    (fun i => ⟨_,D.starts k i,sub_add_cancel _ _⟩)).trans hV

theorem regular_hull_unique (hn : 3 ≤ n) (hR : Regular n R)
    {V : Finset Plane} (hV : V.card ≤ n) (hh : convexHull ℝ (↑V : Set Plane) = K.pts)
    (he : eigen K = eigen R) : Congruent K R :=
  regular_hull_rigidity hn hR hV hh (isospectral_area_perimeter he).1
    (isospectral_area_perimeter he).2

end Polygon
