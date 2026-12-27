import Polygon.OrbitHexWavePatchSides
import Polygon.OrbitHexWavePatchChain

/-! A single uniform radius works for all centers and all small
deformations. The comparison body uses only the two adjacent side
equations and an artificial circular boundary outside the wave. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor Set Filter Topology Metric

def corner (v : Fin 6 → Plane) (i : Fin 6) (c : Plane) (R : ℝ) : Set Plane :=
  closedBall c R ∩ ({y | line v i y ≤ 1} ∩ {y | line v (i+1) y ≤ 1})

theorem corner_compact (v : Fin 6 → Plane) (i : Fin 6) (c : Plane) (R : ℝ) :
    IsCompact (corner v i c R) :=
  (isCompact_closedBall c R).inter_right
    ((isClosed_le (line v i).continuous_of_finiteDimensional continuous_const).inter
      (isClosed_le (line v (i+1)).continuous_of_finiteDimensional continuous_const))

theorem corner_convex (v : Fin 6 → Plane) (i : Fin 6) (c : Plane) (R : ℝ) :
    Convex ℝ (corner v i c R) :=
  (convex_closedBall c R).inter ((convex_halfSpace_le (line v i).isLinear 1).inter
    (convex_halfSpace_le (line v (i+1)).isLinear 1))

def Corners (K : Body) (v : Fin 6 → Plane) (R : ℝ) : Prop :=
  ∀ c ∈ K.pts, ∃ (Q : Body) (i : Fin 6), Q.pts = corner v i c R ∧ Agreement K Q c R

theorem corner_exists {v : Fin 6 → Plane} {R : ℝ} {K : Body}
    (hr : 0 < R) (h : Separated v R) (hv : OrientedHull v)
    (he : K.pts = convexHull ℝ (range v)) : Corners K v R := by
  intro c hc
  obtain ⟨i,hi⟩ := h.pair hv (show c ∈ convexHull ℝ (range v) by rwa [← he])
  have hx (y : Plane) (hy : dist y c < R) : y ∈ K.pts ↔ y ∈ corner v i c R := by
    rw [he,hi y hy]
    exact ⟨fun hy' => ⟨mem_closedBall.mpr hy.le,hy'⟩,fun hy' => hy'.2⟩
  have hcl : c ∈ closure (interior K.pts) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
    exact subset_closure hc
  obtain ⟨p,hp,hd⟩ := Metric.mem_closure_iff.mp hcl R hr
  rw [dist_comm] at hd
  have h₀ : p ∈ interior (corner v i c R) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds hp,isOpen_ball.mem_nhds (mem_ball.mpr hd)]
      with y hy hy' using (hx y (mem_ball.mp hy')).mp (interior_subset hy)
  let Q : Body := ⟨corner v i c R,corner_compact ..,corner_convex ..,p,h₀⟩
  exact ⟨Q,i,rfl,Agreement.of_points hx⟩

theorem corners {R : Body} (hn : 3 ≤ 6) (hR : Regular 6 R) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : space 6),
      Corners (body hn hR p) (displaced p) r := by
  obtain ⟨r,hr,hp⟩ := separated_uniform
  refine ⟨r,hr,?_⟩
  filter_upwards [hp,oriented_hulls hn,body_actual hn hR] with p h ho hb using
    corner_exists hr h ho hb

end Polygon.Hexagon.Packet.Spectral.Charts
