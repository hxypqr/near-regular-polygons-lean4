import Polygon.OrbitHexWavePatchVertices

/-! In a common positive radius around every point of every sufficiently
small deformation, at most two adjacent edge equations are needed. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor Selection Set Filter Topology Metric
open scoped Classical

variable {R : Body} {v : Fin 6 → Plane} {r : ℝ}

def Separated (v : Fin 6 → Plane) (r : ℝ) : Prop :=
  ∀ z w : Plane, ‖z‖ < r → ‖w‖ < r → ∀ i j k : Fin 6, disjointEdges i j →
    line v i (v k + z) + line v j (v k + w) < 2

theorem separated_uniform : ∃ r : ℝ, 0 < r ∧
    ∀ᶠ p in 𝓝 (0 : space 6), Separated (displaced p) r := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp vertex_shift
  refine ⟨r,hr,?_⟩
  filter_upwards [ball_mem_nhds (0 : space 6) hr] with p hp z w hz hw
  apply he (p,z,w)
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  exact ⟨mem_ball.mp hp,by simpa using hz,by simpa using hw⟩

theorem Separated.hull (h : Separated v r) {x : Plane} (hx : x ∈ convexHull ℝ (range v))
    {i j : Fin 6} (hd : disjointEdges i j) {y z : Plane}
    (hy : dist y x < r) (hz : dist z x < r) :
    line v i y + line v j z < 2 := by
  let L := line v i + line v j
  let u := y-x
  let w := z-x
  let a := 2 - line v i u - line v j w
  have he : range v ⊆ {p | L p < a} := by
    rintro _ ⟨k,rfl⟩
    have ht := h u w (by rwa [dist_eq_norm] at hy) (by rwa [dist_eq_norm] at hz) i j k hd
    rw [map_add,map_add] at ht
    change line v i (v k) + line v j (v k) < 2 - line v i u - line v j w
    linarith
  have ht := convexHull_min he (convex_halfSpace_lt L.isLinear a) hx
  change line v i x + line v j x < 2 - line v i (y-x) - line v j (z-x) at ht
  rw [map_sub,map_sub] at ht
  linarith

theorem Separated.pair (h : Separated v r) (hv : OrientedHull v)
    {x : Plane} (hx : x ∈ convexHull ℝ (range v)) :
    ∃ i : Fin 6, ∀ y : Plane, dist y x < r →
      (y ∈ convexHull ℝ (range v) ↔ line v i y ≤ 1 ∧ line v (i+1) y ≤ 1) := by
  let A := fun i => ∃ y, dist y x < r ∧ 1 ≤ line v i y
  obtain ⟨i,hi⟩ := active_pair A (by
    rintro i j hd ⟨y,hy,hi⟩ ⟨z,hz,hj⟩
    linarith [h.hull hx hd hy hz])
  refine ⟨i,fun y hy => ?_⟩
  rw [hv.hull_iff]
  refine ⟨fun hy => ⟨hy i,hy (i+1)⟩,fun hh j => ?_⟩
  by_contra! hh'
  rcases hi j ⟨y,hy,hh'.le⟩ with rfl | rfl
  · exact hh'.not_ge hh.1
  · exact hh'.not_ge hh.2

end Polygon.Hexagon.Packet.Spectral.Charts
