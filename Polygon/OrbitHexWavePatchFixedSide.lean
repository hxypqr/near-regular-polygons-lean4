import Polygon.OrbitHexWavePatchWedge

/-! Fixed centers and side labels persist under a small deformation.
Compactness is used only for a closed subball strictly inside the
radius of separation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor Set Filter Topology Metric Selection

lemma line_point_cont (i : Fin 6) (x : Plane) :
    ContinuousAt (fun a : space 6 × Plane => line (displaced a.1) i a.2) (0,x) := by
  simp only [line,LinearMap.coe_mk,AddHom.coe_mk]
  refine ContinuousAt.div ?_ ?_ ?_
  · unfold wedge displaced
    fun_prop
  · unfold wedge displaced
    fun_prop
  · exact ((oriented (show 3 ≤ 6 by decide)).self_of_nhds i).ne'

lemma interior_persists {R : Body} (hn : 3 ≤ 6) (hR : Regular 6 R) {c : Plane}
    (hc : c ∈ interior (body hn hR 0).pts) :
    ∀ᶠ p in 𝓝 (0 : space 6), c ∈ interior (body hn hR p).pts := by
  have h₀ := (oriented_hulls hn).self_of_nhds
  rw [show (body hn hR 0).pts = convexHull ℝ (range (displaced 0)) from
    (body_actual hn hR).self_of_nhds,h₀.interior_iff] at hc
  have he : ∀ᶠ p in 𝓝 (0 : space 6), ∀ i, line (displaced p) i c < 1 := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun p : space 6 => (p,c)) (𝓝 0) (𝓝 (0,c)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ht.eventually ((line_point_cont i c).eventually (gt_mem_nhds (hc i)))
  filter_upwards [he,body_actual hn hR,oriented_hulls hn] with p hp hb ho
  rw [show (body hn hR p).pts = convexHull ℝ (range (displaced p)) from hb,ho.interior_iff]
  exact hp

theorem fixed_side {R : Body} (hn : 3 ≤ 6) (hR : Regular 6 R) {c : Plane}
    (hc : c ∈ interior (body hn hR 0).pts) {r d : ℝ} (hr : 0 < r) (hd : r < d)
    (hs : Separated (displaced (0 : space 6)) d) :
    ∃ i : Fin 6, ∀ᶠ p in 𝓝 (0 : space 6), ∃ Q : Body,
      Q.pts = corner (displaced p) i c r ∧ Agreement (body hn hR p) Q c r := by
  let A := fun i : Fin 6 => ∃ y, dist y c < d ∧ 1 ≤ line (displaced 0) i y
  have hx := interior_subset hc
  rw [(body_actual hn hR).self_of_nhds] at hx
  obtain ⟨i,hi⟩ := active_pair A (by
    rintro i j he ⟨y,hy,hi⟩ ⟨z,hz,hj⟩
    linarith [hs.hull hx he hy hz])
  have he : ∀ᶠ p in 𝓝 (0 : space 6), ∀ j : Fin 6, j ≠ i → j ≠ i+1 →
      ∀ y ∈ closedBall c r, line (displaced p) j y < 1 := by
    refine eventually_all.mpr fun j => ?_
    by_cases ha : j = i ∨ j = i+1
    · exact Eventually.of_forall fun _ h₁ h₂ => (ha.elim h₁ h₂).elim
    have ht : ∀ᶠ p in 𝓝 (0 : space 6), ∀ y ∈ closedBall c r, line (displaced p) j y < 1 := by
      apply (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      intro y hy
      have h₁ : line (displaced 0) j y < 1 :=
        lt_of_not_ge fun hz => ha (hi j ⟨y,(mem_closedBall.mp hy).trans_lt hd,hz⟩)
      exact (line_point_cont j y).eventually (gt_mem_nhds h₁)
    exact ht.mono fun _ h _ _ => h
  refine ⟨i,?_⟩
  filter_upwards [he,interior_persists hn hR hc,body_actual hn hR,oriented_hulls hn]
    with p hp hm hb ho
  have h (y : Plane) (hy : dist y c < r) :
      y ∈ (body hn hR p).pts ↔ y ∈ corner (displaced p) i c r := by
    rw [show (body hn hR p).pts = convexHull ℝ (range (displaced p)) from hb,ho.hull_iff]
    refine ⟨fun h => ⟨mem_closedBall.mpr hy.le,h i,h (i+1)⟩,fun h j => ?_⟩
    by_cases h₁ : j = i
    · rw [h₁];exact h.2.1
    by_cases h₂ : j = i+1
    · rw [h₂];exact h.2.2
    exact (hp j h₁ h₂ y h.1).le
  have hi' : c ∈ interior (corner (displaced p) i c r) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds hm,ball_mem_nhds c hr] with y hy hy'
      using (h y (mem_ball.mp hy')).mp (interior_subset hy)
  let Q : Body := ⟨corner (displaced p) i c r,corner_compact ..,corner_convex ..,c,hi'⟩
  exact ⟨Q,rfl,Agreement.of_points h⟩

end Polygon.Hexagon.Packet.Spectral.Charts
