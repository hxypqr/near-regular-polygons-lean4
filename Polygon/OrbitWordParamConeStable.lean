import Polygon.OrbitWordParamConeSectors
import Polygon.OrbitHexWavePatchPartition

/-! # A single spatial partition and a fixed side pair for each of its masks -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor Selection Set Filter Topology Metric
open MeasureTheory Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts
open scoped Classical

variable {N : ℕ} [NeZero N]

lemma line_point_cont (hn : 3 ≤ N) (i : Fin N) (x : Plane) :
    ContinuousAt (fun a : space N × Plane => line (displaced a.1) i a.2) (0,x) := by
  simp only [line,LinearMap.coe_mk,AddHom.coe_mk]
  refine ContinuousAt.div ?_ ?_ ?_
  · unfold Selection.wedge displaced
    fun_prop
  · unfold Selection.wedge displaced
    fun_prop
  · exact ((oriented hn).self_of_nhds i).ne'

lemma interior_persists {R : Body} (hn : 3 ≤ N) (hR : Regular N R) {c : Plane}
    (hc : c ∈ interior (body hn hR 0).pts) :
    ∀ᶠ p in 𝓝 (0 : space N), c ∈ interior (body hn hR p).pts := by
  have h₀ := (oriented_hulls hn).self_of_nhds
  rw [show (body hn hR 0).pts = convexHull ℝ (range (displaced 0)) from
    (body_actual hn hR).self_of_nhds,h₀.interior_iff] at hc
  have he : ∀ᶠ p in 𝓝 (0 : space N), ∀ i, line (displaced p) i c < 1 := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun p : space N => (p,c)) (𝓝 0) (𝓝 (0,c)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ht.eventually ((line_point_cont hn i c).eventually (gt_mem_nhds (hc i)))
  filter_upwards [he,body_actual hn hR,oriented_hulls hn] with p hp hb ho
  rw [show (body hn hR p).pts = convexHull ℝ (range (displaced p)) from hb,ho.interior_iff]
  exact hp

theorem fixed_side (hN : 5 ≤ N) {R : Body} (hn : 3 ≤ N) (hR : Regular N R) {c : Plane}
    (hc : c ∈ interior (body hn hR 0).pts) {r d : ℝ} (hr : 0 < r) (hd : r < d)
    (hs : Separated (displaced (0 : space N)) d) :
    ∃ i : Fin N, ∀ᶠ p in 𝓝 (0 : space N), ∃ Q : Body,
      Q.pts = corner (displaced p) i c r ∧ Agreement (body hn hR p) Q c r := by
  let A := fun i : Fin N => ∃ y, dist y c < d ∧ 1 ≤ line (displaced 0) i y
  have hx := interior_subset hc
  rw [(body_actual hn hR).self_of_nhds] at hx
  obtain ⟨i,hi⟩ := active_pair hN A (by
    rintro i j he ⟨y,hy,hi⟩ ⟨z,hz,hj⟩
    linarith [hs.hull hx he hy hz])
  have he : ∀ᶠ p in 𝓝 (0 : space N), ∀ j : Fin N, j ≠ i → j ≠ i+1 →
      ∀ y ∈ closedBall c r, line (displaced p) j y < 1 := by
    refine eventually_all.mpr fun j => ?_
    by_cases ha : j = i ∨ j = i+1
    · exact Eventually.of_forall fun _ h₁ h₂ => (ha.elim h₁ h₂).elim
    have ht : ∀ᶠ p in 𝓝 (0 : space N), ∀ y ∈ closedBall c r, line (displaced p) j y < 1 := by
      apply (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      intro y hy
      have h₁ : line (displaced 0) j y < 1 :=
        lt_of_not_ge fun hz => ha (hi j ⟨y,(mem_closedBall.mp hy).trans_lt hd,hz⟩)
      exact (line_point_cont hn j y).eventually (gt_mem_nhds h₁)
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



variable {R : Body} (hn : 3 ≤ N) (hR : Regular N R)

theorem contained {S : Set Plane} (ho : IsOpen S) (hs : (body hn hR 0).pts ⊆ S) :
    ∀ᶠ p in 𝓝 (0 : space N), (body hn hR p).pts ⊆ S := by
  let K := body hn hR 0
  obtain ⟨d,hd,hsub⟩ := K.compact.exists_thickening_subset_open ho hs
  have h : ∀ᶠ p in 𝓝 (0 : space N), ∀ i,
      dist (displaced p i) (displaced 0 i) ≤ d/2 := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun p : space N => displaced p i) := by unfold displaced;fun_prop
    exact (hc.continuousAt.eventually (ball_mem_nhds _ (half_pos hd))).mono
      fun _ hx => (mem_ball.mp hx).le
  filter_upwards [h,body_actual hn hR] with p hp he
  have hi : hausdorffDist (body hn hR p).pts K.pts < d := by
    unfold K
    rw [he,(body_actual hn hR).self_of_nhds]
    exact (Orbit.hull_distance _ _ (half_pos hd).le hp).trans_lt (half_lt_self hd)
  intro x hx
  exact hsub (mem_thickening_iff.mpr (exists_dist_lt_of_hausdorffDist_lt hx hi
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (body hn hR p).nonempty K.nonempty
      (body hn hR p).compact.isBounded K.compact.isBounded)))

theorem masks {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (c : Fin n → Plane) (m : Fin n → FilterMask),
      (∀ i, c i ∈ interior (body hn hR 0).pts) ∧ (∀ i, (m i).InBall (c i) r) ∧
      ∀ᶠ p in 𝓝 (0 : space N), ∀ x ∈ interior (body hn hR p).pts,
        ∑ i, (m i).f x = 1 := by
  let K := body hn hR 0
  let U := fun y : interior K.pts => ball y.val r
  have hc : K.pts ⊆ ⋃ y, U y := by
    intro x hx
    have hc : x ∈ closure (interior K.pts) := by
      rw [K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
      exact subset_closure hx
    obtain ⟨y,hy,hu⟩ := Metric.mem_closure_iff.mp hc r hr
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball.mpr hu⟩
  obtain ⟨s,hs⟩ := K.compact.elim_finite_subcover U (fun _ => isOpen_ball) hc
  let e := (Fintype.equivFin (↥s)).symm
  let c := fun i => (e i).val.val
  let F := fun i => ball (c i) r
  have hF (i) : MeasurableSet (disjointed F i) := by
    rw [disjointed_eq_inter_compl]
    exact measurableSet_ball.inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_ball.compl)
  refine ⟨_,c,fun i => mask _ (hF i),fun i => (e i).val.property,?_,?_⟩
  · intro i
    apply ae_of_all
    intro x hx
    exact indicator_of_notMem (fun h => hx.not_ge
      (mem_ball.mp (disjointed_subset F i h)).le) (fun _ => (1:ℂ))
  have ht := contained hn hR (S:=⋃ y ∈ s, U y) (isOpen_iUnion fun y => isOpen_iUnion fun _ =>
    (isOpen_ball : IsOpen (U y))) hs
  filter_upwards [ht] with a ha p hp
  have ht : p ∈ ⋃ i, disjointed F i := by
    rw [iUnion_disjointed]
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (ha (interior_subset hp))
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    exact mem_iUnion.mpr ⟨i,by unfold F c; rw [hi];exact h⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hi (fun _ => (1:ℂ))
  · intro j _ hj
    exact indicator_of_notMem (fun h => Set.disjoint_left.mp
      (disjoint_disjointed F hj) h hi) (fun _ => (1:ℂ))
  · simp

end Polygon.Transfer.NormalForm.Sectors
