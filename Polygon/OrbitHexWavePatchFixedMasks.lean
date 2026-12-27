import Polygon.OrbitHexWavePatchPartition
import Polygon.TailArcPerimeterHull

/-! The spatial partition can be chosen once, before the deformation
parameter and the frequency band are fixed. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open MeasureTheory Tail.Fan OrbitMark OrbitFactor Set Filter Topology Metric
open scoped Classical

variable {R : Body} (hn : 3 ≤ 6) (hR : Regular 6 R)

theorem contained {S : Set Plane} (ho : IsOpen S) (hs : (body hn hR 0).pts ⊆ S) :
    ∀ᶠ p in 𝓝 (0 : space 6), (body hn hR p).pts ⊆ S := by
  let K := body hn hR 0
  obtain ⟨d,hd,hsub⟩ := K.compact.exists_thickening_subset_open ho hs
  have h : ∀ᶠ p in 𝓝 (0 : space 6), ∀ i,
      dist (displaced p i) (displaced 0 i) ≤ d/2 := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun p : space 6 => displaced p i) := by unfold displaced;fun_prop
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
      ∀ᶠ p in 𝓝 (0 : space 6), ∀ x ∈ interior (body hn hR p).pts,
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

end Polygon.Hexagon.Packet.Spectral.Charts
