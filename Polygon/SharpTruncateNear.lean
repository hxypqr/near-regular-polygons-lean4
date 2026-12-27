import Polygon.SharpTruncateEnergy
import Polygon.HeatSampleConvex

/-! # Every cut supported in a shrinking vertex ball remains near the reference -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set

theorem cuts_near {P R : Body} {c : Plane} (hc : c ∈ P.pts.extremePoints ℝ)
    {ε : ℝ} (hp : gap P R < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Body, Cut P K c h → gap K R < ε := by
  let d := (ε - gap P R)/4
  have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
  have incl : P.pts ⊆ closure (interior P.pts) := by
    rw [P.convex.closure_interior_eq_closure_of_nonempty_interior P.inside]
    exact subset_closure
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (incl hc.1) d hd
  have hn : z ≠ c := fun e => Set.disjoint_left.mp (disjoint_interior_extremePoints _)
    (e ▸ hz) hc
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (dist_pos.mpr hn))]
    with h hh ht K hK
  change h < d at hh
  change h < dist z c at ht
  have hzK : z ∈ K.pts := by
    by_contra h
    exact ht.not_ge (mem_closedBall.mp (hK.2 _ hz h))
  have hm : hausdorffDist K.pts P.pts ≤ 3*d := by
    refine hausdorffDist_le_of_mem_dist (by positivity)
      (fun x hx => ⟨x,hK.1 hx,by rw [dist_self]; positivity⟩) ?_
    intro x hx
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (incl hx) d hd
    by_cases hk : y ∈ K.pts
    · exact ⟨y,hk,by linarith⟩
    exact ⟨z,hzK,by linarith [mem_closedBall.mp (hK.2 y hy hk),dist_triangle x y z,dist_triangle y c z]⟩
  obtain ⟨e,he⟩ := gap_attained P R
  have ht' := hausdorffEDist_ne_top_of_nonempty_of_bounded (K.nonempty.image e)
    (P.nonempty.image e) (K.compact.image e.continuous).isBounded
      (P.compact.image e.continuous).isBounded
  apply (gap_le K R e).trans_lt
  refine (hausdorffDist_triangle ht').trans_lt ?_
  rw [hausdorffDist_image e.isometry,he]
  unfold d at hm
  linarith

end Polygon.Sharp.Truncate
