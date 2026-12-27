import Polygon.BridgeEdgePatch
import Polygon.BridgeEdgeData
import Polygon.MovingInverse

/-! # The moving-side estimates for the actual supporting polygons -/

noncomputable section
namespace Polygon
open Capacity Capacity.Side Capacity.Dirichlet Contact Tangential Set Filter Topology Metric Real
open Clusters OrbitMark SideKernel SideKernel.Edge
open scoped ContDiff RealInnerProductSpace
attribute [local instance] Capacity.Dirichlet.separable

variable {n : ℕ} [NeZero n] {R : Body}

set_option maxHeartbeats 1400000 in
theorem moving_estimates (hn : 3 ≤ n) (hR : Regular n R) : MovingEstimates hn hR := by
  intro P K A hA he S M C
  subst P
  obtain ⟨F,hF⟩ := Edge.compatible hn hR S.near_inner
  refine ⟨F,fun k => C.u k 0,Eventually.of_forall (fun k =>
    ⟨⟨_,C.lip k 0⟩,(C.ae k 0).symm⟩),?_⟩
  intro i a b ha hab hb
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (max_lt (dist_edge_lt (x:=a) ⟨ha,hab.trans hb⟩)
    (dist_edge_lt (x:=b) ⟨ha.trans hab,hb⟩))
  have hr : 0 < r := dist_nonneg.trans_lt (max_lt_iff.mp hr₁).1
  have hi : Icc a b ⊆ ball edge r := by
    rw [← segment_eq_Icc hab.le]
    exact (convex_ball _ _).segment_subset (max_lt_iff.mp hr₁).1 (max_lt_iff.mp hr₁).2
  obtain ⟨U,d,L,hd,hL,hp⟩ := Edge.panels hn hR S C (F:=F) hF i
    (show 0 < edge-r from sub_pos.mpr hr₂) (show edge-r < edge+r by linarith)
    (show edge+r < 1 by unfold edge at hr₂ ⊢;linarith)
  obtain ⟨δ,hδ,hh⟩ := inside_height hn hR F S.family i ha hab hb
  obtain ⟨ε,hε,hflat⟩ := flat_eventually hn hR F hF i ha hab hb
  refine ⟨_,_,min (min δ d) ε / 2,by positivity,Edge.grad hn hR C F i ha hb hi hL hd hp,?_⟩
  intro h h'
  have hsmall : 2*h < min (min δ d) ε := by linarith [h'.2]
  have hs := (lt_min_iff.mp hsmall).1
  have hε' : 2*h < ε := (lt_min_iff.mp hsmall).2
  let B : ContDiffBump (0:ℝ) := ⟨h,2*h,h'.1,by linarith [h'.1]⟩
  have hB : B.rOut < d := (lt_min_iff.mp hs).2
  obtain ⟨href,hgraph⟩ := hh (2*h) ⟨by linarith [h'.1],(lt_min_iff.mp hs).1⟩
  have ho : ∀ᶠ k in atTop, ∀ p ∈ (S.family.outer k).pts,
      ⟪F.v i k,p⟫ ≤ ⟪F.v i k,F.c i k⟫ := by
    filter_upwards [hF] with k hk p hkp
    change p ∈ (placed R (Contact.Q hn hR ∘ K) K k).pts at hkp
    rw [hk] at hkp
    exact hkp i
  constructor
  · filter_upwards [hp] with k hk p hkp
    exact hk.actual (Ioo_subset_Icc_self (ball_interval (hi (Ioc_subset_Icc_self hkp.1))))
      ⟨hkp.2.1,hkp.2.2.trans (B.rIn_lt_rOut.trans hB).le⟩
  intro χ hχ hs'
  refine ⟨testMap A hχ B (anchor i,normal n i),fun k => testMap A hχ B (F.c i k,F.v i k),
    ((testMap A hχ B).continuous.tendsto _).comp ((F.center i).prodMk_nhds (F.normal i)),
    fun p => target hn hR i B ha hb hs' href p,?_,?_⟩
  · exact Edge.patch S.family S.inside (fun k => C.u k 0) U hr hr₂ hd hi ha hab hb hχ hs' B hB hp ho hgraph
  filter_upwards [hp,hflat] with k H hk p hkp
  rcases p with ⟨x,y⟩
  have hin : frame (F.c i k) (F.v i k) (x,y) ∈ (S.family.outer k).pts := by
    apply (hk _ (Ioc_subset_Icc_self hkp.1)).fills
    · rw [mem_ball,frame_dist H.unit,sub_zero,abs_of_pos hkp.2.1]
      linarith [hkp.2.2,h'.1]
    · rw [frame_dot H.unit,frame_dot H.unit,sub_zero]
      exact sub_le_self _ hkp.2.1.le
  rw [Function.comp_apply,test_apply hχ B _ _ _ (S.inside k hin)]
  rw [test_coord H.unit,B.one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos hkp.2.1]
    exact hkp.2.2),mul_one]

end Polygon
