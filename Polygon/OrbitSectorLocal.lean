import Polygon.CornerRateKernelFree

/-! # Localizing the free generator to an interior point -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel Construction Metric Capacity.Dirichlet
open scoped ContDiff

variable {x : Plane} {f g : Plane → ℝ}

lemma lap_congr (he : f =ᶠ[𝓝 x] g) : Strict.lap f x = Strict.lap g x := by
  have hd (i : Fin 2) : Strict.D i f =ᶠ[𝓝 x] Strict.D i g := by
    filter_upwards [he.fderiv (𝕜:=ℝ)] with y hy
    simp only [Strict.D,hy]
  change fderiv ℝ (Strict.D 0 f) x (Strict.axis 0) + fderiv ℝ (Strict.D 1 f) x (Strict.axis 1) = _
  rw [(hd 0).fderiv_eq (𝕜:=ℝ),(hd 1).fderiv_eq (𝕜:=ℝ)]
  rfl

lemma local_test (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ (K : Body) (u : functions K), f =ᶠ[𝓝 x] u.val := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hf
  let B : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let g := fun y => B y * f y
  have hc : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases h : y ∈ ball x r
    · exact B.contDiff.contDiffAt.mul (hs h)
    have hy : r/2 < dist y x := (half_lt_self hr).trans_le (le_of_not_gt h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hy)] with z hz
    unfold g
    change r/2 < dist z x at hz
    rw [B.zero_of_le_dist (le_of_lt hz),zero_mul]
  have hs' : tsupport g ⊆ closedBall x (r/2) := by
    exact tsupport_mul_subset_left.trans B.tsupport_eq.le
  have hp : Trials.Smooth g :=
    ⟨hc,(isCompact_closedBall x (r/2)).of_isClosed_subset (isClosed_tsupport _) hs'⟩
  let K : Body := ⟨closedBall x r,isCompact_closedBall _ _,convex_closedBall _ _,
    ⟨x,ball_subset_interior_closedBall (mem_ball_self hr)⟩⟩
  have hK : tsupport g ⊆ interior K.pts :=
    hs'.trans ((closedBall_subset_ball (half_lt_self hr)).trans ball_subset_interior_closedBall)
  refine ⟨K,⟨g,hp,hK⟩,?_⟩
  filter_upwards [ball_mem_nhds x (show 0 < r/4 by positivity)] with y hy
  change f y = B y * f y
  rw [B.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]

end CornerRate.Sector
end Polygon
