import Polygon.CornerRateKernelRowEnergy

/-! # Dirichlet heat diagonal for every planar convex body

The fixed Brownian law, the killed kernel, and the variational spectrum
are all constructed inside the project. No regularity of the boundary
or analytic heat-kernel formula is supplied here. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma row_exists (K : Body) (t : ℝ) (x : Plane) :
    ∃ w : H K, 0 < t →
      killed K t x =ᵐ[volume] ⇑(embed K w) ∧ ‖w‖ ≤ √(cost t) := by
  by_cases ht : 0 < t
  · obtain ⟨w,hw⟩ := row_energy K x ht (le_refl _)
    exact ⟨w,fun _ => hw⟩
  exact ⟨0,fun h => (ht h).elim⟩

theorem evolution : Evolution := by
  intro K
  choose w hw using row_exists K
  refine ⟨weak_of_rows w (fun t ht x => (hw t x ht).1) ?_⟩
  filter_upwards with x
  intro t ht
  refine ⟨√(cost (t/2)),?_⟩
  filter_upwards [le_mem_nhds (half_lt_self ht)] with s hs
  have ha := half_pos ht
  have hp := ha.trans_le hs
  apply (hw s x hp).2.trans
  unfold cost
  gcongr

theorem heat_diagonal : Construction.HeatDiagonal := evolution.diagonal

end Polygon.CornerRate.Kernel
