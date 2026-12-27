import Polygon.CapacityCornerRegular

/-! Uniform positive values at a converging finite list of interior
points, from the established pointwise convergence of the modes and a
common Lipschitz bound. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Set Real Filter MeasureTheory Dirichlet
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

structure GroundMode (K : Body) (f : Plane → ℝ) (C : ℝ≥0) : Prop extends RegularMode K f C where
  nonneg : ∀ p ∈ K.pts, 0 ≤ f p

theorem moving_lower {n : ℕ} (M : BoundaryModes F) {C : ℝ≥0}
    (h : ∀ᶠ k in atTop, GroundMode (F.outer k) (M.u k 0) C)
    {z : ℕ → Fin n → Plane} {Z : Fin n → Plane}
    (hZ : ∀ i, Z i ∈ interior R.pts)
    (hz : ∀ i, Tendsto (fun k => z k i) atTop (𝓝 (Z i)))
    (hi : ∀ᶠ k in atTop, ∀ i, z k i ∈ interior (F.outer k).pts) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∀ i, δ ≤ M.u k 0 (z k i) := by
  have inK (i) := F.near_outer.inside (isCompact_singleton (x := Z i))
    (singleton_subset_iff.mpr (hZ i))
  have hpos (i) : 0 < M.v 0 (Z i) := by
    refine lt_of_le_of_ne (ge_of_tendsto (M.converges 0 _ (hZ i)) ?_) (M.limit_nonzero _ (hZ i)).symm
    filter_upwards [h,inK i] with k hk hx
    exact hk.nonneg _ (interior_subset (hx (mem_singleton _)))
  have ht (i) : Tendsto (fun k => M.u k 0 (z k i)) atTop (𝓝 (M.v 0 (Z i))) := by
    have hm : Tendsto (fun k => dist (M.u k 0 (z k i)) (M.u k 0 (Z i))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
        (show Tendsto (fun k => C * dist (z k i) (Z i)) atTop (𝓝 0) by
          simpa using (tendsto_iff_dist_tendsto_zero.mp (hz i)).const_mul (C:ℝ))
      filter_upwards [h,hi,inK i] with k hk hx hy
      exact hk.lip.dist_le_mul _ (interior_subset (hx i)) _ (interior_subset (hy (mem_singleton _)))
    exact tendsto_of_tendsto_of_dist (M.converges 0 _ (hZ i)) (by simpa only [dist_comm] using hm)
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, d < M.v 0 (Z i) :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hpos i))
  obtain ⟨δ,hu,hδ⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨δ,hδ,eventually_all.mpr fun i =>
    ((ht i).eventually (lt_mem_nhds (hu i))).mono fun _ hh => hh.le⟩

end Polygon.Capacity.Corner
