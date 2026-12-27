import Polygon.CapacityCornerAway
import Polygon.CapacityCornerRegular

/-! Consequences of the Cartesian data before a sector is chosen. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real MeasureTheory Dirichlet
open scoped NNReal

attribute [local instance] Dirichlet.separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

namespace Modes
variable (M : Modes F)

theorem regular (j : ℕ) : ∃ C, ∀ k, RegularMode (F.outer k) (M.u k j) C := by
  obtain ⟨C,hC⟩ := M.lip j
  exact ⟨C,fun k => ⟨hC k,M.smooth k j⟩⟩

theorem trace (k j : ℕ) : ∀ p ∈ frontier (F.outer k).pts, M.u k j p = 0 := by
  obtain ⟨_,hC⟩ := M.lip j
  obtain ⟨G,hG,he⟩ := M.extension k j
  let W := F.spaces.pair k
  have hw : W.outerMode j ∈ W.Q := W.Q.smul_mem _ (W.q_mem _)
  have hh : (inclusion A (W.outerMode j),(W.outerMode j).val) ∈ Strict.H0 (F.outer k) := hw
  exact zero_trace hh (hC k).continuousOn (M.represents k j) hG he

theorem nonnegative (k : ℕ) : ∀ p ∈ (F.outer k).pts, 0 ≤ M.u k 0 p := by
  intro p hp
  by_cases hi : p ∈ interior (F.outer k).pts
  · exact (M.positive k _ hi).le
  exact le_of_eq (M.trace k 0 p ⟨subset_closure hp,hi⟩).symm

theorem differentiable (k j : ℕ) : ∀ p ∈ interior (F.outer k).pts, DifferentiableAt ℝ (M.u k j) p :=
  fun _ hp => (M.smooth k j _ (interior_subset hp)
    (Set.disjoint_left.mp (disjoint_interior_extremePoints _) hp)).differentiableAt (by simp)

theorem positive_centers {n : ℕ} {z : ℕ → Fin n → Plane} {Z : Fin n → Plane}
    (hZ : ∀ i, Z i ∈ interior R.pts)
    (hz : ∀ i, Tendsto (fun k => z k i) atTop (𝓝 (Z i)))
    (hi : ∀ k i, z k i ∈ interior (F.outer k).pts) :
    ∃ δ > 0, ∀ k i, δ ≤ M.u k 0 (z k i) := by
  obtain ⟨C,hC⟩ := M.lip 0
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i k, d ≤ M.u k 0 (z k i) := by
    refine eventually_all.mpr fun i => ?_
    have h₀ := F.near_outer.inside (isCompact_singleton (x := Z i))
      (singleton_subset_iff.mpr (hZ i))
    have hm : Tendsto (fun k => dist (M.u k 0 (Z i)) (M.u k 0 (z k i))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
        (show Tendsto (fun k => C * dist (z k i) (Z i)) atTop (𝓝 0) by
          simpa using (tendsto_iff_dist_tendsto_zero.mp (hz i)).const_mul (C:ℝ))
      filter_upwards [h₀] with k hx
      rw [dist_comm (M.u _ _ _)]
      exact (hC k).dist_le_mul _ (interior_subset (hi k i)) _ (interior_subset (hx (mem_singleton _)))
    have ht := tendsto_of_tendsto_of_dist (M.converges 0 _ (hZ i)) hm
    obtain ⟨D,hD⟩ := (ht.inv₀ (M.limit_nonzero _ (hZ i))).bddAbove_range
    have hp (k) := M.positive k _ (hi k i)
    have hD' : 0 < D := (inv_pos.mpr (hp 0)).trans_le (hD (mem_range_self 0))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (inv_pos.mpr hD'))] with d hd k
    exact (show d < D⁻¹ from hd).le.trans ((inv_le_comm₀ hD' (hp k)).mpr (hD (mem_range_self k)))
  obtain ⟨δ,hδ,hd⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨δ,hd,fun k i => hδ i k⟩

end Modes
end Polygon.Capacity.Corner
