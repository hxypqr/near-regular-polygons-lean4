import Polygon.CapacityAlignedBasis
import Polygon.OuterPolygons

/-! For the actual enclosure of the paper the outer domains converge
in the same registration as the inner ones. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Polygon.Contact Tangential Set Metric Filter Topology

variable {n : ℕ} [NeZero n] {R : Body}

theorem contact_near (hn : 3 ≤ n) (hR : Regular n R) {K : ℕ → Body} (h : Approaches K R) :
    Near (placed R (Q hn hR ∘ K) K) R := by
  let p := fun k => marked hn hR (K k)
  have hd : Tendsto (fun k => hausdorffDist (place (K k) (align (K k) R)).pts R.pts)
      atTop (𝓝 0) :=
    (show Tendsto _ _ _ from h).congr (fun k => (gap_attained (K k) R).choose_spec.symm)
  obtain ⟨_,_,hv,he⟩ := convergence hn p hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ∀ᶠ k in atTop, ∀ i, dist ((p k).vertices i) (vertex n i) < ε/2 :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hv i) _ (half_pos hε)
  filter_upwards [hc,he] with k hk he'
  rw [dist_zero_right,Real.norm_of_nonneg hausdorffDist_nonneg]
  change hausdorffDist (align (K k) R '' (place ((p k).outer hn)
    (align (K k) R).symm).pts) R.pts < ε
  rw [place_cancel,he'.2.1,he'.1.hull hn,hR.2]
  exact (hull_bound _ _ (half_pos hε).le (fun i => (hk i).le)).trans_lt (half_lt_self hε)

end Polygon.Capacity.Dirichlet
