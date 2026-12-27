import Polygon.Sandwich
import Polygon.StrictRayleigh

/-! Tests supported inside the limiting body are eventually interior.
Vanishing of L² scalar fields away from the body is a closed condition
at every positive distance. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology Metric

variable {S : Set Plane} {Q : ℕ → Body} {R : Body}
def Near (Q : ℕ → Body) (R : Body) := Tendsto
  (fun i => hausdorffDist (Q i).pts R.pts) atTop (𝓝 0)

theorem Near.inside (h : Near Q R) (hs : IsCompact S) (hi : S ⊆ interior R.pts) :
    ∀ᶠ i in atTop, S ⊆ interior (Q i).pts := by
  obtain ⟨d,hd,hh⟩ := hs.exists_thickening_subset_open isOpen_interior hi
  unfold Near at h
  filter_upwards [h.eventually_lt_const (half_pos hd)] with i hi'
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds x (half_pos hd))
  intro y hy
  have he : (IsometryEquiv.refl Plane) '' R.pts = R.pts := Set.image_id _
  apply Selection.inner (P := R) (e := IsometryEquiv.refl Plane) (half_pos hd)
  · rw [he,hausdorffDist_comm]
    exact hi'
  rw [he]
  intro z hz
  exact interior_subset (hh (mem_thickening_iff.mpr ⟨x,hx,
    (dist_triangle z y x).trans_lt (by linarith [mem_closedBall.mp hz,mem_ball.mp hy])⟩))

theorem Near.outside (h : Near Q R) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in atTop, (Q i).pts ⊆ thickening d R.pts := by
  unfold Near at h
  filter_upwards [h.eventually_lt_const hd] with i hi
  intro x hx
  exact mem_thickening_iff.mpr (exists_dist_lt_of_hausdorffDist_lt hx hi
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (Q i).nonempty R.nonempty
      (Q i).compact.isBounded R.compact.isBounded))

def supportSet (R : Body) (n : ℕ) : Set Strict.Scalar :=
  {u | ∀ᵐ p ∂volume, p ∉ thickening (step n) R.pts → u p = 0}

theorem support_closed (R : Body) (n : ℕ) : IsClosed (supportSet R n) := by
  rw [← isSeqClosed_iff_isClosed]
  intro w z hw ht
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hu : ∀ᵐ p ∂volume, ∀ i, p ∉ thickening (step n) R.pts → w i p = 0 := ae_all_iff.mpr hw
  filter_upwards [hu,hφ] with p hp hφp hx
  exact tendsto_nhds_unique hφp
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hp (φ i) hx).symm))

theorem support_limit {u : Strict.Scalar} (h : ∀ n, u ∈ supportSet R n) :
    ∀ᵐ p ∂volume, p ∉ R.pts → u p = 0 := by
  have hu : ∀ᵐ p ∂volume, ∀ n, p ∉ thickening (step n) R.pts → u p = 0 := ae_all_iff.mpr h
  filter_upwards [hu] with p hp hx
  obtain ⟨n,hn⟩ := (step_lim.eventually_lt_const
    ((R.compact.isClosed.notMem_iff_infDist_pos R.nonempty).mp hx)).exists
  exact hp n (fun hm => hn.not_ge ((mem_thickening_iff_infDist_lt R.nonempty).mp hm).le)

end Polygon.Capacity.Dirichlet
