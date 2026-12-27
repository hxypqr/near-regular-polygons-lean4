import Polygon.CapacityInteriorUniform

/-! Extract a vanishing error bound over each moving open domain,
and extend the limiting quotient to the ambient plane. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Metric Set Filter
open scoped NNReal Topology

variable {Q : ℕ → Body} {R : Body} {g : ℕ → Plane → ℝ} {f : Plane → ℝ}
    {C : ℕ → ℝ≥0} {L : ℝ≥0}

theorem Near.control_error (h : Near Q R)
    (hg : ∀ i, LipschitzOnWith (C i) (g i) (interior (Q i).pts))
    (hC : ∀ᶠ i in atTop, C i ≤ L)
    (hf : ContinuousOn f R.pts)
    (ht : ∀ x ∈ interior R.pts, Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    ∃ (v : Plane → ℝ) (ε : ℕ → ℝ), LipschitzWith L v ∧ EqOn v f R.pts ∧
      (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, ∀ x ∈ interior (Q i).pts, dist (g i x) (v x) ≤ ε i := by
  have hl := hC.mono fun i hi => (hg i).weaken hi
  have hr := h.limit_lip hl ht
  have hcl : closure (interior R.pts) = R.pts := by
    rw [R.convex.closure_interior_eq_closure_of_nonempty_interior R.inside,
      R.compact.isClosed.closure_eq]
  have hR : LipschitzOnWith L f R.pts := by
    simpa only [hcl] using hr.closure (by rwa [hcl])
  obtain ⟨v,hv,he⟩ := hR.extend_real
  have ht' : ∀ x ∈ interior R.pts, Tendsto (fun i => g i x) atTop (𝓝 (v x)) := by
    intro x hx
    rw [← he (interior_subset hx)]
    exact ht x hx
  let d := fun i x => dist (g i x) (v x)
  let ε := fun i => sSup (d i '' interior (Q i).pts)
  have hd (i) (x) (hx : x ∈ interior (Q i).pts) : d i x ≤ ε i := by
    refine le_csSup ?_ (mem_image_of_mem _ hx)
    obtain ⟨u,hu,hg'⟩ := (hg i).extend_real
    apply ((Q i).compact.bddAbove_image (hu.continuous.dist hv.continuous).continuousOn).mono
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,interior_subset hp,by change dist (u p) (v p) = d i p; rw [← hg' hp]⟩
  have hn (i) : 0 ≤ ε i := by
    obtain ⟨x,hx⟩ := (Q i).inside
    exact dist_nonneg.trans (hd i x hx)
  refine ⟨v,ε,hv,he.symm,hn,?_,hd⟩
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (hn i),?_⟩
  intro b hb
  filter_upwards [h.uniform_inside hl hv ht' (half_pos hb)] with i hi
  apply lt_of_le_of_lt _ (half_lt_self hb)
  apply Real.sSup_le _ (half_pos hb).le
  rintro _ ⟨p,hp,rfl⟩
  exact (hi p hp).le

end Polygon.Capacity.Dirichlet
