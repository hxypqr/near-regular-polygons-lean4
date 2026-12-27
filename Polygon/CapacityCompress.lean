import Polygon.CapacitySqueeze
import Polygon.CapacitySupportedCompact

/-! Compressing a Sobolev function supported on a convex set puts
it in H¹₀ of that set. Scalar representatives are identified by
taking almost-everywhere convergent subsequences. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology

variable {A R : Body} {c : Plane} {a : ℝ}

theorem compress (hR : R.pts ⊆ A.pts) (hc : c ∈ interior R.pts)
    (ha : 0 < a) (ha' : a < 1) (w : space A)
    (hw : ∀ᵐ p ∂volume, p ∉ R.pts → inclusion A w p = 0) :
    ∃ v : space A, v ∈ domain A R ∧ ‖v‖ ≤ ‖w‖ ∧
      ∀ u : functions A, dist v (trial A (press (interior_mono hR hc) ha ha' u)) ≤
        dist w (trial A u) := by
  let T := press (interior_mono hR hc) ha ha'
  obtain ⟨u,hu⟩ := trial_dense w
  have ht : CauchySeq (fun i => trial A (T (u i))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε hε
    exact ⟨N,fun i hi j hj => (press_dist _ _ _ _ _).trans_lt (hN i hi j hj)⟩
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete ht
  refine ⟨v,?_,le_of_tendsto_of_tendsto hv.norm hu.norm
    (Eventually.of_forall fun i => press_bound _ _ _ _),fun t =>
      le_of_tendsto_of_tendsto (hv.dist tendsto_const_nhds) (hu.dist tendsto_const_nhds)
        (Eventually.of_forall fun i => press_dist _ _ _ _ _)⟩
  apply supported_compact (R.compact.image (squeeze c ha).continuous) (squeeze_inside hc ha ha')
  have hu' := ((inclusion A).continuous.tendsto _).comp hu
  have hv' := ((inclusion A).continuous.tendsto _).comp hv
  obtain ⟨φ,hφ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hu').exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hq⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hv'.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hq,squeeze_ae c ha hp,squeeze_ae c ha hw,
    ae_all_iff.mpr (fun i => trial_ae (T (u i))),
    squeeze_ae c ha (ae_all_iff.mpr (fun i => trial_ae (u i)))] with x hx hy hz hvx huy
  intro h
  have he := hz (fun hh => h ⟨_,hh,(squeeze c ha).apply_symm_apply x⟩)
  rw [← he]
  apply tendsto_nhds_unique hx
  apply (hy.comp hψ.tendsto_atTop).congr'
  exact Eventually.of_forall fun i => (huy (φ (ψ i))).trans (hvx (φ (ψ i))).symm

end Polygon.Capacity.Dirichlet
