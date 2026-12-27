import Polygon.CapacityModeExtraction

/-! # The limiting eigenvalue equation for a strong mass limit -/
noncomputable section
namespace Polygon.Capacity.Dirichlet.Family
open Filter Set
open scoped Topology RealInnerProductSpace
attribute [local instance] Dirichlet.separable
variable {A R : Body} {P K : ℕ → Body} (F : Family A R P K)

theorem weak_limit (h : Approaches P R) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {j : ℕ} {u : Strict.Scalar}
    (hu : Tendsto (fun i => (F.weakMode (ψ i) j).1) atTop (𝓝 u)) :
    ∃ z : Strict.Pair, z.1 = u ∧ z ∈ Strict.H0 R ∧ Strict.Weak R z (eigen R j) := by
  let w (i : ℕ) := (F.spaces.pair (ψ i)).outerMode j
  have hm (i : ℕ) : w i ∈ (F.spaces.pair (ψ i)).Q := by
    let W := F.spaces.pair (ψ i)
    exact W.Q.smul_mem _ (W.q_mem _)
  obtain ⟨D,hD⟩ := F.outer_bound h j
  obtain ⟨φ,v,hφ,hv,hw,ht⟩ := F.spaces.data.rellich ψ hψ w hm ⟨D,fun i => hD (ψ i)⟩
  change v ∈ (trials A R).topologicalClosure at hv
  rw [dense F.container] at hv
  have he : inclusion A v = u := tendsto_nhds_unique ht (hu.comp hφ.tendsto_atTop)
  refine ⟨realize A v,he,hv,?_⟩
  have hc : IsClosed {p : Strict.Pair | ⟪v.val,p.2⟫ =
      eigen R j * ⟪inclusion A v,p.1⟫} := isClosed_eq (by fun_prop) (by fun_prop)
  intro p hp
  refine closure_minimal (show (Strict.tests R : Set Strict.Pair) ⊆ _ from ?_) hc hp
  intro y hy
  obtain ⟨t,rfl⟩ := represent F.container ((Strict.tests R).le_topologicalClosure hy)
  have hx := (Selection.spectral_continuity scaled_inclusion h j).comp (hψ.comp hφ).tendsto_atTop
  have hy' : ∀ᶠ i in atTop, t ∈ domain A (F.outer (ψ (φ i))) :=
    (hψ.comp hφ).tendsto_atTop.eventually (F.near_outer.trials A t hy)
  change Tendsto (fun i => inclusion A (w (φ i))) atTop (𝓝 (inclusion A v)) at ht
  change ⟪v,t⟫ = eigen R j * ⟪inclusion A v,inclusion A t⟫
  refine tendsto_nhds_unique (hw t) ((hx.mul (ht.inner tendsto_const_nhds)).congr' ?_)
  filter_upwards [hy'] with i hi
  exact (F.weakMode_weak (ψ (φ i)) j (realize A t) hi).symm

end Polygon.Capacity.Dirichlet.Family
