import Polygon.CapacitySqueeze
import Polygon.CapacityRellich

/-! Under dilations tending to one, each fixed smooth test has a
subsequence that converges strongly in the scalar norm. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology

attribute [local instance] separable

variable {A : Body} {c : Plane}

theorem press_limit (hc : c ∈ interior A.pts) {a : ℕ → ℝ}
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i < 1) (hl : Tendsto a atTop (𝓝 1))
    (u : functions A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => inclusion A (trial A (press hc (ha (φ i)) (ha' (φ i)) u)))
        atTop (𝓝 (inclusion A (trial A u))) := by
  let z (i : ℕ) := trial A (press hc (ha i) (ha' i) u)
  obtain ⟨φ,v,hφ,_,hv⟩ := compact_subseq (compact A) z (M := ‖trial A u‖)
    (fun i => press_bound _ _ _ _)
  suffices he : inclusion A v = inclusion A (trial A u) from ⟨φ,hφ,he ▸ hv⟩
  obtain ⟨ψ,hψ,hq⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  apply Lp.ext
  filter_upwards [hq,trial_ae u,ae_all_iff.mpr (fun i => trial_ae (press hc (ha i) (ha' i) u))]
    with x hx hu ht
  rw [hu]
  apply tendsto_nhds_unique hx
  have hp : Tendsto (fun i => c + (a (φ (ψ i)))⁻¹ • (x-c)) atTop (𝓝 x) := by
    have hi := (hl.comp (hφ.comp hψ).tendsto_atTop).inv₀ one_ne_zero
    simpa using (tendsto_const_nhds (x := c)).add (hi.smul (tendsto_const_nhds (x := x-c)))
  apply (((smooth_mem u).cd.continuous.tendsto _).comp hp).congr'
  exact Eventually.of_forall fun i => (ht (φ (ψ i))).symm

end Polygon.Capacity.Dirichlet
