import Polygon.CapacityProjection
import Polygon.CapacityBody

/-! Normalized response on every complete spectral cluster. -/
noncomputable section
namespace Polygon.Capacity
open Clusters MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Atlas n R E} {g : ℕ → Boundary R → ℝ} {A : Measure (Boundary R) → Prop}

/-- The spectral part of the convex cut lemma follows from the variational
pair, Rellich compactness and boundary localization of ground-state energy. -/
theorem boundary_limits (h : Inputs D g A) (hg : Growth (eigen R) g)
    (hcont : ∀ {P : ℕ → Body} {K}, Approaches P K →
      ∀ j, Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j)))
    (hs : eigen R 0 < eigen R 1) : BoundaryLimits D g A := by
  intro K hK hp
  obtain ⟨φ,μ,hφ,hμ,ha,H,V,Ω,T,hH,iH,hV,iV,hΩ,P,C,⟨L⟩⟩ := h K hK hp
  refine ⟨φ,μ,hφ,hμ,ha,?_⟩
  exact L.shifts (spectra D (hK.subseq hφ) hcont)
    (fun i => sub_pos.mp (hp (φ i))) hs (fun j => hg.integrable j)

end Polygon.Capacity
