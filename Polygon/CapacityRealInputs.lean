import Polygon.CapacityConcreteInputs
import Polygon.CapacityAlignedBasis

/-! A formulation on actual moving domains with internally derived
Dirichlet eigenpairs, Hilbert-space models and multipliers. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def RealInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss U.Q (K i)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ (A : Body) (_ : CompactSpace A.pts)
      (S : Setting A R (U.Q ∘ K ∘ ψ) (K ∘ ψ)) (f : ℕ → C(A.pts,ℝ)),
      Rotates (eigen R) g (fun j a => f j (boundaryMap S.family.container a)) ∧
      Nonempty (Quotients S.family (model A) f) ∧
      (∃ F : Frames n R (K ∘ ψ), EdgeData hn hR S.family F q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem RealInputs.concrete {hn : 3 ≤ n} {hR : Regular n R}
    (h : RealInputs hn hR U g q) : ConcreteInputs hn hR U g q := by
  intro K hK hp
  obtain ⟨ψ,hψ,A,cA,S,f,hr,hm,hF,ha⟩ := h K hK hp
  exact ⟨ψ,hψ,A,cA,S.family,f,hr,hm,hF,ha⟩

theorem RealInputs.sobolev {hn : 3 ≤ n} {hR : Regular n R}
    (h : RealInputs hn hR U g q) : SobolevInputs hn hR U g q := h.concrete.sobolev

theorem RealInputs.hinge {hn : 3 ≤ n} {hR : Regular n R}
    (h : RealInputs hn hR U g q) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) := h.sobolev.hinge hq

end Polygon.Capacity
