import Polygon.CapacityConcreteEdge

/-! Physical inputs to the capacity route. The ambient scalar space
is L² of the plane, the energy space is the gradient image of H¹₀,
and all multiplier operators are defined internally. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def ConcreteInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss U.Q (K i)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ (A : Body) (_ : CompactSpace A.pts)
      (S : Family A R (U.Q ∘ K ∘ ψ) (K ∘ ψ)) (f : ℕ → C(A.pts,ℝ)),
      Rotates (eigen R) g (fun j a => f j (boundaryMap S.container a)) ∧
      Nonempty (Quotients S (model A) f) ∧
      (∃ F : Frames n R (K ∘ ψ), EdgeData hn hR S F q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem ConcreteInputs.sobolev {hn : 3 ≤ n} {hR : Regular n R}
    (h : ConcreteInputs hn hR U g q) : SobolevInputs hn hR U g q := by
  intro K hK hp
  obtain ⟨ψ,hψ,A,cA,S,f,hr,⟨hm⟩,⟨F,hF⟩,ha⟩ := h K hK hp
  exact ⟨ψ,hψ,space A,A.pts,inferInstance,inferInstance,complete A,Dirichlet.separable A,
    inferInstance,cA,inferInstance,inferInstance,S.spaces,(model A).calculus,f,
    boundaryMap S.container,boundary_embedding S.container,hr,hm.moving,
    Factory.off_boundary S (model A),⟨F,hF.sobolev⟩,ha⟩

theorem ConcreteInputs.hinge {hn : 3 ≤ n} {hR : Regular n R}
    (h : ConcreteInputs hn hR U g q) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) := h.sobolev.hinge hq

end Polygon.Capacity
