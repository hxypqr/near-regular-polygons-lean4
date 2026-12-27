import Polygon.CapacityRatioInputs
import Polygon.CapacitySmoothEdge
import Polygon.CapacitySmoothLaw

/-! Canonical envelope with Lipschitz eigenfunction ratios and
physical local tests only for compactly supported smooth functions.
The resulting conclusion concerns the full response measure. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def SmoothInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
      (f : ℕ → C(A.pts,ℝ)), let S := T.subseq hψ
      Rotates (eigen R) g (fun j a => f j (boundaryMap S.family.container a)) ∧
      Nonempty (Ratios S.family (model A) f) ∧
      (∃ F : Frames n R (K ∘ ψ), SmoothEdge hn hR S.family F q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem SmoothInputs.graphs [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : SmoothInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (GraphCut n (fun p => radial n p.val) q) := by
  intro K hK hp
  obtain ⟨φ,hφ,A,cA,T⟩ := contact_setting hn hR hK
  rw [← he] at T
  obtain ⟨ψ,hψ,f,hr,⟨hm⟩,⟨F,hF⟩,ha⟩ := h (K ∘ φ) (fun i => hp (φ i)) A T
  let S := (T.subseq hψ).family
  have ht := Selection.spectral_continuity scaled_inclusion (U.close hK) 0
  refine ⟨φ ∘ ψ,hφ.comp hψ,Strict.Scalar,space A,A.pts,Strict.Vector,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,complete A,Dirichlet.separable A,
    inferInstance,cA,inferInstance,inferInstance,inferInstance,inferInstance,S.spaces,(model A).calculus,f,
    boundaryMap S.container,boundary_embedding S.container,hr,hm.moving,
    Factory.off_boundary S (model A),?_,ha⟩
  exact hF.frames.graphs (boundary_embedding S.container) hq
    (ht.comp (hφ.comp hψ).tendsto_atTop)

theorem SmoothInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : SmoothInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  (h.graphs he hq).of_graphs hq (Side.layout hn hR).measurable_map (Side.layout hn hR).range_fold

end Polygon.Capacity
