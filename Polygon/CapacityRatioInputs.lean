import Polygon.CapacityRatios
import Polygon.CapacityContactSetting

/-! Local assumptions after constructing Lipschitz multiplication,
its weak product estimate, and the aligned Dirichlet bases. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def RatioInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
      (f : ℕ → C(A.pts,ℝ)), let S := T.subseq hψ
      Rotates (eigen R) g (fun j a => f j (boundaryMap S.family.container a)) ∧
      Nonempty (Ratios S.family (model A) f) ∧
      (∃ F : Frames n R (K ∘ ψ), EdgeData hn hR S.family F q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))



theorem RatioInputs.sobolev [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : RatioInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) :
    SobolevInputs hn hR U g q := by
  intro K hK hp
  obtain ⟨φ,hφ,A,cA,T⟩ := contact_setting hn hR hK
  rw [← he] at T
  obtain ⟨ψ,hψ,f,hr,⟨hm⟩,⟨F,hF⟩,ha⟩ := h (K ∘ φ) (fun i => hp (φ i)) A T
  let S := (T.subseq hψ).family
  exact ⟨φ ∘ ψ,hφ.comp hψ,space A,A.pts,inferInstance,inferInstance,complete A,Dirichlet.separable A,
    inferInstance,cA,inferInstance,inferInstance,S.spaces,(model A).calculus,f,
    boundaryMap S.container,boundary_embedding S.container,hr,hm.moving,
    Factory.off_boundary S (model A),⟨F,hF.sobolev⟩,ha⟩

theorem RatioInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : RatioInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) := (h.sobolev he).hinge hq

end Polygon.Capacity
