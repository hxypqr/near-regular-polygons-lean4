import Polygon.CapacityBesselGroundMode

/-! The sector version uses a Cartesian PDE representative of the
outer ground state in place of an assumed estimate of sector energies. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable


variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def SectorInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      PlanarData S.family g ∧
      (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
      SectorArc S.family ((n:ℝ)/(n-2:ℝ))

theorem SectorInputs.bessel {hn : 3 ≤ n} {hR : Regular n R}
    (h : SectorInputs hn hR U g q) : BesselInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,hi,hf,ha⟩ := h K hp A T
  exact ⟨ψ,hψ,hi.bessel,hf,ha.bessel⟩

theorem SectorInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : SectorInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.bessel.hinge he hq

end Polygon.Capacity
