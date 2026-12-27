import Polygon.CapacitySeriesModes
import Polygon.CapacitySeriesBoundary
import Polygon.CapacityMidpointArc
import Polygon.CapacityInteriorInputs

/-! A version of the cut theorem with local Fourier and regular
patches, midpoint bounds on the ground-state arcs, and ordinary
one-sided boundary derivatives. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Clusters

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}
    {g : ℕ → Boundary R → ℝ}

def SeriesData (F : Family A R P K) (g : ℕ → Boundary R → ℝ) : Prop :=
  ∃ (M : SeriesModes F) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
    ∀ j x, BoundaryValue R x.val (M.v j) (M.v 0) (b j x)

theorem SeriesData.interior (h : SeriesData F g) : InteriorData F g := by
  obtain ⟨M,b,hr,hb⟩ := h
  obtain ⟨I,he,_⟩ := M.modes
  refine ⟨I,b,hr,?_⟩
  rw [he]
  exact fun j x => (hb j x).along

end Polygon.Capacity.Dirichlet



namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def SeriesInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      SeriesData S.family g ∧
      (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
      MidpointArc (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))


theorem SeriesInputs.interior {hn : 3 ≤ n} {hR : Regular n R}
    (h : SeriesInputs hn hR U g q) : InteriorInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,hi,hf,ha⟩ := h K hp A T
  exact ⟨ψ,hψ,hi.interior,hf,ha.arc⟩

theorem SeriesInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : SeriesInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.interior.hinge he hq

end Polygon.Capacity
