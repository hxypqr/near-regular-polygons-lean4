import Polygon.CapacityCornerArc

/-! The contact construction supplies the geometry at the extreme
points and the vertex energy law. The remaining ground-state input
is regularity up to straight edges, a common Lipschitz bound, and the
choice of the nonnegative sign. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def CornerInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      ∃ (M : BoundaryModes S.family) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
        (∀ j x, PlanarValue R x.val (M.v j) (M.v 0) (b j x)) ∧
        (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
        ∃ C : ℝ≥0, ∀ᶠ k in atTop, Corner.GroundMode (S.family.outer k) (M.u k 0) C

theorem Corner.arc_of_edge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    {A : Body} [CompactSpace A.pts] {P K : ℕ → Body} (he : P = Contact.Q hn hR ∘ K)
    {T : Setting A R P K} (M : BoundaryModes T.family)
    (he' : ∃ F : Frames n R K, ClassicalEdge hn hR T.family F q)
    (hr : ∃ C : ℝ≥0, ∀ᶠ k in atTop, Corner.GroundMode (T.family.outer k) (M.u k 0) C) :
    BoundaryArc M ((n:ℝ)/(n-2:ℝ)) := by
  subst P
  obtain ⟨_,G,hg,_⟩ := he'
  obtain ⟨C,hC⟩ := hr
  exact Corner.boundary_arc M hg hC

theorem CornerInputs.boundary [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : CornerInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) :
    BoundaryInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,M,b,hr,hb,hf,ha⟩ := h K hp A T
  have hx : (U.Q ∘ K) ∘ ψ = Contact.Q hn hR ∘ (K ∘ ψ) := by rw [he]; rfl
  exact ⟨ψ,hψ,M,b,hr,hb,hf,Corner.arc_of_edge hx (T := T.subseq hψ) M hf ha⟩

theorem CornerInputs.bessel [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : CornerInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) :
    BesselInputs hn hR U g q := (h.boundary he).bessel

theorem CornerInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : CornerInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  (h.boundary he).hinge he hq

end Polygon.Capacity
