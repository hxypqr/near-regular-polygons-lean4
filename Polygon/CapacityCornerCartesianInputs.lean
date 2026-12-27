import Polygon.CapacityCornerCover
import Polygon.CapacityCornerInputs

/-! The moving-domain hypotheses now refer only to scalar
representatives, regularity away from the vertices, and convergence.
The angular sectors and all the corner patches are constructed. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def CartesianInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      ∃ (M : Corner.Modes S.family) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
        (∀ j x, PlanarValue R x.val (M.v j) (M.v 0) (b j x)) ∧
        ∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q

theorem Corner.assemble [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    {A : Body} [CompactSpace A.pts] {P K : ℕ → Body} (he : P = Contact.Q hn hR ∘ K)
    (hs : Corner.Stable hn hR K) {T : Setting A R P K}
    (M : Corner.Modes T.family) (b : ℕ → Boundary R → ℝ) (hr : Rotates (eigen R) g b)
    (hb : ∀ j x, PlanarValue R x.val (M.v j) (M.v 0) (b j x))
    (hf : ∃ F : Frames n R K, ClassicalEdge hn hR T.family F q) :
    ∃ (N : BoundaryModes T.family) (a : ℕ → Boundary R → ℝ), Rotates (eigen R) g a ∧
      (∀ j x, PlanarValue R x.val (N.v j) (N.v 0) (a j x)) ∧
      (∃ F : Frames n R K, ClassicalEdge hn hR T.family F q) ∧
      ∃ C : ℝ≥0, ∀ᶠ k in atTop, Corner.GroundMode (T.family.outer k) (N.u k 0) C := by
  subst P
  obtain ⟨C,hC⟩ := M.regular 0
  exact ⟨Corner.boundaryModes hs M,b,hr,hb,hf,C,Eventually.of_forall fun k =>
    ⟨hC k,M.nonnegative k⟩⟩

theorem CartesianInputs.corner [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : CartesianInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) :
    CornerInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨φ,hφ,hs⟩ := Corner.stable_tail hn hR T.near_inner
  let T' : Setting A R (U.Q ∘ (K ∘ φ)) (K ∘ φ) := T.subseq hφ
  obtain ⟨ψ,hψ,M,b,hr,hb,hf⟩ := h (K ∘ φ) (fun i => hp (φ i)) A T'
  have hx : (U.Q ∘ (K ∘ φ)) ∘ ψ = Contact.Q hn hR ∘ ((K ∘ φ) ∘ ψ) := by rw [he]; rfl
  refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
  exact Corner.assemble hx (hs.subseq ψ) (T := T'.subseq hψ) M b hr hb hf

theorem CartesianInputs.bessel [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : CartesianInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) :
    BesselInputs hn hR U g q := (h.corner he).bessel he

theorem CartesianInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : CartesianInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  (h.corner he).hinge he hq

end Polygon.Capacity
