import Polygon.CapacityBesselSectorInputs
import Polygon.CapacityBesselModeGradient

/-! One shared family of classical scalar modes gives both the corner
values and the missing-sector energy estimate. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def ModeInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      ∃ (M : PlanarModes S.family) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
        (∀ j x, PlanarValue R x.val (M.v j) (M.v 0) (b j x)) ∧
        (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
        ModeArc M ((n:ℝ)/(n-2:ℝ))

theorem ModeInputs.sector {hn : 3 ≤ n} {hR : Regular n R}
    (h : ModeInputs hn hR U g q) : SectorInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,M,b,hr,hb,hf,ha⟩ := h K hp A T
  exact ⟨ψ,hψ,⟨M,b,hr,hb⟩,hf,ha.sector⟩

theorem ModeInputs.bessel {hn : 3 ≤ n} {hR : Regular n R}
    (h : ModeInputs hn hR U g q) : BesselInputs hn hR U g q :=
  h.sector.bessel

theorem ModeInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : ModeInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.bessel.hinge he hq

end Polygon.Capacity
