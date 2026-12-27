import Polygon.BridgeFourJoint
import Polygon.BridgePointKernel
import Polygon.BridgeKernel
import Polygon.CapacityCanonicalFold

/-! # Boundary observations at actual points of the regular polygon

The two inputs below separate a statement about the laws of paths from
the boundary limits of canonically chosen Dirichlet modes. In particular
no spectral series or unspecified family of interior values is assumed. -/
noncomputable section
namespace Polygon.SideKernel
open Hinge.Tent Hinge.Tent.FourBridge Filter Topology Set Real MeasureTheory
open CornerRate CornerRate.Kernel Capacity Clusters
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

def BridgeComparison (n : ℕ) [NeZero n] (R : Body) : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t : ℝ, 0 < t →
    let x := Chord.point n s r
    Construction.standard.real (survives R t x x) =
      (1-exp (-(r^2/t))) * (joint n).survival t s (r/√(2*t))

def BoundaryValues (hn : 3 ≤ n) (hR : Regular n R)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∀ j, Tendsto
    (fun r : ℝ => (pointMode R j (Chord.point n s r)/r)^2)
    (𝓝[>] (0:ℝ)) (𝓝 (q s*(g j (Side.point hn hR (Side.zeroSide hn) s))^2))

theorem bridge_values (hn : 3 ≤ n) (hR : Regular n R)
    {g : ℕ → Boundary R → ℝ} {q : ℝ → ℝ} (symm : Side.Symmetry hn hR g)
    (bridge : BridgeComparison n R) (boundary : BoundaryValues hn hR g q) :
    Values (joint n) (Side.folding hn hR symm) q := by
  intro s hs hs'
  refine ⟨fun j r => pointMode R j (Chord.point n s r),?_,boundary s hs hs'⟩
  filter_upwards [bridge s hs hs'] with r hr
  intro t ht
  have h := pointwise_diagonal R (Chord.point n s r) ht
  rw [hr t ht] at h
  unfold flat
  convert h using 1
  ring

end Polygon.SideKernel
