import Polygon.OrbitSpatialAngularIntegral
import Polygon.OrbitSpatialAngularProduct

/-! # From adjacent norm estimates to the trace bound on the original uncut word -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

def Truncation (k : ℕ) (h R : ℝ) (u : List Op) :=
  ∃ m : ℕ, k = m+3 ∧ ∃ (i : ℕ) (X Y Z : Fin (m+4) → Op),
    (u.rotate i).prod = (List.ofFn X).prod ∧
    ControlledWord R (R/h) X ∧ ControlledWord R (R/h) Y ∧ ControlledWord R (R/h) Z ∧
    LocalError X Y (R*h^(target k + 1)) ∧ LocalError Y Z (R*h^(target k + 1)) ∧
    ControlledWord (R*h^(angleExponent k)) (R*h^(2*angleExponent k - 1)) Z

theorem Truncation.bound (b : HilbertBasis ι ℂ Ambient)
    (hh : 0 < h) (hr : 0 ≤ R) (hu : ∀ X ∈ u, IntegralOp X)
    (ht : Truncation m h R u) :
    ‖spatialTrace b u.prod‖ ≤ majorant (m-3) R * h^(target m) := by
  obtain ⟨k,rfl,i,X,Y,Z,he,hx,hy,hz,ha,hb,hg⟩ := ht
  rw [integral_rotate b hu i,he,Nat.add_sub_cancel]
  exact product_estimate b hh hr hx hy hz ha hb hg

end Polygon.Transfer.NormalForm.Sectors.Angular

