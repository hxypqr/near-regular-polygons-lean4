import Polygon.OrbitSpatialLayers

/-! # Convert weighted propagation to a chain indexed by the cut positions -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Finset
variable {α ι : Type} [Fintype α] {T Z : α → Operators Ambient}
  {P Q : ι → Operators Ambient}

theorem layers_chain {n : ℕ} (w : Fin (n+1) → ι) (f : Fin (n+1) → α → ℂ)
    (hT : ∀ k, ∑ i, f k i • T i = P (w k))
    (hZ : ∀ k, ∑ i, f k i • Z i = Q (w k)) :
    layers T Z n f = chain P Q n w := by
  induction n with
  | zero => exact hZ 0
  | succ n ih =>
    rw [layers,chain,hT]
    exact congrArg (P (w 0) * ·) (ih (Fin.tail w) (Fin.tail f)
      (fun k => hT k.succ) (fun k => hZ k.succ))

end Polygon.Hexagon.Packet.Spectral.Window
