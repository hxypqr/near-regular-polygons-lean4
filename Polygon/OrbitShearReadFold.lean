import Polygon.OrbitShearRecutTiling

/-! # Interface for folding while retaining the initial frame

A departure that changes tiles immediately at the initial vertex
uses the adjacent inclined edge, without consuming a proper collision.
The word of a boundary seam is empty. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Billiard RegularTiles

def StartFold (n : ℕ) [NeZero n] (K : Body) : Prop :=
  ∀ {P : Itinerary n} {j : ℕ} {a : Bool} {F : Room} {u x z : ℝ} {i : Fin n},
    Has n j a F → |u| = half n j a → F.locate 0 u = point i 0 →
    P.first.j = j → P.first.left = a → P.first.u = u →
    0 < x → P.casts x z →
      ∃ M : Leg n, M.start = i ∧ (M.word = [] ∨ Trajectory K M 0) ∧
        (outgoing M = F.speed x z ∨
          ∃ (k : Fin n) (s : ℝ), switch s ∧ F.locate 0 u = F.wall n j a s 0 ∧
            (∀ r : ℝ, 0 < r → r < 1 → F.wall n j a s r ∈ Billiard.edge 0 k) ∧
            outgoing M = reflect 0 k (F.speed x z))

end Polygon.Transfer.Shear.Axis.Strips

