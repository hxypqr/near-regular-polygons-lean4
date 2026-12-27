import Polygon.OrbitArmTracks
import Polygon.OrbitCylinderJet

/-! # The moving development on the prescribed physical list -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

def physicalWord (n : ℕ) [NeZero n] (c : Bool) (a b : ℕ) : List (Fin n) :=
  if c then Arms.chord a b else 0 :: Arms.side a b

structure Realized (c : Bool) (W : Word ↥(space n)) : Prop where
  wind : Wind c (0:Fin n) W
  strip : c = false → Printed (0:Fin n) W
  motion : ∀ a b : ℕ, 0 < a → 0 < b → ∀ x : space n,
    Develops x (W.wind (a,b)) (fun t : ℝ => Path.iso (t • x) (physicalWord n c a b))

end Polygon.Transfer.Shear.Core.Arms
