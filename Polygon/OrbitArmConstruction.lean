import Polygon.OrbitArmSideJet
import Polygon.OrbitArmChordJetRealized

/-! # A single choice of physical words for all layouts and all twist parameters -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

def physicalWords (hn : 5 ≤ n) : Bool → Word ↥(space n)
  | false => (side_realized hn).choose
  | true => (chord_realized hn).choose

theorem physicalWords_spec (hn : 5 ≤ n) (c : Bool) : Realized c (physicalWords hn c) := by
  cases c
  · exact (side_realized hn).choose_spec
  · exact (chord_realized hn).choose_spec

end Polygon.Transfer.Shear.Core.Arms
