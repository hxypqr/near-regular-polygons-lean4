import Polygon.OrbitBandWallRate

/-! # A finite comparison on the tangent space of marked polygons -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open OrbitMark Module
variable {n : ℕ} [NeZero n]

def rates (L : Leg n) (i : Fin (finrank ℝ ↥(space n))) :=
  scalarRate L ((finBasis ℝ ↥(space n)) i)

def rowFunctional (L : Leg n) : Dual ℝ ↥(space n) :=
  ((innerSL ℝ (outgoing L)).comp (fderiv ℝ (displacement L) 0)).toLinearMap

theorem rates_iff (hn : 3 ≤ n) (L M : Leg n) :
    rates L = rates M ↔ ∀ x, pairing L x = pairing M x := by
  constructor
  · intro h
    have he : rowFunctional L = rowFunctional M := by
      apply (finBasis ℝ ↥(space n)).ext
      intro i
      have hh := congrFun h i
      rw [rates,rates,scalar_rate hn,scalar_rate hn] at hh
      exact hh
    exact fun x => LinearMap.congr_fun he x
  · intro h
    funext i
    rw [rates,rates,scalar_rate hn,scalar_rate hn,h]

end Polygon.Transfer.Shear.Core

