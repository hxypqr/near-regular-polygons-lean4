import Polygon.OrbitHexWeights

/-! # Modular weights in the twelve trial families -/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete

def table₁ : Fin 12 → ZMod 10009 := ![897,7491,4479,6264,6357,1472,3220,8699,8638,2298,4995,6355]
def table₂ : Fin 12 → ZMod 10009 := ![350,1033,2352,3240,8938,3168,6091,4268,771,8269,6363,1723]

set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

theorem weights_mod (i : Fin 12) :
    reduce (lift₁ i) = table₁ i ∧ reduce (lift₂ i) = table₂ i := by
  rw [reduce₁,reduce₂]
  fin_cases i <;> decide +kernel

theorem weights_nonzero (i : Fin 12) : table₁ i ≠ 0 ∧ table₂ i ≠ 0 := by
  fin_cases i <;> decide

end Hexagon.Concrete
end Polygon
