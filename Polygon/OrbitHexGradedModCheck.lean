import Polygon.OrbitHexGradedResidues

/-! Kernel evaluation of the six numerical matrices. -/
namespace Polygon.Hexagon.Graded

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def Verified (i : Fin 6) : Prop :=
  ∀ j k, entryMod i j k = matrix (width i) (Hexagon.block i) j k

theorem mod1 : Verified 0 := by unfold Verified; decide +kernel
theorem mod2 : Verified 1 := by unfold Verified; decide +kernel
theorem mod3 : Verified 2 := by unfold Verified; decide +kernel
theorem mod4 : Verified 3 := by unfold Verified; decide +kernel
theorem mod5 : Verified 4 := by unfold Verified; decide +kernel
theorem mod6 : Verified 5 := by unfold Verified; decide +kernel

theorem mod_all (i : Fin 6) : Verified i := by
  fin_cases i
  · exact mod1
  · exact mod2
  · exact mod3
  · exact mod4
  · exact mod5
  · exact mod6

end Polygon.Hexagon.Graded

