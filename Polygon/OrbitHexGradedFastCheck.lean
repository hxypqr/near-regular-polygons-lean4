import Polygon.OrbitHexGradedFast
import Polygon.OrbitHexGradedResidues

/-! Direct kernel checks for all 216 residues on the two families. -/
namespace Polygon.Hexagon.Graded.Fast

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def valid (j : Fin 12) : Prop :=
  ∀ (o : Bool) (k : Var), read j o (if positive k then wt k else -wt k) (positive k) = residue j o k

lemma test0 : valid 0 := by unfold valid; decide +kernel
lemma test1 : valid 1 := by unfold valid; decide +kernel
lemma test2 : valid 2 := by unfold valid; decide +kernel
lemma test3 : valid 3 := by unfold valid; decide +kernel
lemma test4 : valid 4 := by unfold valid; decide +kernel
lemma test5 : valid 5 := by unfold valid; decide +kernel
lemma test6 : valid 6 := by unfold valid; decide +kernel
lemma test7 : valid 7 := by unfold valid; decide +kernel
lemma test8 : valid 8 := by unfold valid; decide +kernel
lemma test9 : valid 9 := by unfold valid; decide +kernel
lemma test10 : valid 10 := by unfold valid; decide +kernel
lemma test11 : valid 11 := by unfold valid; decide +kernel

theorem verified (j : Fin 12) : valid j := by
  fin_cases j
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11

end Polygon.Hexagon.Graded.Fast

