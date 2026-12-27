import Polygon.OrbitHexGradedD1
import Polygon.OrbitHexGradedD2
import Polygon.OrbitHexGradedD3
import Polygon.OrbitHexGradedD4
import Polygon.OrbitHexGradedD5
import Polygon.OrbitHexGradedD6

/-! The thirty-eight lexicographic representatives in the six degrees. -/
namespace Polygon.Hexagon.Graded

def reps : Fin 6 → List W := ![reps1,reps2,reps3,reps4,reps5,reps6]

lemma size (i : Fin 6) : (reps i).length = width i := by fin_cases i <;> decide

def rep (i : Fin 6) (j : Fin (width i)) : W := (reps i).get (j.cast (size i).symm)

lemma rep_mem {i : Fin 6} {m : W} (hm : m ∈ reps i) : m ∈ Set.range (rep i) := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
  exact ⟨j.cast (size i),hj⟩

lemma certified (i : Fin 6) (j : Var) : ∀ m ∈ block i.val j, ∃ c, check (reps i) m c = true := by
  fin_cases i
  · exact checked1 j
  · exact checked2 j
  · exact checked3 j
  · exact checked4 j
  · exact checked5 j
  · exact checked6 j

lemma representative_correct (i : Fin 6) (j : Fin (width i)) :
    (rep i j).length = i.val+1 ∧ weight (rep i j) = 0 := by
  revert j
  fin_cases i <;> decide +kernel

end Polygon.Hexagon.Graded

