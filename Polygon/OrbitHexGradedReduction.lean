import Polygon.OrbitHexGradedGraph
import Polygon.OrbitHexGradedModCheck

/-! From the 216 individual linear coefficients to all 346 entries.
The graph is preserved by the checked signed multinomial sums. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open Concrete OrbitFactor

lemma component_graph (h : Residues) (i : Fin 6) (k : Fin (width i)) (j : Fin 12) (o : Bool) :
    GraphR (component i k (numbers j o)) (componentMod i k (residue j o)) := by
  rw [sparse,componentMod]
  refine GraphR.sum _ (fun t => (GraphR.nat _).mul ((realMod_graph h j o _).mul ?_))
  unfold factor factorMod
  split
  · exact GraphR.int _
  · simpa using GraphR.zero

lemma weight₁_graph (j : Fin 12) : GraphR (w₁ (trials j)) (table₁ j) := by
  unfold GraphR
  rw [← weight₁,← (weights_mod j).1]
  exact Graph.ofLift _

lemma weight₂_graph (j : Fin 12) : GraphR (w₂ (trials j)) (table₂ j) := by
  unfold GraphR
  rw [← weight₂,← (weights_mod j).2]
  exact Graph.ofLift _

theorem numerical (h : Residues) : Specializes numbers := by
  intro i j k
  unfold Compatible
  rw [← mod_all i j k]
  exact GraphR.add ((weight₁_graph _).mul (component_graph h i k _ true))
    ((weight₂_graph _).mul (component_graph h i k _ false))

variable {ι : Type} [Fintype ι] {A : Invariants 6 ι}
    {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

theorem from_residues (hb : Physical.Bounds hn hR) (h : Residues) :
    EntryData hn hR A := finite_data hb (numerical h)

end Polygon.Hexagon.Graded

