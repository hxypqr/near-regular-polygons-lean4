import Polygon.OrbitSquareCoordPerimeter
import Polygon.OrbitSquareCoordPaper
import Polygon.OrbitSquareQuadratic
import Polygon.OrbitTriangleConnection

/-! # The seven physical square coordinates and the two geometric rows -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open Low OrbitMark CornerRate
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {ι : Type} [Fintype ι] {R : Body}

theorem coordinates (A : Invariants 4 ι) :
    Coordinates A (paperEquiv A) areaShift gramB gramZ gramU gramV :=
  paper_rows A

theorem geometry (hn : 3 ≤ 4) (hR : Regular 4 R) (A : Invariants 4 ι) :
    ∃ (T : Directions Slice ι 4) (l : ℝ) (p : Fin 5 → ℝ), Computes A T ∧
      (∀ i, Nonempty (Straight realLaw hn hR (T.dir i) (11/20) (Tail.arcBound hn hR))) ∧
      paperEquiv A Square.areaRow = areaRow T hn hR ∧
      paperEquiv A (Square.perimeterRow l p) = lengthRow T hn hR := by
  obtain ⟨T,hT,hs⟩ := short_tests A (Tail.marked_arcs hn hR)
  obtain ⟨l,p,hp⟩ := perimeter_row A hn hR hT
  exact ⟨T,l,p,hT,hs,area_row A hn hR hT,hp⟩

end OrbitFactor.Quad.Physical
end Polygon
