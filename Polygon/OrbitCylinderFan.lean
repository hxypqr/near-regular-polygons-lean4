import Polygon.OrbitCylinderAmbiguity
import Polygon.OrbitShearOrbitAtlas
import Polygon.ConvexCylinderPropagation

/-! # Fixing the atlas and the coordinates of the physical integer tests -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Axis Real OrbitMark Order
variable {n m : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
  {h₅ : 5 ≤ n} {h₆ : n ≠ 6}

/-- A completely specified family of tests. Its only analytic requirement
is on the traces at isolated positive integer selections. -/
def FanTests (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hn : 3 ≤ n) (hR : Regular n R) :=
  TraceTests (canonical h₅).edgePictures h₅ h₆ (canonical_reflects h₅) hn hR

theorem FanTests.input (h : FanTests h₅ h₆ hn hR) : CylinderData h₅ h₆ hn hR :=
  ⟨canonical h₅,_,(canonical h₅).edgePictures,canonical_reflects h₅,h⟩

theorem FanTests.catalogs (h : FanTests h₅ h₆ hn hR) : TwistCatalogs hn hR :=
  h.input.catalogs

namespace Layout
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)

def sample := T.rowLabels (canonical h₅).edgePictures h₅ h₆ (canonical_reflects h₅)

theorem possible_bearing (i : Fin m) {a : ℕ} (ha : 0 < a)
    (hi : (T.sample h₅ h₆ i).isolated a)
    {p : Piece n} (hp : (canonical h₅).available p)
    (he : p.len = (T.sample h₅ h₆ i).len a) :
    p.rest = [] ∧
    ∃ k : ℤ, bearing p.start = k * (π/n) + shiftAngle n (T.chord i) a (T.b i) ∨
             bearing p.start = k * (π/n) - shiftAngle n (T.chord i) a (T.b i) := by
  let L := T.sample h₅ h₆ i
  have hl := (L.root h₅ a).1
  have h := (L.fits a ha).square h₅ L.winding
  have hx := (signed_coords h₅ ha L.positive hl h).1
  have hu : (T.target i).x = dx (shiftAngle n (T.chord i) a (T.b i)) (L.len a) :=
    (T.matched i).1.trans hx
  exact Atlas.isolated_bearing (D:=canonical h₅) (a:=2*n*a) hl he hu (hi p hp he)

end Layout
end Polygon.Transfer.Shear.Core

