import Polygon.TailPhysicalSpace
import Polygon.TailComplexMap
import Polygon.TailAffine

/-! # Concrete triangular blocks
The restrictions act on the zero extension and its two weak partial
derivatives. Boundary representatives in L² do not enter the definitions. -/
noncomputable section
namespace Polygon.Tail.Physical
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n]

def cell (i : Fin n) := convexHull ℝ ({0,vertex n i,vertex n (i+1)} : Set Plane)
abbrev OnCell (i : Fin n) := Lp ℝ 2 (volume.restrict (cell i))
def restrict (i : Fin n) : M →L[ℝ] OnCell i :=
  LpToLpRestrictCLM Plane ℝ ℝ volume 2 (cell i)

def derivative (R : Body) (i : Fin n) (d : Fin 2) : H R →L[ℝ] OnCell i :=
  let gradient : H R →L[ℝ] Strict.Vector := (Capacity.Dirichlet.space R).subtypeL.comp
    (Capacity.Dirichlet.domain R R).subtypeL
  let coord : Strict.Vector →L[ℝ] M := (EuclideanSpace.proj d).compLpL 2 volume
  (restrict i).comp (coord.comp gradient)

def assemble {X Y Z : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (x y : X →L[ℝ] Z) (m : Y →L[ℝ] Z) : Fan.Block (CX X) (CX Y) :=
  { xx := CX.lift ((adjoint x).comp x)
    xy := CX.lift ((adjoint x).comp y + (adjoint y).comp x)
    yy := CX.lift ((adjoint y).comp y)
    mass := CX.lift ((adjoint m).comp m) }

def block (R : Body) (i : Fin n) : Fan.Block (CX (H R)) (CX M) :=
  @assemble (H R) M (OnCell i) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R))
    (Capacity.Dirichlet.domainComplete R R) _ _ _ _ _ _
    (derivative R i 0) (derivative R i 1) (restrict i)

end Polygon.Tail.Physical
