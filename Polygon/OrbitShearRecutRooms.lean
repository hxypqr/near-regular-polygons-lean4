import Polygon.OrbitShearRecutLocal
import Polygon.OrbitShearRecutNormalize

/-! # Trapezoid incidence data for the regular tilings

A room is an affine frame for one trapezoid. Its adjacent room above
or below is the one obtained by reflecting at the corresponding side.
The data describe the charts, without specifying a path or its slope. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real Billiard OrbitMark Transfer.Ray
variable {n j : ℕ} {b : Bool}

structure Room where
  o : Plane
  X : Plane
  Y : Plane

namespace Room
def locate (F : Room) (u v : ℝ) := F.o + u • F.X + v • F.Y
def speed (F : Room) (x y : ℝ) := x • F.X + y • F.Y

lemma travel (F : Room) (u v x y t : ℝ) :
    line (F.locate u v) (F.speed x y) t = F.locate (u+t*x) (v+t*y) := by
  unfold locate speed line
  module

def wall (F : Room) (n j : ℕ) (b : Bool) (s r : ℝ) :=
  F.locate (r*width n j) (s*((1-r)*half n j b+r*half n j (!b)))

end Room

variable [NeZero n]

/-- The finite adjacency data. Strip endpoints are registered only at
the marked vertices and no winding or billiard word is supplied. -/
structure Tiling (n : ℕ) [NeZero n] (K : Body) where
  has : ℕ → Bool → Room → Prop
  exists_room : ∀ {j}, j+2 ≤ n → ∀ b, ∃ F, has j b F
  initial : ∀ {j b F u}, has j b F → |u| = half n j b →
    ∃ i : Fin n, F.locate 0 u = point i 0 ∧ ∀ x y, Aligned i (F.speed x y) x y
  final : ∀ {j b F v}, has j b F → |v| = half n j (!b) →
    ∃ i : Fin n, F.locate (width n j) v = point i 0
  left : ∀ {j b F u}, has j b F → |u| ≤ half n j b → F.locate 0 u ∈ K.pts
  right : ∀ {j b F v}, has j b F → |v| ≤ half n j (!b) → F.locate (width n j) v ∈ K.pts
  across : ∀ {j b F u v}, has j b F → |u| ≤ half n j b → |v| ≤ half n j (!b) →
    (|u| < half n j b ∨ |v| < half n j (!b)) →
      clear (0 : space n) (F.locate 0 u) (F.locate (width n j) v)
  adjacent : ∀ {j b F s}, has j b F → switch s →
    ∃ (G : Room) (i : Fin n), has j (!b) G ∧
      (∀ x y, reflect 0 i (F.speed x y) = G.speed x y) ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        F.wall n j b s r = G.wall n j (!b) (-s) r ∧
        F.wall n j b s r ∈ Billiard.edge 0 i ∧
        (∀ u, |u| ≤ half n j b → s*u < half n j b →
          clear (0 : space n) (F.locate 0 u) (F.wall n j b s r)) ∧
        (∀ v, |v| ≤ half n j b → -s*v < half n j b →
          clear (0 : space n) (F.wall n j b s r) (G.locate (width n j) v))
  joins : ∀ {C D : Cell n} {F : Room}, C.follows D → has C.j C.right F →
    ∃ G, has D.j D.left G ∧ F.locate (width n C.j) C.v = G.locate 0 D.u ∧
      ((G.locate 0 D.u ∈ interior K.pts ∧ ∀ x y, F.speed x y = G.speed x y) ∨
        ∃ i : Fin n, G.locate 0 D.u ∈ Billiard.edge 0 i ∧
          ∀ x y, reflect 0 i (F.speed x y) = G.speed x y)

end Polygon.Transfer.Shear.Axis.Strips

