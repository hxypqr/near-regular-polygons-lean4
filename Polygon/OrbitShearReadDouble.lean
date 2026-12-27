import Polygon.OrbitShearReadFold

/-! # Retaining both possible initial changes of tile at a pointed room -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Billiard RegularTiles
variable {n : ℕ} [NeZero n]

def FirstEdge (n j : ℕ) [NeZero n] (a : Bool) (F : Room) (i k : Fin n) (s : ℝ) :=
  F.wall n j a s 0 = point i 0 ∧
  ∀ r : ℝ, 0 < r → r < 1 → F.wall n j a s r ∈ Billiard.edge 0 k

def Launched (n j : ℕ) [NeZero n] (a : Bool) (F : Room) (i : Fin n)
    (x z : ℝ) (v : Plane) : Prop :=
  v = F.speed x z ∨
    ∃ (k : Fin n) (s : ℝ), switch s ∧ FirstEdge n j a F i k s ∧
      (v = reflect 0 k (F.speed x z) ∨
        ∃ (G : Room) (l : Fin n), Has n j (!a) G ∧
          (∀ p q, reflect 0 k (F.speed p q) = G.speed p q) ∧
          FirstEdge n j (!a) G i l s ∧ v = reflect 0 l (G.speed x z))

def DoubleFold (n : ℕ) [NeZero n] (K : Body) : Prop :=
  ∀ {P : Itinerary n} {j : ℕ} {a : Bool} {F : Room} {u x z : ℝ} {i : Fin n},
    Has n j a F → |u| = half n j a → F.locate 0 u = point i 0 →
    P.first.j = j → P.first.left = a → P.first.u = u →
    0 < x → P.casts x z →
      ∃ M : Leg n, M.start = i ∧ (M.word = [] ∨ Trajectory K M 0) ∧
        Launched n j a F i x z (outgoing M)

end Polygon.Transfer.Shear.Axis.Strips

