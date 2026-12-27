import Polygon.OrbitUnfoldIndices

/-! # Reflection changes the image label at the moving shape -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

lemma sign_left (e : Bool) (a : Beam.Image) : Beam.sign (left e a) = -Beam.sign a := by
  rcases a with ⟨b,j⟩
  cases b <;> simp [Beam.sign,left]

lemma sign_right (e : Bool) (a : Beam.Image) : Beam.sign (right e a) = -Beam.sign a := by
  rcases a with ⟨b,j⟩
  cases b <;> simp [Beam.sign,right]

lemma mir (z : space n) (i : Fin n) (e : Bool) (x : Plane) :
    Wall.mirror z i e x = reflectSide (Wall.side i e) z x := rfl

lemma twice (z : space n) (i : Fin n) (x : Plane) :
    reflectSide i z (reflectSide i z x) = x := bounce_twice _ _ _

set_option maxHeartbeats 900000
lemma left_path (ha : valid a) (hb : valid (left e a)) (z : space n) (i : Fin n) (y : Plane) :
    Path.iso z (imageWord i (left e a).1 (left e a).2).reverse y =
    mirror z i e (Path.iso z (imageWord i a.1 a.2).reverse y) := by
  rcases a with ⟨b,j⟩
  have hj : j = 0 ∨ j = 1 ∨ j = -1 := by
    rcases ha with h|h
    · exact h.2
    exact h.2.imp_right Or.inr
  rcases hj with rfl|rfl|rfl <;> cases b <;> cases e <;>
    simp [valid,left] at ha hb <;>
    simp [left,imageWord,mir,Wall.side,Path.iso_move,Shear.move,twice]

lemma right_path (ha : valid a) (hb : valid (right e a)) (z : space n) (i : Fin n) (y : Plane) :
    Path.iso z (imageWord i (right e a).1 (right e a).2).reverse (mirror z i e y) =
    Path.iso z (imageWord i a.1 a.2).reverse y := by
  rcases a with ⟨b,j⟩
  have hj : j = 0 ∨ j = 1 ∨ j = -1 := by
    rcases ha with h|h
    · exact h.2
    exact h.2.imp_right Or.inr
  rcases hj with rfl|rfl|rfl <;> cases b <;> cases e <;>
    simp [valid,right] at ha hb <;>
    simp [right,imageWord,mir,Wall.side,Path.iso_move,Shear.move,twice]

lemma Endpoints.trail_left (H : Endpoints K L) (he : L.start ∈ edge 0 (side L.edge e))
    (ha : a ∈ L.images) (z : space n) (x y : Plane) :
    trail L.edge z (mirror z L.edge e x) y (left e a).1 (left e a).2 =
    trail L.edge z x y a.1 a.2 := by
  rw [trail,trail,left_path (H.valid_image ha) (H.valid_image (H.left_mem he ha)),IsometryEquiv.dist_eq]

lemma Endpoints.trail_right (H : Endpoints K L) (he : L.stop ∈ edge 0 (side L.edge e))
    (ha : a ∈ L.images) (z : space n) (x y : Plane) :
    trail L.edge z x (mirror z L.edge e y) (right e a).1 (right e a).2 =
    trail L.edge z x y a.1 a.2 := by
  rw [trail,trail,right_path (H.valid_image ha) (H.valid_image (H.right_mem he ha))]

end Polygon.Transfer.NormalForm.Sectors.Unfold
