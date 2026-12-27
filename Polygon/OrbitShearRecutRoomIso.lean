import Polygon.OrbitShearRecutRooms

/-! # Orientation changes of the strip coordinates -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Room
open Real OrbitMark DihedralGroup Core
variable {n : ℕ} [NeZero n]

def opposite (F : Room) (w : ℝ) : Room := ⟨F.o + w • F.X,-F.X,-F.Y⟩

def image (F : Room) (g : DihedralGroup n) : Room :=
  ⟨ortho g F.o,ortho g F.X,ortho g F.Y⟩

lemma opposite_locate (F : Room) (w u v : ℝ) :
    (F.opposite w).locate u v = F.locate (w-u) (-v) := by
  simp only [opposite,locate]
  module

lemma image_locate (F : Room) (g : DihedralGroup n) (u v : ℝ) :
    (F.image g).locate u v = ortho g (F.locate u v) := by
  simp [image,locate]

lemma image_speed (F : Room) (g : DihedralGroup n) (x y : ℝ) :
    (F.image g).speed x y = ortho g (F.speed x y) := by
  simp [image,speed]

lemma opposite_twice (F : Room) (w : ℝ) : (F.opposite w).opposite w = F := by
  simp [opposite]

lemma opposite_image (F : Room) (w : ℝ) (g : DihedralGroup n) :
    (F.opposite w).image g = (F.image g).opposite w := by
  simp [opposite,image]

lemma image_mul (F : Room) (g h : DihedralGroup n) :
    (F.image h).image g = F.image (g*h) := by
  simp [image,ortho_mul]

def mirror (i : Fin n) : DihedralGroup n := sr (ZMod.finEquiv n (-(i+i+1)))

lemma mirror_ortho (i : Fin n) (p : Plane) : ortho (mirror i) p = Core.flip i p := by
  simp [mirror,ortho,posIdx,Core.flip,reflected_shift]

def neighbor (F : Room) (w : ℝ) (i : Fin n) := (F.opposite w).image (mirror i)

lemma neighbor_locate (F : Room) (w u v : ℝ) (i : Fin n) :
    (F.neighbor w i).locate u v = Core.flip i (F.locate (w-u) (-v)) := by
  rw [neighbor,image_locate,opposite_locate,mirror_ortho]

lemma neighbor_speed (hn : 5 ≤ n) (F : Room) (w x y : ℝ) (i : Fin n) :
    Billiard.reflect 0 i (F.speed x y) = (F.neighbor w i).speed x y := by
  have hb : Billiard.reflect 0 i (F.speed x y) = beam i 0 (F.speed x y) := by
    rw [Billiard.reflect,beam]
    simp
  rw [hb,beam_base hn,neighbor,image_speed,mirror_ortho]
  simp [opposite,speed,add_comm]

end Polygon.Transfer.Shear.Axis.Strips.Room

