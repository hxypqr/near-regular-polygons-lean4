import Polygon.OrbitCylinderPanels

/-! # The room reached after two successive impacts -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray Core
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F G : Room}
    {s u v x y : ℝ} {i k l : Fin n} {p q : Plane}

def roll (F : Room) (k : Fin n) : Room :=
  ⟨OrbitMark.shift k F.o,OrbitMark.shift k F.X,OrbitMark.shift k F.Y⟩

lemma roll_zero (F : Room) : roll F (0 : Fin n) = F := by
  simp [roll,Core.shift_zero]

omit [NeZero n] in
lemma roll_add (F : Room) (i k : Fin n) : roll (roll F i) k = roll F (i+k) := by
  simp [roll,shift_add,add_comm]

omit [NeZero n] in
lemma roll_locate (F : Room) (k : Fin n) (u v : ℝ) :
    (roll F k).locate u v = OrbitMark.shift k (F.locate u v) := by simp [roll,Room.locate]

lemma Panel.rotate (h : Panel j a F s i) (k : Fin n) :
    Panel j a (roll F k) s (k+i) := by
  rw [Panel,roll_locate,roll_locate]
  rcases h with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact .inl ⟨by rw [hp,shift_vertex],by rw [hq,shift_vertex,add_assoc]⟩
  · exact .inr ⟨by rw [hp,shift_vertex,add_assoc],by rw [hq,shift_vertex]⟩

lemma pair_room (F : Room) (w : ℝ) (i k : Fin n) :
    (F.neighbor w i).neighbor w (i+i-k) = roll F (Core.step i k) := by
  rw [Room.neighbor,Room.neighbor,← Room.opposite_image,Room.opposite_twice]
  simp only [Room.image,Room.mirror_ortho,Core.flip_flip,roll,
    show i+i-k+(i+i-k)-i-i = Core.step i k by unfold Core.step;abel]

end Polygon.Transfer.Shear.Axis.Strips.Wrap
