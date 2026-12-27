import Polygon.OrbitRouteWallSigned
import Polygon.OrbitActualCycles

/-! # The actual image permutations at either end of a leg

The angle at a reference side determines an involution on Sommerfeld
indices. Visibility is preserved even at a double wall hit. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

def left (e : Bool) (a : Beam.Image) : Beam.Image :=
  ⟨!a.1, if e then -1 - a.2 else -a.2⟩

def right (f : Bool) (a : Beam.Image) : Beam.Image :=
  ⟨!a.1, if f then if a.1 then a.2+1 else a.2-1 else a.2⟩

lemma left_left (e : Bool) : Function.Involutive (left e) := by
  rintro ⟨b,j⟩
  cases e <;> cases b <;> simp [left]

lemma right_right (f : Bool) : Function.Involutive (right f) := by
  rintro ⟨b,j⟩
  cases f <;> cases b <;> simp [right]

lemma on_wall (G : Tail.Fan.NormalData K z) (hx : x ∈ K.pts)
    (hx' : centerFrame z i x ≠ 0) (he : x ∈ edge z (side i e)) :
    Sector.azimuth (centerFrame z i x) = if e then π - Tail.Fan.delta z i else 0 := by
  have h := mirror_coord (i:=i) G e x
  rw [show mirror z i e x = x from reflect_fixed he,(regular_point G e hx hx').2] at h
  cases e <;> simp [turnBack] at h ⊢ <;> linarith

def rays (L : Beam n) (a : Beam.Image) := readings L.edge L.start L.stop 0 a.1

lemma left_angle (G : Tail.Fan.NormalData K (0:space n)) (hx : L.start ∈ K.pts)
    (hx' : centerFrame 0 L.edge L.start ≠ 0) (he : L.start ∈ edge 0 (side L.edge e))
    (a : Beam.Image) :
    angleAt (rays L (left e a)) (left e a).2 = -angleAt (rays L a) a.2 := by
  have h := on_wall G hx hx' he
  rcases a with ⟨b,j⟩
  cases e <;> cases b <;> simp [angleAt,rays,left,readings,physicalRays,signedAngle,h] <;> ring

lemma right_angle (G : Tail.Fan.NormalData K (0:space n)) (hy : L.stop ∈ K.pts)
    (hy' : centerFrame 0 L.edge L.stop ≠ 0) (hf : L.stop ∈ edge 0 (side L.edge f))
    (a : Beam.Image) :
    angleAt (rays L (right f a)) (right f a).2 = angleAt (rays L a) a.2 := by
  have h := on_wall G hy hy' hf
  rcases a with ⟨b,j⟩
  cases f <;> cases b <;> simp [angleAt,rays,right,readings,physicalRays,signedAngle,h] <;> ring

lemma mem_iff (G : Tail.Fan.NormalData K (0:space n)) (L : Beam n) (a : Beam.Image) :
    a ∈ L.images ↔ visible (rays L a) a.2 ∧ distanceAt (rays L a) a.2 = L.time := by
  simp only [Beam.images,Finset.mem_sigma,Finset.mem_univ,true_and]
  exact mem_arrivals (x:=rays L a) (sub_pos.mpr (G.gap L.edge).2) _

structure Endpoints (K : Body) (L : Beam n) : Prop where
  high : 5 ≤ n
  data : Tail.Fan.NormalData K (0:space n)
  start : L.start ∈ K.pts
  stop : L.stop ∈ K.pts
  hs : centerFrame 0 L.edge L.start ≠ 0
  ht : centerFrame 0 L.edge L.stop ≠ 0

def valid (a : Beam.Image) :=
  (a.1 = false ∧ (a.2 = 0 ∨ a.2 = 1 ∨ a.2 = -1)) ∨
    (a.1 = true ∧ (a.2 = 0 ∨ a.2 = -1))

lemma Endpoints.valid_image (H : Endpoints K L) (ha : a ∈ L.images) : valid a := by
  exact obtuse_closed ⟨(H.data.gap L.edge).1,obtuse_zero H.high L.edge⟩
    (closed_reading H.data L.edge H.start H.hs).1
    (closed_reading H.data L.edge H.stop H.ht).1 ((mem_iff H.data L a).mp ha).1.le

lemma Endpoints.left_mem (H : Endpoints K L) (he : L.start ∈ edge 0 (side L.edge e))
    (ha : a ∈ L.images) : left e a ∈ L.images := by
  rw [mem_iff H.data] at ha ⊢
  have h := left_angle H.data H.start H.hs he a
  simp only [visible,distanceAt,Sector.imageDistance,h,abs_neg,cos_neg] at *
  exact ha

lemma Endpoints.right_mem (H : Endpoints K L) (hf : L.stop ∈ edge 0 (side L.edge f))
    (ha : a ∈ L.images) : right f a ∈ L.images := by
  rw [mem_iff H.data] at ha ⊢
  have h := right_angle H.data H.stop H.ht hf a
  simp only [visible,distanceAt,h]
  exact ha

end Polygon.Transfer.NormalForm.Sectors.Unfold
