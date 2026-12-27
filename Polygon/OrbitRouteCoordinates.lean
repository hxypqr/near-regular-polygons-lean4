import Polygon.OrbitRouteBoundary
import Polygon.OrbitRouteRayCross

/-! # Signed ray coordinates at the two bounding walls of a sector -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Tail.Fan OrbitMark OrbitFactor CornerRate Tangential
open Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n}
    {p : Plane} {α r : ℝ}

def OnRay (z : space n) (i : Fin n) (p : Plane) (α : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ centerFrame z i p = Sector.point α (r^2)

lemma OnRay.physical (G : Tail.Fan.NormalData K z) (hp : p ∈ K.pts)
    (h : centerFrame z i p ≠ 0) :
    OnRay z i p (Sector.azimuth (centerFrame z i p)) :=
  ⟨_,norm_pos_iff.mpr h,(closed_reading G i hp h).2⟩

lemma OnRay.left (G : Tail.Fan.NormalData K z) (h : OnRay z i p α) :
    OnRay z i (reflectSide i z p) (-α) := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r,hr,local_left G i he⟩

lemma OnRay.right (G : Tail.Fan.NormalData K z) (h : OnRay z i p α) :
    OnRay z i (reflectSide (i+1) z p) (2*(π - Tail.Fan.delta z i) - α) := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r,hr,local_right G i he⟩

lemma aligned_coords (G : Tail.Fan.NormalData K z) (i : Fin n) (p : Plane) :
    face (Tail.Fan.delta z i) (centerFrame z i p) =
      face (theta z (i+1)) (p-point (i+1) z) ∧
    tangent (Tail.Fan.delta z i) (centerFrame z i p) =
      tangent (theta z (i+1)) (p-point (i+1) z) := by
  rw [centerFrame,Region.polarFrame,tangent,tangent,Region.face_frame,Region.face_frame,←add_assoc]
  rcases G.adjacent i with he|he
  · rw [he];exact ⟨rfl,rfl⟩
  rw [he,add_right_comm (theta z (i+1))]
  simp [face]

lemma base_coords (z : space n) (i : Fin n) (p : Plane) :
    face 0 (centerFrame z i p) = face (theta z i) (p-point (i+1) z) ∧
    tangent 0 (centerFrame z i p) = tangent (theta z i) (p-point (i+1) z) := by
  rw [centerFrame,Region.polarFrame,tangent,tangent,Region.face_frame,Region.face_frame,
    zero_add,add_zero]
  exact ⟨rfl,rfl⟩

lemma point_tangent (δ α u : ℝ) : tangent δ (Sector.point α u) = -(sqrt u*cos (δ+α)) := by
  rw [tangent,Sector.face_point,add_right_comm,sin_add_pi_div_two]

lemma OnRay.lower (h : OnRay z i p α) :
    ∃ r : ℝ, 0 < r ∧ face (theta z i) (p-point (i+1) z) = -(r*sin α) ∧
      tangent (theta z i) (p-point (i+1) z) = -(r*cos α) := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r,hr,?_⟩
  rw [←(base_coords z i p).1,←(base_coords z i p).2,he,Sector.face_point,
    point_tangent,sqrt_sq hr.le,zero_add]
  exact ⟨rfl,rfl⟩

lemma OnRay.upper (G : Tail.Fan.NormalData K z) (h : OnRay z i p α) :
    ∃ r : ℝ, 0 < r ∧
      face (theta z (i+1)) (p-point (i+1) z) = -(r*sin (π-Tail.Fan.delta z i-α)) ∧
      (-tangent (theta z (i+1))) (p-point (i+1) z) = -(r*cos (π-Tail.Fan.delta z i-α)) := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r,hr,?_⟩
  rw [LinearMap.neg_apply,←(aligned_coords G i p).1,←(aligned_coords G i p).2,he,
    Sector.face_point,point_tangent,sqrt_sq hr.le,sub_sub,sin_pi_sub,cos_pi_sub,mul_neg]
  exact ⟨rfl,rfl⟩

lemma OnRay.base (hf : face (theta z i) (p-point (i+1) z) = 0)
    (ht : tangent (theta z i) (p-point (i+1) z) < 0) : OnRay z i p 0 := by
  let r := -tangent (theta z i) (p-point (i+1) z)
  have hr : 0 < r := neg_pos.mpr ht
  refine ⟨r,hr,polar_unique 0 ?_ ?_⟩
  · rw [(base_coords z i p).1,hf,Sector.face_point,zero_add,sin_zero,mul_zero,neg_zero]
  · rw [(base_coords z i p).2,point_tangent,zero_add,cos_zero,mul_one,sqrt_sq hr.le]
    exact (neg_neg _).symm

lemma OnRay.top (G : Tail.Fan.NormalData K z)
    (hf : face (theta z (i+1)) (p-point (i+1) z) = 0)
    (ht : (-tangent (theta z (i+1))) (p-point (i+1) z) < 0) :
    OnRay z i p (π-Tail.Fan.delta z i) := by
  rw [LinearMap.neg_apply,neg_neg_iff_pos] at ht
  refine ⟨_,ht,polar_unique (Tail.Fan.delta z i) ?_ ?_⟩
  · rw [(aligned_coords G i p).1,hf,Sector.face_point,add_sub_cancel,sin_pi,mul_zero,neg_zero]
  · rw [(aligned_coords G i p).2,point_tangent,add_sub_cancel,cos_pi,
      sqrt_sq ht.le,mul_neg_one,neg_neg]

end Polygon.Transfer.NormalForm.Sectors
