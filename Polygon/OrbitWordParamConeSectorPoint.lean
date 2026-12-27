import Polygon.OrbitWordParamConePolar
import Polygon.OrbitWordParamConeAngularSymmetry
import Polygon.OrbitSectorRays

/-! # Matching the azimuth of the heat and wave sectors to the unfolded ray angles -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Tangential
open Hexagon.Packet Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}

/-- The fan's polar chart counts from the preceding side, the diffraction
factor from the following side. These coordinates add up to the opening. -/
theorem ray_angle (G : Tail.Fan.NormalData K z) (i : Fin n) (v : Plane)
    (hv : frame (theta z i) v ∈ Sector.cone (Tail.Fan.delta z i)) :
    InnerProductGeometry.angle (movedSide (i+1) z) v =
      Cone.opening (i+1) z - Sector.azimuth (frame (theta z i) v) := by
  have hd := G.gap i
  obtain ⟨p,hp,hp'⟩ := Sector.point_onto hd hv
  have ha : 0 < p.1 := hp.1.1
  have hb : p.1 < π - Tail.Fan.delta z i := hp.1.2
  have hu : 0 < p.2 := hp.2
  have hm : ‖v‖ = √p.2 := by
    rw [← (frame (theta z i)).norm_map v,← hp']
    exact (sqrt_sq (norm_nonneg _)).symm.trans (congrArg sqrt (Sector.point_norm _ hu.le))
  have he : tangent (theta z i + Tail.Fan.delta z i) = tangent (theta z (i+1)) := by
    rcases G.adjacent i with h|h
    · rw [h]
    rw [h]
    ext1 v
    simp only [tangent,face,LinearMap.coe_mk,AddHom.coe_mk,cos_add_pi_div_two,
      sin_add_pi_div_two,sin_add_two_pi,cos_add_two_pi]
  have ht : tangent (theta z (i+1)) v = -(√p.2 * cos (Tail.Fan.delta z i + p.1)) := by
    rw [← he,tangent,add_assoc,← Region.face_frame,← hp',Sector.face_point,
      show Tail.Fan.delta z i + π/2 + p.1 = (Tail.Fan.delta z i+p.1)+π/2 by ring,
      sin_add_pi_div_two]
  have hl : 0 < ‖chord z (i+1)‖ :=
    (G.side_pos _).trans_eq ((G.length _).symm.trans (chord_tangent G _))
  change InnerProductGeometry.angle (chord z (i+1)) v = _
  rw [InnerProductGeometry.angle,frame_pair (theta z (i+1)),chord_face G,zero_mul,add_zero,
    chord_tangent G,ht,hm,← hp',Sector.point_azimuth ⟨ha.le,by linarith [hd.1]⟩ hu,
    opening_eq G,sub_sub]
  have hh : ‖chord z (i+1)‖ * -(√p.2 * cos (Tail.Fan.delta z i + p.1)) /
      (‖chord z (i+1)‖ * √p.2) = cos (π - (Tail.Fan.delta z i+p.1)) := by
    rw [cos_pi_sub]
    have h₁ := hl.ne'
    have h₂ := (sqrt_pos_of_pos hu).ne'
    field_simp
  rw [hh,arccos_cos (by linarith) (by linarith [hd.1])]

theorem pulse_angle (G : Tail.Fan.NormalData K z) (i : Fin n) (v w : Plane)
    (hv : frame (theta z i) v ∈ Sector.cone (Tail.Fan.delta z i))
    (hw : frame (theta z i) w ∈ Sector.cone (Tail.Fan.delta z i))
    (g : Cone.Gate) (e : Bool) (r s h p : ℝ) :
    g.moving (Cone.opening (i+1) z,
      Cone.signedAngle (InnerProductGeometry.angle (movedSide (i+1) z) v)
        (InnerProductGeometry.angle (movedSide (i+1) z) w) e) r s h p =
    g.moving (π - Tail.Fan.delta z i,
      Cone.signedAngle (Sector.azimuth (frame (theta z i) v))
        (Sector.azimuth (frame (theta z i) w)) e) r s h p := by
  rw [ray_angle G _ _ hv,ray_angle G _ _ hw,opening_eq G]
  exact g.reverse _ _ _ (sub_pos.mpr (G.gap i).2) _ _ _ _ _

end Polygon.Transfer.NormalForm.Sectors
