import Polygon.OrbitWordParamConeRegion
import Polygon.OrbitHexWaveRegionNormals

/-! # The marked sector has precisely the opening used by the sampled front -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Tangential
open Hexagon.Packet Hexagon.Packet.Spectral

variable {n : ℕ} [NeZero n] {z : space n} {K : Body}

lemma frame_pair (a : ℝ) (x y : Plane) :
    inner ℝ x y = tangent a x * tangent a y + face a x * face a y := by
  have hh := frame_norm a (x+y)
  rw [map_add,map_add,norm_add_sq_real] at hh
  linarith only [hh,frame_norm a x,frame_norm a y]

lemma chord_face (G : Tail.Fan.NormalData K z) (i : Fin n) :
    face (theta z i) (chord z i) = 0 := by
  rw [chord,map_sub,(G.ends i).1,(G.ends i).2,sub_self]

lemma chord_tangent (G : Tail.Fan.NormalData K z) (i : Fin n) :
    tangent (theta z i) (chord z i) = ‖chord z i‖ := by
  rw [G.length,dist_comm,dist_eq_norm]
  rfl

lemma chord_next (G : Tail.Fan.NormalData K z) (i : Fin n) :
    tangent (theta z (i+1)) (chord z i) =
      ‖chord z i‖ * cos (Tail.Fan.delta z i) := by
  have he : tangent (theta z i + Tail.Fan.delta z i) = tangent (theta z (i+1)) := by
    rcases G.adjacent i with h|h
    · rw [h]
    rw [h]
    ext1 v
    simp only [tangent,face,LinearMap.coe_mk,AddHom.coe_mk,cos_add_pi_div_two,
      sin_add_pi_div_two,sin_add_two_pi,cos_add_two_pi]
  rw [← he,tangent,add_assoc,turn_right,chord_tangent G,chord_face G,
    sin_add_pi_div_two,zero_mul,add_zero]

theorem opening_eq (G : Tail.Fan.NormalData K z) (i : Fin n) :
    Cone.opening (i+1) z = π - Tail.Fan.delta z i := by
  have hl (j) : 0 < ‖chord z j‖ :=
    (G.side_pos j).trans_eq ((G.length j).symm.trans (chord_tangent G j))
  have hp := G.gap i
  rw [Cone.opening,add_sub_cancel_right]
  change InnerProductGeometry.angle (chord z (i+1)) (-chord z i) = _
  rw [InnerProductGeometry.angle,inner_neg_right,norm_neg,frame_pair (theta z (i+1)),
    chord_tangent G,chord_next G,chord_face G,zero_mul,add_zero]
  have he : -(‖chord z (i+1)‖ * (‖chord z i‖ * cos (Tail.Fan.delta z i))) /
      (‖chord z (i+1)‖ * ‖chord z i‖) = cos (π - Tail.Fan.delta z i) := by
    rw [cos_pi_sub]
    have h₁ := (hl i).ne'
    have h₂ := (hl (i+1)).ne'
    field_simp
  rw [he,arccos_cos (sub_nonneg.mpr hp.2.le) (sub_le_self _ hp.1.le)]

lemma line_face (G : Tail.Fan.NormalData K z) (i : Fin n) (x : Plane) :
    OrientedHull.line (displaced z) i x =
      face (theta z i) x / CornerRate.support K.pts (theta z i) := by
  let L := tangent (theta z i) (chord z i)
  have hL : 0 < L := (G.side_pos i).trans_eq (G.length i).symm
  have he (y) : face (theta z i) y * L =
      Selection.wedge (displaced z i) y + Selection.wedge y (displaced z (i+1)) := by
    have hd (a : ℝ) (x y : Plane) :
        face a x * tangent a y - tangent a x * face a y = Selection.wedge x y := by
      simp only [Selection.wedge,tangent,face,LinearMap.coe_mk,AddHom.coe_mk,
        cos_add_pi_div_two,sin_add_pi_div_two]
      linear_combination (x 0 * y 1 - x 1 * y 0) * sin_sq_add_cos_sq a
    have h := hd (theta z i) y (chord z i)
    rw [chord_face G,mul_zero,sub_zero] at h
    refine h.trans ?_
    simp only [chord,Selection.wedge,PiLp.sub_apply]
    ring
  have hd := he (displaced z i)
  rw [(G.ends i).1,show Selection.wedge (displaced z i) (displaced z i) = 0 from
    by unfold Selection.wedge;ring,zero_add] at hd
  simp only [OrientedHull.line,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← he,← hd,mul_div_mul_right _ _ hL.ne']

theorem shape (G : Tail.Fan.NormalData K z) (i : Fin n) (x : Plane) :
    x ∈ interior (sector (displaced z) i).pts ↔
      Region.polarFrame (theta z i) (point (i+1) z) x ∈
        Sector.cone (π - Cone.opening (i+1) z) := by
  have he (j : Fin n) : {x | OrientedHull.line (displaced z) j x ≤ 1} =
      {x | face (theta z j) x ≤ CornerRate.support K.pts (theta z j)} := by
    ext y
    simp only [mem_setOf_eq,line_face G,div_le_one (G.positive j)]
  rw [opening_eq G,sub_sub_cancel]
  change x ∈ interior ({x | OrientedHull.line (displaced z) i x ≤ 1} ∩
    {x | OrientedHull.line (displaced z) (i+1) x ≤ 1}) ↔
      Region.polarFrame (theta z i) (displaced z (i+1)) x ∈ Sector.cone (Tail.Fan.delta z i)
  rw [he,he,interior_inter,Region.strict_half,Region.strict_half]
  simp only [Sector.cone,mem_inter_iff,mem_setOf_eq,Region.polarFrame,Region.face_frame,add_zero,
    G.order.forward,G.next,map_sub,(G.ends i).2,(G.ends (i+1)).1,sub_neg]

theorem Setup.polar {k r : ℕ} [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily n r k} {hn : 3 ≤ n} {hR : Regular n R} {hc : Away C}
    (S : Setup hn hR hc B) :
    ∀ᶠ z in 𝓝 (0:space n), ∀ i x,
      x ∈ interior (S.wedgeAt z i).pts ↔
        Region.polarFrame (theta z (S.mesh.edge i)) (point (S.mesh.edge i+1) z) x ∈
          Sector.cone (π - Cone.opening (S.mesh.edge i+1) z) := by
  filter_upwards [Tail.Fan.normal_data hn hR] with z hz i x using Sectors.shape hz (S.mesh.edge i) x

end Polygon.Transfer.NormalForm.Sectors
