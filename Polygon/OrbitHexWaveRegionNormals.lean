import Polygon.OrbitHexWaveRegionCharts
import Polygon.TailArcNormals
import Polygon.OrbitSectorOpen
import Polygon.CornerRateTrapezoid

/-! Exact centered normal coordinates of the two adjacent half-planes
for a moving hexagon, including the wrap at the last vertex. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Set Tail.Fan OrbitMark OrbitFactor CornerRate Tangential

def polarFrame (a : ℝ) (z x : Plane) := frame a (x-z)

lemma face_frame (a δ : ℝ) (x : Plane) :
    face δ (frame a x) = face (a+δ) x := by
  simp [frame,tangent,face,sin_add,cos_add]
  ring

lemma frame_dist (a : ℝ) (z x y : Plane) :
    dist (polarFrame a z x) (polarFrame a z y) = dist x y := by
  rw [polarFrame,polarFrame,(frame a).isometry.dist_eq,dist_sub_right]

private lemma oriented_det (a : ℝ) (x y : Plane) :
    face a x * tangent a y - tangent a x * face a y = Selection.wedge x y := by
  simp only [Selection.wedge, tangent, face, LinearMap.coe_mk, AddHom.coe_mk,
    cos_add_pi_div_two, sin_add_pi_div_two]
  linear_combination (x 0 * y 1 - x 1 * y 0) * sin_sq_add_cos_sq a

variable {p : space 6} {K : Body} (G : Tail.Fan.NormalData K p)

include G in
lemma side_eq (i : Fin 6) (x : Plane) : OrientedHull.line (displaced p) i x =
    face (theta p i) x / CornerRate.support K.pts (theta p i) := by
  let L := tangent (theta p i) (chord p i)
  have hL : 0 < L := (G.side_pos i).trans_eq (G.length i).symm
  have h₁ : face (theta p i) (chord p i) = 0 := by
    rw [chord,map_sub,(G.ends i).1,(G.ends i).2,sub_self]
  have he (y) : face (theta p i) y * L =
      Selection.wedge (displaced p i) y + Selection.wedge y (displaced p (i+1)) := by
    have h := oriented_det (theta p i) y (chord p i)
    rw [h₁,mul_zero,sub_zero] at h
    refine h.trans ?_
    simp only [chord, Selection.wedge, PiLp.sub_apply]
    ring
  have hd := he (displaced p i)
  rw [(G.ends i).1,show Selection.wedge (displaced p i) (displaced p i) = 0 from
    by unfold Selection.wedge;ring,zero_add] at hd
  simp only [OrientedHull.line,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← he,← hd,mul_div_mul_right _ _ hL.ne']

lemma strict_half (a b : ℝ) :
    interior {x : Plane | face a x ≤ b} = {x | face a x < b} := by
  ext x
  constructor
  · intro hx
    have hs : Function.Surjective (face a) := fun y => ⟨ray y a,by simp [Tangential.eval]⟩
    have hm : MapsTo (face a) {x : Plane | face a x ≤ b} (Iic b) := fun _ h => h
    have h' := ((face a).isOpenMap_of_finiteDimensional hs).mapsTo_interior hm hx
    rw [interior_Iic] at h'
    exact h'
  intro hx
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [(face a).continuous_of_finiteDimensional.continuousAt.eventually
    (gt_mem_nhds (show face a x < b from hx))] with y hy using hy.le

include G in
lemma sector_shape (i : Fin 6) (x : Plane) :
    x ∈ interior (sector (displaced p) i).pts ↔
      polarFrame (theta p i) (displaced p (i+1)) x ∈ Sector.cone (delta p i) := by
  have he (j : Fin 6) : {x | OrientedHull.line (displaced p) j x ≤ 1} =
      {x | face (theta p j) x ≤ CornerRate.support K.pts (theta p j)} := by
    ext y
    simp only [mem_setOf_eq,side_eq G,div_le_one (G.positive j)]
  change x ∈ interior ({x | OrientedHull.line (displaced p) i x ≤ 1} ∩
    {x | OrientedHull.line (displaced p) (i+1) x ≤ 1}) ↔ _
  rw [he,he,interior_inter,strict_half,strict_half]
  simp only [Sector.cone,mem_inter_iff,mem_setOf_eq,polarFrame,face_frame,add_zero,
    G.order.forward,G.next,map_sub,(G.ends i).2,(G.ends (i+1)).1,sub_neg]

end Polygon.Hexagon.Packet.Spectral.Region
