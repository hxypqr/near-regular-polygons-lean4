import Polygon.OrbitRouteRadialDomain

/-! # Identification of the physical sheet angles, including closed cuts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Tail.Fan
open CornerRate Tangential Cone Cone.Slab
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n}
    {p x y : Plane} {a b : ℝ}

lemma closed_ray_angle (G : Tail.Fan.NormalData K z) (hp : p ∈ K.pts)
    (h : p ≠ point (i+1) z) :
    InnerProductGeometry.angle (movedSide (i+1) z) (p-point (i+1) z) =
      π - Tail.Fan.delta z i - Sector.azimuth (centerFrame z i p) := by
  have hm := frame_nonzero z i h
  obtain ⟨ha,he⟩ := closed_reading G i hp hm
  have ht := (aligned_coords G i p).2.symm
  have hr := norm_pos_iff.mpr hm
  have hn : ‖p-point (i+1) z‖ = ‖centerFrame z i p‖ := by rw [point_lens,dist_eq_norm]
  have hr' := congrArg (tangent (Tail.Fan.delta z i)) he
  rw [point_tangent,sqrt_sq hr.le] at hr'
  have hl : 0 < ‖chord z (i+1)‖ :=
    (G.side_pos _).trans_eq ((G.length _).symm.trans (chord_tangent G _))
  change InnerProductGeometry.angle (chord z (i+1)) (p-point (i+1) z) = _
  rw [InnerProductGeometry.angle,frame_pair (theta z (i+1)),chord_face G,zero_mul,add_zero,
    chord_tangent G,ht,hr',hn,sub_sub]
  have h₀ := hl.ne'
  have h₁ := hr.ne'
  have hh : ‖chord z (i+1)‖ * -(‖centerFrame z i p‖ *
      cos (Tail.Fan.delta z i + Sector.azimuth (centerFrame z i p))) /
      (‖chord z (i+1)‖ * ‖centerFrame z i p‖) =
      cos (π - (Tail.Fan.delta z i + Sector.azimuth (centerFrame z i p))) := by
    rw [cos_pi_sub]
    field_simp
  rw [hh,arccos_cos (by linarith [ha.2]) (by linarith [ha.1,(G.gap i).1])]

lemma strict_center (h₅ : 5 ≤ n) (G : Tail.Fan.NormalData K (0:space n))
    (hp : p ∈ K.pts) (h : p ≠ tip (i+1))
    (he : InnerProductGeometry.angle (side (i+1)) (p-tip (i+1)) = a)
    (ha : a ∈ Ioo 0 (Transfer.wedge n)) :
    centerFrame 0 i p ∈ Sector.cone (Tail.Fan.delta 0 i) ∧
    Sector.azimuth (centerFrame 0 i p) = Transfer.wedge n - a := by
  have hv := closed_ray_angle G hp (i:=i) h
  have hw := (opening_eq G i).symm.trans (opening_zero h₅ (i+1))
  rw [movedSide_zero,hw] at hv
  unfold tip at he
  rw [he] at hv
  have hh : Sector.azimuth (centerFrame 0 i p) ∈ Ioo 0 (π-Tail.Fan.delta 0 i) :=
    ⟨by linarith [ha.2],by linarith [ha.1]⟩
  have hn := frame_nonzero 0 i h
  refine ⟨?_,by linarith⟩
  exact (closed_reading G i hp hn).2.symm ▸
    Sector.point_mem (G.gap i) hh (sq_pos_of_pos (norm_pos_iff.mpr hn))

lemma opposite_base {u : ℝ} (hu : 0 < u) (a b : ℝ) (s : Bool) :
    cos (π * signedAngle (u-a) (u-b) s / u) = cos (π * signedAngle a b s / u) := by
  cases s
  · simp only [signedAngle,Bool.false_eq_true,if_false]
    rw [show π * (u-a-(u-b)) / u = -(π*(a-b)/u) by ring,cos_neg]
  simp only [signedAngle,if_true]
  rw [show π * (u-a+(u-b)) / u = 2*π - π*(a+b)/u by field_simp;ring,
    cos_two_pi_sub]

structure StrictFront (i : Fin n) (x y : Plane) (a b : ℝ) : Prop where
  left : centerFrame 0 i x ∈ Sector.cone (Tail.Fan.delta 0 i)
  right : centerFrame 0 i y ∈ Sector.cone (Tail.Fan.delta 0 i)
  legal : ∀ s, Legal (readings i x y 0 s).1
  coefficient : ∀ s, leading (readings i x y 0 s).1 =
    Transfer.cone n (signedAngle a b s)

theorem strict_front (h₅ : 5 ≤ n) (G : Tail.Fan.NormalData K (0:space n))
    (hx : x ∈ K.pts) (hy : y ∈ K.pts) (hx' : x ≠ tip (i+1)) (hy' : y ≠ tip (i+1))
    (he : InnerProductGeometry.angle (side (i+1)) (x-tip (i+1)) = a)
    (hf : InnerProductGeometry.angle (side (i+1)) (y-tip (i+1)) = b)
    (hs : StrictJoint n a b) : StrictFront i x y a b := by
  obtain ⟨h₁,h₁'⟩ := strict_center h₅ G hx hx' he hs.left
  obtain ⟨h₂,h₂'⟩ := strict_center h₅ G hy hy' hf hs.right
  have hw := (opening_eq G i).symm.trans (opening_zero h₅ (i+1))
  have hu (s : Bool) : (readings i x y 0 s).1 =
      (Transfer.wedge n,signedAngle (Transfer.wedge n-a) (Transfer.wedge n-b) s) := by
    simp only [readings,physicalRays,hw,h₁',h₂']
  refine ⟨h₁,h₂,fun s => ?_,fun s => ?_⟩
  · rw [hu]
    refine ⟨wedge_pos h₅,?_⟩
    simp only [Cone.A,Cone.B,opposite_base (wedge_pos h₅)]
    cases s
    · exact hs.same
    exact hs.opposite
  rw [hu]
  simp only [leading,Transfer.cone,Cone.A,Cone.B,opposite_base (wedge_pos h₅)]

end Polygon.Transfer.NormalForm.Sectors
