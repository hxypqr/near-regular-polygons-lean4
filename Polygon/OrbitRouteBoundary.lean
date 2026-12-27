import Polygon.OrbitRouteDevelopment

/-! # Physical image distances up to closed faces and grazings

The spatial localization takes limits in the closed body. At non-tip
points the polar angle and the Cartesian image extend continuously,
including on a seam. We therefore obtain the same reflection word on
the boundary as in the interior. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet.Spectral Cone Cone.Slab
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
  {x y : Plane} {e : Bool} {j : ℤ}

lemma body_sector (G : Tail.Fan.NormalData K z) (i : Fin n) :
    K.pts ⊆ (sector (displaced z) i).pts := by
  intro x hx
  rw [G.hull] at hx
  change OrientedHull.line (displaced z) i x ≤ 1 ∧ OrientedHull.line (displaced z) (i+1) x ≤ 1
  rw [line_face G,line_face G,div_le_one (G.positive _),div_le_one (G.positive _)]
  exact ⟨hx _,hx _⟩

lemma point_lens (z : space n) (i : Fin n) (x : Plane) :
    ‖centerFrame z i x‖ = dist x (point (i+1) z) := by
  rw [centerFrame,Region.polarFrame,LinearIsometry.norm_map,dist_eq_norm]

lemma closed_reading (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hx : x ∈ K.pts) (hx' : centerFrame z i x ≠ 0) :
    Sector.azimuth (centerFrame z i x) ∈ Icc 0 (π-Tail.Fan.delta z i) ∧
    centerFrame z i x =
      Sector.point (Sector.azimuth (centerFrame z i x)) (‖centerFrame z i x‖^2) := by
  haveI : NeBot (𝓝[interior K.pts] x) := by
    rw [← mem_closure_iff_nhdsWithin_neBot,
      K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
    exact subset_closure hx
  have hf : Tendsto (centerFrame z i) (𝓝[interior K.pts] x) (𝓝 (centerFrame z i x)) :=
    ((show Isometry (centerFrame z i) from fun p q => by
      rw [edist_dist,edist_dist,centerFrame,Region.frame_dist]).continuous.tendsto _).mono_left
        nhdsWithin_le_nhds
  have hc : ContinuousAt Sector.azimuth (centerFrame z i x) := by
    unfold Sector.azimuth
    exact continuous_arccos.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop)
      (norm_ne_zero_iff.mpr hx'))
  have ha := hc.tendsto.comp hf
  have hu : ∀ᶠ p in 𝓝[interior K.pts] x,
      centerFrame z i p ∈ Sector.cone (Tail.Fan.delta z i) :=
    by filter_upwards [self_mem_nhdsWithin] with p hp using
         (in_sector G i p).mp (interior_mono (body_sector G i) hp)
  constructor
  · exact isClosed_Icc.mem_of_tendsto ha (hu.mono fun p hp =>
      Ioo_subset_Icc_self (Sector.azimuth_data (G.gap i) hp).2.1)
  · exact tendsto_nhds_unique_of_eventuallyEq hf
      ((Sector.point_continuous.tendsto _).comp (ha.prodMk_nhds (hf.norm.pow 2)))
      (hu.mono fun p hp => (Sector.azimuth_data (G.gap i) hp).2.2.symm)

theorem closed_distance (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hd : Tail.Fan.delta z i < π/2)
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : centerFrame z i x ≠ 0) (hy' : centerFrame z i y ≠ 0)
    (h : |angleAt (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) j| ≤ π) :
    distanceAt (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) j =
      dist (Shear.Path.iso z (imageWord i e j).reverse y) x := by
  obtain ⟨hx₁,hx₂⟩ := closed_reading G i hx hx'
  obtain ⟨hy₁,_⟩ := closed_reading G i hy hy'
  haveI : NeBot (𝓝[interior K.pts] y) := by
    rw [← mem_closure_iff_nhdsWithin_neBot,
      K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
    exact subset_closure hy
  have hf : Tendsto (centerFrame z i) (𝓝[interior K.pts] y) (𝓝 (centerFrame z i y)) :=
    ((show Isometry (centerFrame z i) from fun p q => by
      rw [edist_dist,edist_dist,centerFrame,Region.frame_dist]).continuous.tendsto _).mono_left
        nhdsWithin_le_nhds
  have hh : Continuous (fun q => distanceAt q j) := by
    unfold distanceAt Sector.imageDistance angleAt;fun_prop
  have hr := (rays_cont e hx' hy' (Tail.Fan.delta z i)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hf))
  have he : distanceAt (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) j =
      dist (centerFrame z i y) (virtualSource (Tail.Fan.delta z i) (centerFrame z i x) e j) := by
    refine tendsto_nhds_unique_of_eventuallyEq ((hh.tendsto _).comp hr)
      (hf.dist tendsto_const_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact image_circle (G.gap i)
      ((in_sector G i p).mp (interior_mono (body_sector G i) hp)) _ _ _
  rw [he,image_of_data G i hd hx₁ hy₁ hx₂ h,centerFrame,Region.frame_dist,Shear.Path.iso_reverse]
  rw [← (Shear.Path.iso z (imageWord i e j)).dist_eq
    ((Shear.Path.iso z (imageWord i e j))⁻¹ y) x]
  simp

end Polygon.Transfer.NormalForm.Sectors
