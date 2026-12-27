import Polygon.OrbitRouteWallParity

/-! # Thickening a strict sheet without losing the direct-image gap -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology Set Metric CornerRate Hexagon.Packet
open scoped ContDiff
variable {T d : ℝ} {U : Set Rays} {W : Slab} {X : Rays}

lemma StrictBand.thicken (H : StrictBand T d U) (hw : T-d < W.lo) (hx : X ∈ U) :
    ∃ V ∈ 𝓝 X, StrictBand ((T-d+W.lo)/2) 0 V := by
  obtain ⟨hl,hr,hs⟩ := H.valid _ hx
  obtain ⟨S,_,hs'⟩ := finite_labels _ hl.positive
  obtain ⟨_,hi⟩ := H.images
  let L := (T-d+W.lo)/2
  have h₀ : ∀ᶠ z in 𝓝 X, ∀ j ∈ S, visible z j → distanceAt z j ≤ L := by
    rw [Filter.eventually_all_finset]
    intro j _
    have hc : Continuous (fun z => |angleAt z j|) := by unfold angleAt;fun_prop
    have hd : Continuous (fun z => distanceAt z j) := by
      unfold distanceAt Sector.imageDistance angleAt;fun_prop
    have hne : |angleAt X j| ≠ π := by
      simpa only [angleAt,Sector.imageAngle_eq hl.positive] using hl.no_grazing j
    rcases lt_or_gt_of_ne hne with h|h
    · have hu : distanceAt X j < L := (hi _ hx j h).2.trans_lt (by unfold L;linarith)
      filter_upwards [hd.continuousAt.eventually (eventually_lt_nhds hu)] with z hz _ using hz.le
    filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds h)] with z hz hz'
    exact False.elim ((not_lt.mpr hz.le) hz')
  obtain ⟨F,hF⟩ := hl.full
  have h₁ : Tendsto Prod.fst (𝓝 X) (𝓝 X.1) := continuous_fst.tendsto _
  have h₂ : Continuous (fun z : Rays => z.2.1) := by fun_prop
  have h₃ : Continuous (fun z : Rays => z.2.2) := by fun_prop
  obtain ⟨r,hR,hv⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hs'.and h₀).and ((h₁.eventually (hl.near.and hF)).and
      (((h₂.tendsto X).eventually (eventually_gt_nhds hr)).and
        ((h₃.tendsto X).eventually (eventually_gt_nhds hs)))))
  refine ⟨closedBall X r,closedBall_mem_nhds _ hR,isCompact_closedBall _ _,?_,?_,?_⟩
  · exact fun z hz => ⟨(hv hz).2.1.1,(hv hz).2.2⟩
  · exact ⟨F,fun z hz => (hv hz).2.1.2⟩
  exact ⟨S,fun z hz j hj => ⟨(hv hz).1.1 j hj,by
    rw [sub_zero];exact (hv hz).1.2 j ((hv hz).1.1 j hj) hj⟩⟩

end Polygon.Transfer.NormalForm.Cone.Slab
