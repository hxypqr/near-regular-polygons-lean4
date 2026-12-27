import Polygon.OrbitWordParamConeJetSupportsSymbol

/-! # Strict angular charts with a prescribed margin for the direct front -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Metric CornerRate Hexagon.Packet
open scoped ContDiff

variable {T d : ℝ} {U : Set Rays} {x : Rays} {W : Slab}

theorem StrictBand.thicken_to (H : StrictBand T d U) (hx : x ∈ U)
    {L : ℝ} (hL : T-d < L) :
    ∃ V ∈ 𝓝 x, StrictBand L 0 V := by
  obtain ⟨hl,hr,hs⟩ := H.valid _ hx
  obtain ⟨J,h₀⟩ := H.images
  obtain ⟨S,_,h₁⟩ := finite_labels x hl.positive
  have hz : ∀ᶠ z in 𝓝 x, ∀ j ∈ S, visible z j → distanceAt z j ≤ L := by
    rw [Filter.eventually_all_finset]
    intro j _
    have hc : Continuous (fun z => |angleAt z j|) := by unfold angleAt;fun_prop
    have hh : Continuous (fun z => distanceAt z j) := by
      unfold distanceAt Sector.imageDistance angleAt;fun_prop
    have hne : |angleAt x j| ≠ π := by
      simpa only [angleAt,Sector.imageAngle_eq hl.positive] using
        Legal.no_grazing (w:=x.1.1) (ψ:=x.1.2) hl j
    rcases lt_or_gt_of_ne hne with ha|ha
    · have hu : distanceAt x j < L := (h₀ x hx j ha).2.trans_lt hL
      filter_upwards [hh.continuousAt.eventually (eventually_lt_nhds hu)]
        with z h' _ using h'.le
    · filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds ha)]
        with z h' h₀ using False.elim (not_lt.mpr h'.le h₀)
  obtain ⟨F,hF⟩ := hl.full
  have h₂ : Continuous (fun z : Rays => z.2.1) := by fun_prop
  have h₃ : Continuous (fun z : Rays => z.2.2) := by fun_prop
  obtain ⟨r,hR,hv⟩ := nhds_basis_closedBall.mem_iff.mp
    ((h₁.and hz).and (((continuous_fst.tendsto x).eventually (hl.near.and hF)).and
      (((h₂.tendsto x).eventually (eventually_gt_nhds hr)).and
        ((h₃.tendsto x).eventually (eventually_gt_nhds hs)))))
  refine ⟨closedBall x r,closedBall_mem_nhds _ hR,isCompact_closedBall _ _,?_,?_,?_⟩
  · exact fun z hz => ⟨(hv hz).2.1.1,(hv hz).2.2⟩
  · exact ⟨F,fun z hz => (hv hz).2.1.2⟩
  refine ⟨S,fun z hz j hj => ?_⟩
  have hj' := (hv hz).1.1 j hj
  rw [sub_zero]
  exact ⟨hj',(hv hz).1.2 j hj' hj⟩

end Polygon.Transfer.NormalForm.Cone.Slab
