import Polygon.OrbitWordParamConeGainSlot

/-! # Uniform gain for the reflected pair in the physical sector -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Spectral
variable (W : Slab) {C : Cutoff} {D : ℝ}

open Sector

variable {δ : ℝ} {x y : Plane}

def bareBand (C : Cutoff) (δ : ℝ) (x y : Plane) (h T : ℝ) :=
  ∫ p, (C.chi 3 p : ℂ) * (√h : ℂ) * Temporal.bare W δ x y h T p

def directPair (C : Cutoff) (δ : ℝ) (x y : Plane) (h T : ℝ) :=
  W.directBand C (π-δ) (azimuth x-azimuth y) ‖x‖ ‖y‖ h T -
  W.directBand C (π-δ) (azimuth x+azimuth y) ‖x‖ ‖y‖ h T

theorem bare_direct (hc : Away C) (hd : δ ∈ Ioo (0:ℝ) π)
    (hx : x ∈ Sector.cone δ) (hy : y ∈ Sector.cone δ) (h T : ℝ) :
    W.bareBand C δ x y h T - W.directPair C δ x y h T =
      W.testedFront C (π-δ) (azimuth x-azimuth y) ‖x‖ ‖y‖ h T -
      W.testedFront C (π-δ) (azimuth x+azimuth y) ‖x‖ ‖y‖ h T := by
  have hw : π-δ ∈ Ioc (0:ℝ) π := ⟨sub_pos.mpr hd.2,sub_le_self _ hd.1.le⟩
  have he := W.testedRay_eq hc hw (azimuth_data hd hx).1 (azimuth_data hd hy).1
  obtain ⟨h₁,e₁⟩ := he (azimuth x-azimuth y) h T
  obtain ⟨h₂,e₂⟩ := he (azimuth x+azimuth y) h T
  unfold bareBand directPair
  simp_rw [Temporal.bare_eq,W.sector_exact hd hx hy,radialPair,mul_sub]
  rw [integral_sub h₁ h₂,e₁,e₂]
  ring

/-- On a pair of strict angular charts the entire true sector kernel is
a signed sum of planar images up to an error O(√h) in the normalized band. -/
theorem bare_gain (hc : Away C) (ha : 0 < a) {u v : Angle}
    (hu : Legal u) (hv : Legal v) :
    ∃ d B : ℝ, 0 < d ∧ 0 ≤ B ∧ ∀ δ ∈ Ioo (0:ℝ) π,
      ∀ x ∈ Sector.cone δ, ∀ y ∈ Sector.cone δ, a ≤ ‖x‖ → a ≤ ‖y‖ →
      (π-δ,azimuth x-azimuth y) ∈ Metric.closedBall u d →
      (π-δ,azimuth x+azimuth y) ∈ Metric.closedBall v d →
      ∀ h ∈ Ioc (0:ℝ) 1, ∀ T : ℝ,
        ‖W.bareBand C δ x y h T - W.directPair C δ x y h T‖ ≤ B*√h := by
  obtain ⟨d,M,hd,hM,h₁⟩ := W.testedFront_gain hc ha hu
  obtain ⟨e,N,he,hN,h₂⟩ := W.testedFront_gain hc ha hv
  refine ⟨min d e,M+N,lt_min hd he,by positivity,fun δ hδ x hx y hy hr hs hxy hyx h hh T => ?_⟩
  have hw : π-δ ∈ Ioc (0:ℝ) π := ⟨sub_pos.mpr hδ.2,sub_le_self _ hδ.1.le⟩
  rw [W.bare_direct hc hδ hx hy,add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · exact h₁ _ (Metric.closedBall_subset_closedBall (min_le_left ..) hxy) hw _ hr _ hs h hh T
  · exact h₂ _ (Metric.closedBall_subset_closedBall (min_le_right ..) hyx) hw _ hr _ hs h hh T

end Slab


end Polygon.Transfer.NormalForm.Cone
