import Polygon.OrbitSpatialWaveTubeBand
import Polygon.OrbitSpatialWaveTubeRadial

/-! # Filtered free waves retain the same packet centers -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

open FourierTransform
open scoped InnerProductSpace
variable {r R b h : ℝ} {C : Cutoff}

theorem bandSeed_field (hr : 0 < r) (hc : Away C) (a : Frame r R)
    (g : 𝓢(Plane,ℂ)) (hh : 0 < h) (T : ℝ) (hs : a.s = 2*π*√h)
    (ht : a.t = -T*(2*π)^2) (x y : Plane) :
    (bandSeed hr hc g hh x a.ξ).field T y =
      Hexagon.Packet.phase (-T*‖a.ξ‖/h) * state (a.filtered hr hc g) h (center x a.ξ T) a.ξ y := by
  rw [Data.field,Frame.filtered,← synthesis (a.filteredCut hr hc (𝓕 g)) hh,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ζ
  rw [Data.angular,phase_add,bandSeed_F]
  have he : spectrum (a.filteredCut hr hc (𝓕 g)) h (center x a.ξ T) a.ξ ζ =
      (C.chi 3 (h*(2*π*‖ζ‖)):ℂ) *
      spectrum (fun η => symbol hr a.ξ (2*π*√h) (-T*(2*π)^2) η * (𝓕 g : 𝓢(Plane,ℂ)) η)
        h (center x a.ξ T) a.ξ ζ := by
    have he' : a.radialFilter hc (relative h a.ξ ζ) = (C.chi 3 (h*(2*π*‖ζ‖)):ℂ) := by
      change (C.chi 3 ‖a.ξ+a.s • relative h a.ξ ζ‖ : ℂ) = _
      rw [hs,← frequency,freq_eq hh,norm_smul,Real.norm_of_nonneg (by positivity)]
      ring_nf
    have hcut : ⇑(a.filteredCut hr hc (𝓕 g)) = (fun η => a.radialFilter hc η *
        (symbol hr a.ξ (2*π*√h) (-T*(2*π)^2) η * (𝓕 g : 𝓢(Plane,ℂ)) η)) := by
      rw [←hs,←ht]
      rfl
    rw [hcut,spectrum,spectrum,he']
    ring
  rw [he]
  have hu := moving_multiplier hr hh a.band.1 T x ζ (𝓕 g : 𝓢(Plane,ℂ))
  simp only [seed]
  linear_combination ((C.chi 3 (h*(2*π*‖ζ‖)):ℂ) *
    Hexagon.Packet.phase (2*π*⟪ζ,y⟫_ℝ)) * hu

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

