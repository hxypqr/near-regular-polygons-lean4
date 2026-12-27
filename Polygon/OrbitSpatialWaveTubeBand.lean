import Polygon.OrbitSpatialWaveTubeJets
import Polygon.OrbitSpatialWaveTubeCompare

/-! # Filtering the free Cauchy data at the physical frequency -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


variable {r h : ℝ} {C : Cutoff}

def bandSeed (hr : 0 < r) (hc : Away C) (g : 𝓢(Plane,ℂ)) (hh : 0 < h) (x ξ : Plane) :
    Data where
  F ζ := (C.chi 3 (h*(2*π*‖ζ‖)):ℂ) * (seed hr g hh x ξ).F ζ
  cont := (Complex.continuous_ofReal.comp ((smooth_chi hc).continuous.comp
    (by fun_prop))).mul (seed hr g hh x ξ).cont
  compact := (seed hr g hh x ξ).compact.mul_left

lemma bandSeed_F (hr : 0 < r) (hc : Away C) (g : 𝓢(Plane,ℂ)) (hh : 0 < h)
    (x ξ ζ : Plane) :
    (bandSeed hr hc g hh x ξ).F ζ =
      (C.chi 3 (h*(2*π*‖ζ‖)):ℂ) * (seed hr g hh x ξ).F ζ := rfl

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

