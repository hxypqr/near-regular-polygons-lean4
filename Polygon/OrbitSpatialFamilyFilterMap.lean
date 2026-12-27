import Polygon.OrbitSpatialWaveTubeRadial

/-! # The filtered packet envelope as a continuous linear map -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray FourierTransform
open scoped ContDiff SchwartzMap

variable {r R : ℝ} {C : Cutoff}

lemma Frame.symbol_temperate (a : Frame r R) (hr : 0 < r) :
    Function.HasTemperateGrowth (symbol hr a.ξ a.s a.t) := by
  refine ⟨symbol_smooth hr a.small.1 a.band.1 a.t, fun k => ?_⟩
  obtain ⟨A,_,hA⟩ := symbol_bound hr R k
  exact ⟨k,A,hA a.ξ a.band a.t a.time a.s a.small⟩

lemma Frame.radial_temperate (a : Frame r R) (hr : 0 < r) (hc : Away C) :
    Function.HasTemperateGrowth (a.radialFilter hc) := by
  refine ⟨a.filter_smooth hc, fun k => ?_⟩
  obtain ⟨A,_,hA⟩ := radial_filter_bound hr R hc k
  exact ⟨0,A,by simpa using hA a⟩

def Frame.filteredCLM (a : Frame r R) (hr : 0 < r) (hc : Away C) :
    𝓢(Plane,ℂ) →L[ℂ] 𝓢(Plane,ℂ) :=
  fourierInvCLM ℂ 𝓢(Plane,ℂ) ∘L
    SchwartzMap.smulLeftCLM ℂ (a.radialFilter hc) ∘L
    SchwartzMap.smulLeftCLM ℂ (symbol hr a.ξ a.s a.t) ∘L fourierCLM ℂ 𝓢(Plane,ℂ)

@[simp] theorem Frame.filteredCLM_apply (a : Frame r R) (hr : 0 < r)
    (hc : Away C) (g : 𝓢(Plane,ℂ)) :
    a.filteredCLM hr hc g = a.filtered hr hc g := by
  suffices he : SchwartzMap.smulLeftCLM ℂ (a.radialFilter hc)
      (SchwartzMap.smulLeftCLM ℂ (symbol hr a.ξ a.s a.t) (𝓕 g)) =
        a.filteredCut hr hc (𝓕 g) from
    congrArg (fourierInvCLM ℂ 𝓢(Plane,ℂ)) he
  ext η
  rw [SchwartzMap.smulLeftCLM_apply_apply (a.radial_temperate hr hc),
    SchwartzMap.smulLeftCLM_apply_apply (a.symbol_temperate hr)]
  rfl

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
