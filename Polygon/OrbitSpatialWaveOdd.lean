import Polygon.OrbitSpatialWaveComplex
import Polygon.OrbitHexWaveRegionPull

/-! # The signed image construction commutes with the spatial Laplacian -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

theorem trace_odd (e : Plane ≃ᵢ Plane) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : ∀ p ∈ frontier K.pts, φ p = φ (e p)) (hf : ⇑f =ᵐ[volume] φ)
    (hd : ⇑d =ᵐ[volume] lapC φ) :
    TraceLap K (f - Region.pull e f) (d - Region.pull e d) := by
  intro r
  have hu := project_smooth r h hc
  have hv := Helm.smooth_iso e hu
  refine ⟨r ∘ φ - (r ∘ φ) ∘ e,Helm.smooth_sub hu hv,?_,?_,?_⟩
  · intro p hp
    simp [hb p hp]
  · filter_upwards [Lp.coeFn_sub f (Region.pull e f),Region.pull_ae e f,hf,
      (Region.preserving e).quasiMeasurePreserving.ae hf] with p hp he h₁ h₂
    rw [hp,Pi.sub_apply,he,map_sub,h₁,h₂]
    rfl
  · filter_upwards [Lp.coeFn_sub d (Region.pull e d),Region.pull_ae e d,hd,
      (Region.preserving e).quasiMeasurePreserving.ae hd] with p hp he h₁ h₂
    rw [hp,Pi.sub_apply,he,map_sub,h₁,h₂,Helm.lap_sub hu hv,Helm.lap_iso e hu,lapC_project r h]
    rfl

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
