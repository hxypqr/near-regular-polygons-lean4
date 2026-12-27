import Polygon.OrbitSpatialWaveField
import Polygon.OrbitHexWaveSommerfeldMovingEquation
import Polygon.CapacityHelmIsometry

/-! # Passing from the complex planar Laplacian to Dirichlet modes -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

lemma spatial_cd (v : Plane) (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (spatial v φ) :=
  (h.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

lemma spatial_project (i : Fin 2) (r : ℂ →L[ℝ] ℝ) (h : ContDiff ℝ ∞ φ) :
    D i (r ∘ φ) = r ∘ spatial (axis i) φ := by
  funext x
  unfold D
  rw [(r.hasFDerivAt.comp x ((h.differentiable (by simp) x).hasFDerivAt)).fderiv]
  rfl

lemma lapC_project (r : ℂ →L[ℝ] ℝ) (h : ContDiff ℝ ∞ φ) :
    lap (r ∘ φ) = r ∘ lapC φ := by
  unfold lap lapC
  rw [spatial_project 0 r h,spatial_project 1 r h,
    spatial_project 0 r (spatial_cd _ h),spatial_project 1 r (spatial_cd _ h)]
  funext x
  simp

lemma project_smooth (r : ℂ →L[ℝ] ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Trials.Smooth (r ∘ φ) :=
  ⟨r.contDiff.comp h, hc.comp_left (map_zero r)⟩

theorem trace_of_smooth (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : ∀ p ∈ frontier K.pts, φ p = 0) (hf : ⇑f =ᵐ[volume] φ)
    (hd : ⇑d =ᵐ[volume] lapC φ) : TraceLap K f d := by
  intro r
  refine ⟨r ∘ φ,project_smooth r h hc,fun p hp => by simp [hb p hp],?_,?_⟩
  · filter_upwards [hf] with p hp
    rw [hp]
    rfl
  · rw [lapC_project r h]
    filter_upwards [hd] with p hp
    rw [hp]
    rfl

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
