import Polygon.OrbitSpatialWaveComplex

/-! # The spatial commutator for a compactly cut free wave -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

lemma spatial_mul (v : Plane) (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ) :
    spatial v (φ * ψ) = spatial v φ * ψ + φ * spatial v ψ := by
  funext x
  unfold spatial
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [mul_comm,add_comm]

lemma spatial_add (v : Plane) (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ) :
    spatial v (φ + ψ) = spatial v φ + spatial v ψ := by
  funext x
  unfold spatial
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma spatial_square_mul (v : Plane) (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ) :
    spatial v (spatial v (φ * ψ)) = spatial v (spatial v φ) * ψ +
      2 * spatial v φ * spatial v ψ + φ * spatial v (spatial v ψ) := by
  rw [spatial_mul v hf hg,spatial_add v (φ:=spatial v φ * ψ) (ψ:=φ * spatial v ψ)
      ((spatial_cd v hf).mul hg) (hf.mul (spatial_cd v hg)),
    spatial_mul v (spatial_cd v hf) hg,spatial_mul v hf (spatial_cd v hg)]
  ring

def crossTerm (φ ψ : Plane → ℂ) :=
  spatial (axis 0) φ * spatial (axis 0) ψ + spatial (axis 1) φ * spatial (axis 1) ψ

theorem lapC_mul (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ) :
    lapC (φ * ψ) = lapC φ * ψ + 2 * crossTerm φ ψ + φ * lapC ψ := by
  unfold lapC crossTerm
  rw [spatial_square_mul _ hf hg,spatial_square_mul _ hf hg]
  ring

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
