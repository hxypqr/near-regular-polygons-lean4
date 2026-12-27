import Polygon.OrbitSpatialWaveDiskForced

/-! # Signed isometric pullback of a forced planar wave -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Strict

def developed (b : ℂ) (g : Plane ≃ᵢ Plane) := b • Region.pull g

variable {φ : Plane → ℂ}

lemma signed_smooth (h : ContDiff ℝ ∞ φ) (b : ℂ) (g : Plane ≃ᵢ Plane) :
    ContDiff ℝ ∞ (fun p => b * φ (g p)) :=
  contDiff_const.mul (h.comp
    g.toRealAffineIsometryEquiv.toContinuousAffineEquiv.toContinuousAffineMap.contDiff)

lemma signed_compact (hc : HasCompactSupport φ) (b : ℂ) (g : Plane ≃ᵢ Plane) :
    HasCompactSupport (fun p => b * φ (g p)) :=
  (hc.comp_homeomorph g.toHomeomorph).mul_left

lemma signed_lapC (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (b : ℂ) (g : Plane ≃ᵢ Plane) (p : Plane) :
    lapC (fun q => b * φ (g q)) p = b * lapC φ (g p) := by
  have hh (l : ℂ →L[ℝ] ℝ) : l (lapC (fun q => b * φ (g q)) p) = l (b * lapC φ (g p)) := by
    let L := l.comp (b • ContinuousLinearMap.id ℝ ℂ)
    have he := Helm.lap_iso g (project_smooth L h hc)
    rw [lapC_project L h] at he
    have ht := lapC_project l (signed_smooth h b g)
    exact congrFun (ht.symm.trans he) p
  exact Complex.ext (hh Complex.reCLM) (hh Complex.imCLM)

lemma developed_ae (b : ℂ) (g : Plane ≃ᵢ Plane) (he : ⇑f =ᵐ[volume] φ) :
    ⇑(developed b g f) =ᵐ[volume] fun p => b * φ (g p) := by
  filter_upwards [Lp.coeFn_smul b (Region.pull g f),Region.pull_ae g f,
    (Region.preserving g).quasiMeasurePreserving.ae he] with q h₁ h₂ h₃
  change (b • Region.pull g f : Ambient) q = _
  rw [h₁,Pi.smul_apply,h₂,h₃,smul_eq_mul]

lemma developed_norm {b : ℂ} (hb : ‖b‖ = 1) (g : Plane ≃ᵢ Plane) (f : Ambient) :
    ‖developed b g f‖ = ‖f‖ := by
  change ‖b • Region.pull g f‖ = _
  rw [norm_smul,Region.norm_pull,hb,one_mul]

lemma developed_deriv (b : ℂ) (g : Plane ≃ᵢ Plane) (hu : HasDerivAt u f t) :
    HasDerivAt (developed b g ∘ u) (developed b g f) t :=
  ((developed b g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
