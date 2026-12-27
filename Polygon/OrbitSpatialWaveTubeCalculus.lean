import Polygon.OrbitSpatialWaveTubeFields
import Polygon.OrbitHexWaveSommerfeldMovingField

/-! # Estimates for the planar wave operator and straight trajectories -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

open Shear.Billiard.Angular
variable {f : Plane → ℂ}

lemma speed_bound (ξ : Plane) : ‖velocity ξ‖ ≤ 1 := by
  by_cases h : ξ = 0
  · simp [velocity,h,unitDir]
  exact (unit_norm h).le

lemma drift_dist (x ξ : Plane) (t s : ℝ) :
    dist (center x ξ t) (center x ξ s) ≤ |t-s| := by
  rw [dist_eq_norm,center,center,add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (speed_bound _)

lemma spatial_smooth (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ (spatial v f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

lemma spatial_second (hf : ContDiff ℝ ∞ f) (p v w : Plane) :
    spatial v (spatial w f) p = fderiv ℝ (fderiv ℝ f) p v w := by
  have hd := (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiable
    (by simp) p
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜:=ℝ))
  unfold spatial
  rw [he.fderiv]
  simp

lemma second_bound (hf : ContDiff ℝ ∞ f) (p v : Plane) :
    ‖spatial v (spatial v f) p‖ ≤ ‖fderiv ℝ (fderiv ℝ f) p‖ * ‖v‖^2 := by
  rw [spatial_second hf,sq,←mul_assoc]
  exact ((fderiv ℝ (fderiv ℝ f) p v).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) p).le_opNorm v) (norm_nonneg _))

lemma lap_bound (hf : ContDiff ℝ ∞ f) (p : Plane) :
    ‖lapC f p‖ ≤ 2 * ‖iteratedFDeriv ℝ 2 f p‖ := by
  rw [lapC,Pi.add_apply,two_mul,←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa [axis] using second_bound hf p (axis 0))
    (by simpa [axis] using second_bound hf p (axis 1)))

lemma spatial_locally_constant {p : Plane} {a : ℂ} (h : f =ᶠ[𝓝 p] fun _ => a) :
    fderiv ℝ f p = 0 ∧ fderiv ℝ (fderiv ℝ f) p = 0 := by
  have he : fderiv ℝ f =ᶠ[𝓝 p] fun _ => 0 := by
    have hh : fderiv ℝ f =ᶠ[𝓝 p] fderiv ℝ (Function.const Plane a) := h.fderiv
    rw [fderiv_const] at hh
    exact hh
  refine ⟨he.eq_of_nhds,he.fderiv_eq.trans ?_⟩
  simp

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

