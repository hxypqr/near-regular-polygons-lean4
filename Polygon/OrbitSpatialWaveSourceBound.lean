import Polygon.OrbitSpatialWaveSource

/-! # Pointwise control of the forcing by the free wave and its first derivatives -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

lemma spatial_norm_le (j : Fin 2) (f : Plane → ℂ) (p : Plane) :
    ‖spatial (axis j) f p‖ ≤ ‖fderiv ℝ f p‖ := by
  have h := (fderiv ℝ f p).le_opNorm (axis j)
  simpa [spatial,axis] using h

lemma cross_bound (φ ψ : Plane → ℂ) (p : Plane) :
    ‖crossTerm φ ψ p‖ ≤ 2 * ‖fderiv ℝ φ p‖ * ‖fderiv ℝ ψ p‖ := by
  have h (j : Fin 2) : ‖spatial (axis j) φ p * spatial (axis j) ψ p‖ ≤
      ‖fderiv ℝ φ p‖ * ‖fderiv ℝ ψ p‖ := by
    rw [norm_mul]
    exact mul_le_mul (spatial_norm_le _ _ _) (spatial_norm_le _ _ _) (norm_nonneg _) (norm_nonneg _)
  rw [crossTerm,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h 0) (h 1))

namespace Windowed
variable {w : Windowed} {t B : ℝ} {p : Plane}

def CostAt (w : Windowed) (t : ℝ) (p : Plane) (B : ℝ) :=
  ‖w.c t p‖ ≤ B ∧ ‖lapC (w.a t) p‖ ≤ B ∧ ‖w.b t p‖ ≤ B ∧ ‖fderiv ℝ (w.a t) p‖ ≤ B

lemma CostAt.source_le (h : w.CostAt t p B) (d : Data) :
    ‖w.source d t p‖ ≤ 4 * B *
      (‖d.field t p‖ + ‖d.dt.field t p‖ + ‖fderiv ℝ (d.field t) p‖) := by
  obtain ⟨hc,hl,hb,hf⟩ := h
  have hB := (norm_nonneg _).trans hc
  have h₁ := mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hc hl))
    (norm_nonneg (d.field t p))
  have h₂ := mul_le_mul_of_nonneg_right hb (norm_nonneg (d.dt.field t p))
  have h₃ := mul_le_mul_of_nonneg_right hf (norm_nonneg (fderiv ℝ (d.field t) p))
  have h₄ := cross_bound (w.a t) (d.field t) p
  unfold source
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,Complex.norm_ofNat]
  linarith [mul_nonneg hB (norm_nonneg (d.field t p)),
    mul_nonneg hB (norm_nonneg (d.dt.field t p))]

end Windowed
end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
