import Polygon.CornerRatePair
import Polygon.CornerRateScalarBM

/-! Two independent copies of the scalar law furnish exactly the
planar covariance and Gaussian hypotheses for the bridge construction. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

namespace Scalar

variable {ν : Measure RPath} (D : Scalar ν)
include D

lemma coord_mean (v : Plane) (t : T) :
    (∫ p, ⟪v,planar p t⟫ ∂ν.prod ν) = 0 := by
  haveI := D.gaussian
  have h (F : Pair →L[ℝ] ℝ) : Integrable F (ν.prod ν) :=
    ((IsGaussian.hasGaussianLaw_id (μ := ν.prod ν)).map F).integrable
  have hx : Integrable (fun p : Pair => p.1 t) (ν.prod ν) := h (left t)
  have hy : Integrable (fun p : Pair => p.2 t) (ν.prod ν) := h (right t)
  simp_rw [planar_apply,xy_inner]
  rw [integral_add (hx.mul_const _) (hy.mul_const _),integral_mul_const,integral_mul_const,
    integral_fun_fst (fun γ : RPath => γ t),integral_fun_snd (fun γ : RPath => γ t),D.centered]
  simp

lemma covariance (v : Plane) (t s : T) :
    (∫ p, ⟪v,planar p t⟫ • planar p s ∂ν.prod ν) = (min s t).val • v := by
  haveI := D.gaussian
  have hg := IsGaussian.hasGaussianLaw_id (μ := ν.prod ν)
  have h (F : Pair →L[ℝ] ℝ) : MemLp F 2 (ν.prod ν) := (hg.map F).memLp_two
  have ht : MemLp (fun p : Pair => p.1 t) 2 (ν.prod ν) := h (left t)
  have hu : MemLp (fun p : Pair => p.2 t) 2 (ν.prod ν) := h (right t)
  have hs : MemLp (fun p : Pair => p.1 s) 2 (ν.prod ν) := h (left s)
  have hr : MemLp (fun p : Pair => p.2 s) 2 (ν.prod ν) := h (right s)
  have hA : MemLp (fun p => ⟪v,planar p t⟫) 2 (ν.prod ν) :=
    h ((Cameron.observe t v).comp planar)
  have hB : MemLp (fun p => planar p s) 2 (ν.prod ν) :=
    (hg.map ((Motion.evalAt s).comp planar)).memLp_two
  have hi : Integrable (fun p => ⟪v,planar p t⟫ • planar p s) (ν.prod ν) :=
    memLp_one_iff_integrable.mp (hB.smul hA)
  have hh (u w : T) : (∫ p : Pair, p.1 u * p.2 w ∂ν.prod ν) = 0 := by
    rw [integral_prod_mul (fun γ : RPath => γ u) (fun γ : RPath => γ w),D.centered,zero_mul]
  have hd {f g : Pair → ℝ} (hf : MemLp f 2 (ν.prod ν)) (hg : MemLp g 2 (ν.prod ν)) :
      Integrable (fun p => f p * g p) (ν.prod ν) := hf.integrable_mul hg
  have hx : (∫ p : Pair, ⟪v,planar p t⟫ * p.1 s ∂ν.prod ν) = (min s t).val * v 0 := by
    simp_rw [planar_apply,xy_inner,add_mul,
      show ∀ p : Pair, p.1 t * v 0 * p.1 s = (p.1 t * p.1 s) * v 0 by intro; ring,
      show ∀ p : Pair, p.2 t * v 1 * p.1 s = (p.1 s * p.2 t) * v 1 by intro; ring]
    rw [integral_add ((hd ht hs).mul_const _) ((hd hs hu).mul_const _),
      integral_mul_const,integral_mul_const,hh,integral_fun_fst (fun γ : RPath => γ t * γ s),D.product]
    simp [min_comm]
  have hy : (∫ p : Pair, ⟪v,planar p t⟫ * p.2 s ∂ν.prod ν) = (min s t).val * v 1 := by
    simp_rw [planar_apply,xy_inner,add_mul,
      show ∀ p : Pair, p.1 t * v 0 * p.2 s = (p.1 t * p.2 s) * v 0 by intro; ring,
      show ∀ p : Pair, p.2 t * v 1 * p.2 s = (p.2 t * p.2 s) * v 1 by intro; ring]
    rw [integral_add ((hd ht hr).mul_const _) ((hd hu hr).mul_const _),
      integral_mul_const,integral_mul_const,hh,integral_fun_snd (fun γ : RPath => γ t * γ s),D.product]
    simp [min_comm]
  ext i
  change coord i (∫ p, ⟪v,planar p t⟫ • planar p s ∂ν.prod ν) = coord i ((min s t).val • v)
  rw [← (coord i).integral_comp_comm hi,map_smul]
  simp only [map_smul,smul_eq_mul,coord_apply]
  fin_cases i
  · change (∫ p, ⟪v,planar p t⟫ * planar p s 0 ∂ν.prod ν) = (min s t).val * v 0
    simpa only [planar_apply,xy_zero] using hx
  · change (∫ p, ⟪v,planar p t⟫ * planar p s 1 ∂ν.prod ν) = (min s t).val * v 1
    simpa only [planar_apply,xy_one] using hy

theorem raw : Cameron.Raw (ν.prod ν) planar where
  measurable := planar.measurable
  gaussian := by
    haveI := D.gaussian
    exact (IsGaussian.hasGaussianLaw_id (μ := ν.prod ν)).map planar
  centered := D.coord_mean
  second := D.covariance

end Scalar
end Polygon.CornerRate.Construction
