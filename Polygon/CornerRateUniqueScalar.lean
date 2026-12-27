import Polygon.CornerRateScalarBM

/-! The scalar path law depends only on its covariance kernel. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel

namespace Scalar

variable {ν : Measure RPath} (D : Scalar ν)
include D

lemma mean_path : (∫ γ, id γ ∂ν) = 0 := by
  haveI := D.gaussian
  ext t
  let L : RPath →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  change L (∫ γ, id γ ∂ν) = 0
  rw [← L.integral_comp_comm (IsGaussian.hasGaussianLaw_id (μ := ν)).integrable]
  exact D.centered t

lemma moment_integrable (A : RPath →L[ℝ] ℝ) :
    Integrable (fun γ => A γ • γ) ν := by
  haveI := D.gaussian
  have hg := IsGaussian.hasGaussianLaw_id (μ := ν)
  exact memLp_one_iff_integrable.mp (hg.memLp_two.smul (hg.map A).memLp_two)

lemma kernel_value (t : T) :
    (∫ γ, γ t • γ ∂ν) = (⟨fun s => (min t s).val,by fun_prop⟩ : RPath) := by
  ext s
  let L : RPath →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s
  change L (∫ γ, γ t • γ ∂ν) = (min t s).val
  have hi : Integrable (fun γ : RPath => γ t • γ) ν :=
    D.moment_integrable (ContinuousMap.evalCLM ℝ t)
  rw [← L.integral_comp_comm hi]
  exact D.product t s

lemma covariance_value (A B : RPath →L[ℝ] ℝ) :
    covarianceBilinDual ν A B = B (∫ γ, A γ • γ ∂ν) := by
  haveI := D.gaussian
  rw [covarianceBilinDual_apply' (IsGaussian.hasGaussianLaw_id (μ := ν)).memLp_two,
    D.mean_path,← B.integral_comp_comm (D.moment_integrable A)]
  simp only [sub_zero,map_smul,smul_eq_mul]

lemma moment_value (A : RPath →L[ℝ] ℝ) (t : T) :
    (∫ γ, A γ • γ ∂ν) t = A (⟨fun s => (min t s).val,by fun_prop⟩ : RPath) := by
  let L : RPath →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  change L (∫ γ, A γ • γ ∂ν) = _
  have hi : Integrable (fun γ : RPath => γ t • γ) ν := D.moment_integrable L
  rw [← L.integral_comp_comm (D.moment_integrable A),← D.kernel_value t,
    ← A.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with γ
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem unique {ρ : Measure RPath} (D' : Scalar ρ) : ν = ρ := by
  haveI := D.gaussian
  haveI := D'.gaussian
  apply IsGaussian.ext_covarianceBilinDual (D.mean_path.trans D'.mean_path.symm)
  ext A B
  rw [D.covariance_value,D'.covariance_value]
  congr 1
  ext t
  exact (D.moment_value A t).trans (D'.moment_value A t).symm

end Scalar
end Polygon.CornerRate.Construction
