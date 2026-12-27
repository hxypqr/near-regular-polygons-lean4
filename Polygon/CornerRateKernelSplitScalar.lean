import Polygon.CornerRateKernelSplitSegments
import Polygon.CornerRateKernelSplitProduct

/-! Joint Gaussianity and vanishing cross moments give independence on
the full path space. -/
noncomputable section
namespace Polygon.CornerRate.Kernel.Split
open Set MeasureTheory Filter Topology Real ProbabilityTheory Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

namespace Cut

local instance : IsGaussian standardReal := standardReal_spec.gaussian

private lemma centered (A : RPath →L[ℝ] ℝ) : (∫ γ, A γ ∂standardReal) = 0 := by
  have h := A.integral_comp_comm (IsGaussian.hasGaussianLaw_id (μ := standardReal)).integrable
  rw [standardReal_spec.mean_path, map_zero] at h
  exact h

private lemma normalized (f : RPath →L[ℝ] RPath)
    (h : ∀ u v, (∫ γ, f γ u * f γ v ∂standardReal) = (min u v).val) :
    standardReal.map f = standardReal := by
  have hg : HasGaussianLaw f standardReal :=
    (IsGaussian.hasGaussianLaw_id (μ := standardReal)).map f
  have hs : Scalar (standardReal.map f) := by
    refine ⟨hg.isGaussian_map, ?_, ?_⟩
    · intro u
      rw [integral_map f.measurable.aemeasurable
        (show Continuous (fun γ : RPath => γ u) by fun_prop).aestronglyMeasurable]
      exact centered ((ContinuousMap.evalCLM ℝ u).comp f)
    intro u v
    rw [integral_map f.measurable.aemeasurable
      (show Continuous (fun γ : RPath => γ u * γ v) by fun_prop).aestronglyMeasurable]
    exact h u v
  exact hs.unique standardReal_spec

private lemma independent_of_moment (f g : RPath →L[ℝ] RPath)
    (h : ∀ u v, (∫ γ, f γ u * g γ v ∂standardReal) = 0) :
    IndepFun f g standardReal := by
  have hg := IsGaussian.hasGaussianLaw_id (μ := standardReal)
  have hm (A : RPath →L[ℝ] ℝ) : MemLp A 2 standardReal := (hg.map A).memLp_two
  have hi (A : RPath →L[ℝ] ℝ) (F : RPath →L[ℝ] RPath) :
      Integrable (fun γ => A γ • F γ) standardReal :=
    memLp_one_iff_integrable.mp ((hg.map F).memLp_two.smul (hm A))
  apply HasGaussianLaw.indepFun_of_covariance_strongDual (hg.map (f.prod g))
  intro A B
  have he (v : T) : (∫ γ, g γ v • f γ ∂standardReal) = 0 := by
    ext u
    let U : RPath →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ u
    let V : RPath →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ v
    change U (∫ γ, (V.comp g) γ • f γ ∂standardReal) = 0
    rw [← U.integral_comp_comm (hi (V.comp g) f)]
    simp_rw [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply, mul_comm (V _)]
    exact h u v
  have he' : (∫ γ, A (f γ) • g γ ∂standardReal) = 0 := by
    ext v
    let V : RPath →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ v
    change V (∫ γ, (A.comp f) γ • g γ ∂standardReal) = 0
    rw [← V.integral_comp_comm (hi (A.comp f) g)]
    have H := A.integral_comp_comm (hi (V.comp g) f)
    change _ = A (∫ γ, g γ v • f γ ∂standardReal) at H
    rw [he v, map_zero] at H
    refine Eq.trans ?_ H
    refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
    change V (A (f γ) • g γ) = A (V (g γ) • f γ)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  change cov[⇑(A.comp f), ⇑(B.comp g); standardReal] = 0
  rw [covariance_eq_sub (hm _) (hm _), centered, zero_mul, sub_zero]
  have H := B.integral_comp_comm (hi (A.comp f) g)
  change _ = B (∫ γ, A (f γ) • g γ ∂standardReal) at H
  rw [he',map_zero] at H
  refine Eq.trans ?_ H
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  change A (f γ) * B (g γ) = B (A (f γ) • g γ)
  rw [map_smul,smul_eq_mul]

theorem independent (c : Cut) : IndepFun c.first c.second standardReal :=
  independent_of_moment _ _ c.cross_cov

lemma law (c : Cut) : MeasurePreserving (fun γ => (c.first γ, c.second γ))
    standardReal (standardReal.prod standardReal) := by
  refine ⟨c.first.measurable.prodMk c.second.measurable, ?_⟩
  rw [c.independent.map_prod_eq_prod_map_map c.first.measurable.aemeasurable
    c.second.measurable.aemeasurable, normalized _ c.first_cov, normalized _ c.second_cov]

def firstPair (c : Cut) (p : Construction.Pair) := (c.first p.1, c.first p.2)
def secondPair (c : Cut) (p : Construction.Pair) := (c.second p.1, c.second p.2)

theorem pair_law (c : Cut) :
    MeasurePreserving (fun p => (c.firstPair p, c.secondPair p)) standard
      (standard.prod standard) :=
  twin (f := c.first) (g := c.second) c.law

end Cut
end Polygon.CornerRate.Kernel.Split

