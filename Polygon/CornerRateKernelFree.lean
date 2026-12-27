import Polygon.CornerRateKernelFreeTaylor
import Polygon.CornerRateKernelFreeMoments

/-! # Generator of the free planar Gaussian kernel

Subtract the linear part of a test before taking the small-time limit.
Its Gaussian mean vanishes and the remaining difference quotient admits
an integrable quadratic bound independent of the space and time variables. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open Set Real Filter Topology MeasureTheory Capacity.Dirichlet Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {K : Body}

namespace Free

lemma measurable_quotient (u : functions K) (x : Plane) (h : ℝ) :
    AEStronglyMeasurable (fun p => quotient u.val x h (V p)) standard := by
  have hc : Continuous (fun v => quotient u.val x h v) := by
    have hu := (smooth_mem u).cd.continuous
    unfold quotient
    fun_prop
  exact (hc.measurable.comp measurable_V).aestronglyMeasurable

set_option maxHeartbeats 600000 in
lemma rescale (u : functions K) (x : Plane) {h : ℝ} (hh : 0 < h) :
    ((∫ y, exp (-(dist x y)^2/(4*h))/(4*π*h)*u.val y) - u.val x)/h =
      ∫ p, quotient u.val x h (V p) ∂standard := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  have hu := smooth_mem u
  have hi : Integrable (fun p => u.val (x+√(2*h) • V p)) standard := by
    obtain ⟨C,_,hC⟩ := bounded_compact hu.cd.continuous hu.cp
    apply (integrable_const (μ:=standard) C).mono'
    · have hp : Continuous (fun v : Plane => u.val (x+√(2*h) • v)) :=
        hu.cd.continuous.comp (by fun_prop)
      exact (hp.measurable.comp measurable_V).aestronglyMeasurable
    exact Eventually.of_forall fun _ => hC _
  have hj : Integrable (fun p => fderiv ℝ u.val x (V p)) standard :=
    (gaussian_V.map (fderiv ℝ u.val x)).integrable
  have hs : Integrable (fun p => u.val (x+√(2*h) • V p) - u.val x) standard :=
    hi.sub (integrable_const _)
  unfold quotient
  rw [scale _ hu.cd.continuous.measurable _ hh,integral_div,
    integral_sub hs (hj.const_mul √(2*h)),
    integral_sub hi (integrable_const _),integral_const_mul,mean,integral_const,
    probReal_univ,one_smul,mul_zero,sub_zero]

end Free

open Free

theorem free_limit (u : functions K) (x : Plane) :
    Tendsto (fun h : ℝ => ((∫ y, exp (-(dist x y)^2/(4*h))/(4*π*h)*u.val y) - u.val x)/h)
      (𝓝[>] (0:ℝ)) (𝓝 (Strict.lap u.val x)) := by
  obtain ⟨C,_,hC⟩ := Free.bound (smooth_mem u)
  have ht : Tendsto (fun h => ∫ p, quotient u.val x h (V p) ∂standard)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ p, hessian u.val x (V p) (V p) ∂standard)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => C*‖V p‖^2)
      (Eventually.of_forall (measurable_quotient u x)) ?_
      (second_integrable.const_mul C) (Eventually.of_forall fun p => Free.limit (smooth_mem u) x _)
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact Eventually.of_forall fun p => hC x _ h hh
  rw [Free.lap (smooth_mem u),← quadratic]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using (rescale u x hh).symm

theorem free_bound (u : functions K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, ∀ h : ℝ, 0 < h →
      ‖((∫ y, exp (-(dist x y)^2/(4*h))/(4*π*h)*u.val y) - u.val x)/h‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := Free.bound (smooth_mem u)
  refine ⟨∫ p, C*‖V p‖^2 ∂standard,integral_nonneg (fun _ => by positivity),?_⟩
  intro x h hh
  rw [rescale u x hh]
  exact norm_integral_le_of_norm_le (second_integrable.const_mul C)
    (Eventually.of_forall fun p => hb x _ h hh)

end CornerRate.Kernel
end Polygon
