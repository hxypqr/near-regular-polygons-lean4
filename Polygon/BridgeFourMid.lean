import Polygon.BridgeFourUpper
import Polygon.Excursion
import Polygon.CornerRateKernelSplitScalar

/-! # Midpoint regression for a scalar bridge -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

def scalarLoop : RPath →L[ℝ] RPath where
  toFun γ := ⟨fun t => γ t - t.val * γ finish - (1-t.val) * γ start,by fun_prop⟩
  map_add' γ η := by ext t; simp; ring
  map_smul' c γ := by ext t; simp; ring
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : RPath × Time =>
      z.1 z.2 - z.2.val * z.1 finish - (1-z.2.val) * z.1 start)
    fun_prop

def M : RPath →L[ℝ] ℝ := -((ContinuousMap.evalCLM ℝ middle).comp scalarLoop)

def rest : RPath →L[ℝ] RPath := -scalarLoop - M.smulRight weight

lemma scalarLoop_apply (γ : RPath) (t : Time) :
    scalarLoop γ t = γ t - t.val * γ finish - (1-t.val) * γ start := rfl

lemma b_eq (p : Sample) : b p = scalarLoop p.1.1 := by
  ext t
  change Cameron.loop (planar p.1) t 0 = _
  simp [Cameron.loop,pin,scalarLoop_apply,planar_apply,xy_zero,show endpoint = finish from rfl]

lemma M_apply (γ : RPath) :
    M γ = -(γ middle - (1/2) * γ finish - (1-1/2) * γ start) := rfl

lemma rest_apply (γ : RPath) (t : Time) :
    rest γ t = -scalarLoop γ t - M γ * weight t := rfl

lemma scalar_L2 (f : RPath →L[ℝ] ℝ) : MemLp f 2 standardReal :=
  ((IsGaussian.hasGaussianLaw_id (μ := standardReal)).map f).memLp_two

lemma eval_L2 (t : Time) : MemLp (fun γ : RPath => γ t) 2 standardReal :=
  scalar_L2 (ContinuousMap.evalCLM ℝ t)

lemma M_mean : (∫ γ, M γ ∂standardReal) = 0 := by
  have h := M.integral_comp_comm (IsGaussian.hasGaussianLaw_id (μ := standardReal)).integrable
  rw [standardReal_spec.mean_path,map_zero] at h
  exact h

lemma M_eval (t : Time) :
    (∫ γ, M γ * γ t ∂standardReal) = -(weight t)/4 := by
  have hi (s : Time) : Integrable (fun γ : RPath => γ s * γ t) standardReal := (eval_L2 s).integrable_mul (eval_L2 t)
  simp_rw [M_apply,show (1:ℝ)-1/2 = 1/2 by norm_num,neg_mul,sub_mul,mul_assoc]
  rw [integral_neg,integral_sub ((hi _).sub' ((hi _).const_mul _)) ((hi _).const_mul _),
    integral_sub (hi _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
    standardReal_spec.product,standardReal_spec.product,standardReal_spec.product]
  change -(min (1/2) t.val - 1/2 * min 1 t.val - (1/2)*min 0 t.val) =
    -(2 * min t.val (1-t.val))/4
  rw [min_eq_right t.property.2,min_eq_left t.property.1]
  rcases le_total t.val (1/2) with h|h
  · rw [min_eq_right h,min_eq_left (by linarith : t.val ≤ 1-t.val)]
    ring
  · rw [min_eq_left h,min_eq_right (by linarith : 1-t.val ≤ t.val)]
    ring

lemma M_loop (t : Time) : (∫ γ, M γ * scalarLoop γ t ∂standardReal) = -(weight t)/4 := by
  have hi (s : Time) : Integrable (fun γ : RPath => M γ * γ s) standardReal := (scalar_L2 M).integrable_mul (eval_L2 s)
  simp_rw [scalarLoop_apply,mul_sub,mul_left_comm (M _) t.val,mul_left_comm (M _) (1-t.val)]
  rw [integral_sub ((hi _).sub' ((hi _).const_mul _)) ((hi _).const_mul _),
    integral_sub (hi _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
    M_eval,M_eval,M_eval]
  simp [weight,start,finish]

lemma M_sq : (∫ γ, M γ * M γ ∂standardReal) = 1/4 := by
  change (∫ γ, M γ * -scalarLoop γ middle ∂standardReal) = _
  simp_rw [mul_neg]
  rw [integral_neg,M_loop,weight_mid]
  ring

lemma M_rest (t : Time) : (∫ γ, M γ * rest γ t ∂standardReal) = 0 := by
  have h₁ : Integrable (fun γ => M γ * scalarLoop γ t) standardReal :=
    (scalar_L2 M).integrable_mul (scalar_L2 ((ContinuousMap.evalCLM ℝ t).comp scalarLoop))
  have h₂ : Integrable (fun γ => M γ * M γ) standardReal := (scalar_L2 M).integrable_mul (scalar_L2 M)
  simp_rw [rest_apply,mul_sub,mul_neg,← mul_assoc]
  rw [integral_sub (show Integrable (fun γ => -(M γ * scalarLoop γ t)) standardReal from h₁.neg) (h₂.mul_const _),integral_neg,integral_mul_const,M_loop,M_sq]
  ring

end Polygon.Hinge.Tent.FourBridge
