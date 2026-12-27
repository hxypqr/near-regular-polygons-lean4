import Polygon.OrbitSectorPieces

/-! # Independence of the new midpoint from both normalized bridges -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

variable (c : Cut)

def center : RPath →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ c.point).comp scalarLoop

def pieces : RPath →L[ℝ] Construction.Pair :=
  (scalarLoop.comp c.first).prod (scalarLoop.comp c.second)

lemma center_eval (γ : RPath) : center c γ = scalarLoop γ c.point := rfl

lemma variance :
    (∫ γ, center c γ * center c γ ∂standardReal) = c.a * c.b := by
  simp_rw [center_eval,loop_cov,min_self,show c.point.val = c.a from rfl]
  linear_combination -c.a * c.total

lemma nested_cov (s t : Time) (r : ℝ) :
    (∫ γ, scalarLoop γ s * (scalarLoop γ t - r * scalarLoop γ s) ∂standardReal) =
      (min s t).val - s.val*t.val - r*(s.val-s.val*s.val) := by
  have hi (u : Time) : Integrable (fun γ => scalarLoop γ s * scalarLoop γ u) standardReal :=
    (loop_L2 s).integrable_mul (loop_L2 u)
  simp_rw [mul_sub,mul_left_comm (scalarLoop _ s) r]
  rw [integral_sub (hi t) ((hi s).const_mul r),integral_const_mul,loop_cov,loop_cov,min_self]
  ring

lemma uncorrelated_first (t : Time) :
    (∫ γ, center c γ * scalarLoop (c.first γ) t ∂standardReal) = 0 := by
  apply mul_left_cancel₀ (sqrt_pos_of_pos c.ha).ne'
  rw [← integral_const_mul,mul_zero]
  simp_rw [center_eval,mul_left_comm (sqrt c.a) (scalarLoop _ c.point),loop_first]
  rw [nested_cov,min_eq_right (c.le_point t),show (c.before t).val = c.a*t.val from rfl,
    show c.point.val = c.a from rfl]
  ring

lemma uncorrelated_second (t : Time) :
    (∫ γ, center c γ * scalarLoop (c.second γ) t ∂standardReal) = 0 := by
  apply mul_left_cancel₀ (sqrt_pos_of_pos c.hb).ne'
  rw [← integral_const_mul,mul_zero]
  simp_rw [center_eval,mul_left_comm (sqrt c.b) (scalarLoop _ c.point),loop_second]
  rw [nested_cov,min_eq_left (c.point_le t),show (c.after t).val = c.a+c.b*t.val from rfl,
    show c.point.val = c.a from rfl]
  linear_combination -(c.a*t.val) * c.total

theorem independent : IndepFun (center c) (pieces c) standardReal := by
  have hg := IsGaussian.hasGaussianLaw_id (μ := standardReal)
  have hi : Integrable (fun γ => center c γ • pieces c γ) standardReal :=
    memLp_one_iff_integrable.mp ((hg.map (pieces c)).memLp_two.smul (scalar_L2 (center c)))
  have hz : (∫ γ, center c γ • pieces c γ ∂standardReal) = 0 := by
    apply Prod.ext
    · ext t
      let L := (ContinuousMap.evalCLM ℝ t).comp (ContinuousLinearMap.fst ℝ RPath RPath)
      change L (∫ γ, center c γ • pieces c γ ∂standardReal) = 0
      rw [← L.integral_comp_comm hi]
      exact uncorrelated_first c t
    ext t
    let L := (ContinuousMap.evalCLM ℝ t).comp (ContinuousLinearMap.snd ℝ RPath RPath)
    change L (∫ γ, center c γ • pieces c γ ∂standardReal) = 0
    rw [← L.integral_comp_comm hi]
    exact uncorrelated_second c t
  apply HasGaussianLaw.indepFun_of_covariance_strongDual (hg.map ((center c).prod (pieces c)))
  intro A B
  change cov[⇑(A.comp (center c)), ⇑(B.comp (pieces c)); standardReal] = 0
  rw [covariance_eq_sub (scalar_L2 _) (scalar_L2 _),scalar_mean,zero_mul,sub_zero]
  have he (r : ℝ) : A r = A 1 * r := by
    simpa [mul_comm] using A.map_smul r (1 : ℝ)
  simp only [Pi.mul_apply,ContinuousLinearMap.comp_apply,he (center c _),mul_assoc]
  rw [integral_const_mul]
  have h := B.integral_comp_comm hi
  rw [hz,map_zero] at h
  simp only [map_smul,smul_eq_mul] at h
  rw [h,mul_zero]

end Hinge.Tent.FourBridge.Scalar
end Polygon
