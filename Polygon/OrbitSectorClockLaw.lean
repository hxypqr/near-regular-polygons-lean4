import Polygon.OrbitSectorClock

/-! # Invariance in law of a bridge under projective time change -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

lemma loop_L2 (s : Time) : MemLp (fun γ => scalarLoop γ s) 2 standardReal :=
  scalar_L2 ((ContinuousMap.evalCLM ℝ s).comp scalarLoop)

lemma loop_raw (s t : Time) :
    (∫ γ, scalarLoop γ s * γ t ∂standardReal) = (min s t).val - s.val*t.val := by
  have hi (u : Time) : Integrable (fun γ => γ u * γ t) standardReal :=
    (eval_L2 u).integrable_mul (eval_L2 t)
  have he (γ : RPath) : scalarLoop γ s * γ t =
      γ s * γ t - s.val * (γ finish * γ t) - (1-s.val) * (γ start * γ t) := by
    rw [scalarLoop_apply]; ring
  simp_rw [he]
  rw [integral_sub ((hi _).sub' ((hi _).const_mul _)) ((hi _).const_mul _),
    integral_sub (hi _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
    standardReal_spec.product,standardReal_spec.product,standardReal_spec.product,
    min_eq_right (show t ≤ finish from t.property.2),min_eq_left (show start ≤ t from t.property.1),
    show start.val = 0 from rfl,mul_zero,sub_zero]

lemma loop_cov (s t : Time) :
    (∫ γ, scalarLoop γ s * scalarLoop γ t ∂standardReal) = (min s t).val - s.val*t.val := by
  have hi (u : Time) : Integrable (fun γ => scalarLoop γ s * γ u) standardReal :=
    (loop_L2 s).integrable_mul (eval_L2 u)
  have he (γ : RPath) : scalarLoop γ s * scalarLoop γ t =
      scalarLoop γ s * γ t - t.val * (scalarLoop γ s * γ finish) -
      (1-t.val) * (scalarLoop γ s * γ start) := by
    rw [scalarLoop_apply γ t]
    ring
  simp_rw [he]
  rw [integral_sub ((hi _).sub' ((hi _).const_mul _)) ((hi _).const_mul _),
    integral_sub (hi _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
    loop_raw,loop_raw,loop_raw,
    min_eq_left (show s ≤ finish from s.property.2),min_eq_right (show start ≤ s from s.property.1),
    show start.val = 0 from rfl,show finish.val = 1 from rfl]
  ring

namespace Clock
variable (c : Clock)

lemma move_cross (s t : Time) :
    (∫ γ, c.move γ s * scalarLoop γ t ∂standardReal) =
      c.scale s * ((min (c.σ s) t).val - (c.σ s).val * t.val) := by
  have hh := (loop_L2 (c.σ s)).integrable_mul (loop_L2 t)
  have hp := (loop_L2 t).integrable_mul (eval_L2 finish)
  have he (γ : RPath) : c.move γ s * scalarLoop γ t =
      c.scale s * (scalarLoop γ (c.σ s) * scalarLoop γ t) + s.val * (scalarLoop γ t * γ finish) := by
    rw [c.move_apply]; ring
  simp_rw [he]
  simp only [Pi.mul_def] at hh hp
  rw [integral_add (hh.const_mul _) (hp.const_mul _),integral_const_mul,integral_const_mul,
    loop_cov,loop_raw,min_eq_left (show t ≤ finish from t.property.2),
    show finish.val = 1 from rfl]
  ring

lemma move_end (s : Time) :
    (∫ γ, c.move γ s * γ finish ∂standardReal) = s.val := by
  have hh := (loop_L2 (c.σ s)).integrable_mul (eval_L2 finish)
  have hp := (eval_L2 finish).integrable_mul (eval_L2 finish)
  simp_rw [move_apply,add_mul,mul_assoc]
  simp only [Pi.mul_def] at hh hp
  rw [integral_add (hh.const_mul _) (hp.const_mul _),integral_const_mul,integral_const_mul,
    loop_raw,standardReal_spec.product,min_eq_left (show c.σ s ≤ finish from (c.σ s).property.2),
    min_self,show finish.val = 1 from rfl]
  ring

lemma move_cov_of_le (s t : Time) (h : s ≤ t) :
    (∫ γ, c.move γ s * c.move γ t ∂standardReal) = s.val := by
  have hm : MemLp (fun γ => c.move γ s) 2 standardReal :=
    scalar_L2 ((ContinuousMap.evalCLM ℝ s).comp c.move)
  have hh := hm.integrable_mul (loop_L2 (c.σ t))
  have hp := hm.integrable_mul (eval_L2 finish)
  have he (γ : RPath) : c.move γ s * c.move γ t =
      c.scale t * (c.move γ s * scalarLoop γ (c.σ t)) + t.val * (c.move γ s * γ finish) := by
    rw [c.move_apply γ t]
    ring
  simp_rw [he]
  simp only [Pi.mul_def] at hh hp
  rw [integral_add (hh.const_mul _) (hp.const_mul _),integral_const_mul,integral_const_mul,
    move_cross,move_end,min_eq_left (c.mono h)]
  linear_combination c.covariance s t

theorem preserving : MeasurePreserving c.move standardReal standardReal := by
  have hg : HasGaussianLaw c.move standardReal :=
    (IsGaussian.hasGaussianLaw_id (μ := standardReal)).map c.move
  have hs : Scalar (standardReal.map c.move) := by
    refine ⟨hg.isGaussian_map,?_,?_⟩
    · intro u
      rw [integral_map c.move.measurable.aemeasurable
        (show Continuous (fun γ : RPath => γ u) by fun_prop).aestronglyMeasurable]
      let A := (ContinuousMap.evalCLM ℝ u).comp c.move
      have h := A.integral_comp_comm (IsGaussian.hasGaussianLaw_id (μ := standardReal)).integrable
      rw [standardReal_spec.mean_path,map_zero] at h
      exact h
    intro u v
    rw [integral_map c.move.measurable.aemeasurable
      (show Continuous (fun γ : RPath => γ u * γ v) by fun_prop).aestronglyMeasurable]
    rcases le_total u v with h|h
    · rw [min_eq_left h]
      exact c.move_cov_of_le u v h
    rw [min_eq_right h]
    simp_rw [mul_comm (c.move _ u)]
    exact c.move_cov_of_le v u h
  exact ⟨c.move.measurable,hs.unique standardReal_spec⟩

end Clock
end Hinge.Tent.FourBridge
end Polygon
