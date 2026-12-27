import Polygon.OrbitSectorModes
import Polygon.OrbitSectorContinuous

/-! # Continuity and bounds for one angular mode -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

def component (δ : ℝ) (n : ℕ) (u a v : ℝ) :=
  ∫ b, basisFun n b * circle δ u v a b ∂unit

lemma eval_radial (δ b : ℝ) : Continuous (fun v => eval δ v b) :=
  point_continuous.comp (show Continuous (fun v : ℝ => ((π-δ)*b,v)) by fun_prop)

private lemma bound (δ : ℝ) (n : ℕ) (u a v b : ℝ) :
    ‖basisFun n b * circle δ u v a b‖ ≤ sqrt 2 * (1/(4*π*(1/2))) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  rw [norm_mul,circle,Real.norm_of_nonneg (pos δ ht _ _)]
  exact mul_le_mul (basis_bound n b) (uniform δ ht _ _) (pos δ ht _ _) (sqrt_nonneg _)

lemma component_bound (δ : ℝ) (n : ℕ) (u a v : ℝ) :
    ‖component δ n u a v‖ ≤ sqrt 2 * (1/(4*π*(1/2))) := by
  have h := norm_integral_le_of_norm_le
    (integrable_const (μ:=unit) (sqrt 2 * (1/(4*π*(1/2)))))
    (Eventually.of_forall (bound δ n u a v))
  simpa [component,unit,Real.volume_real_Ioo] using h

variable {δ ν β v : ℝ}

lemma component_cont (hd : δ ∈ Ioo 0 π) (n : ℕ) (u a : ℝ) (hv : 0 < v) :
    ContinuousAt (component δ n u a) v := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => sqrt 2 * (1/(4*π*(1/2)))) _ _ (integrable_const _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    have hp := sub_pos.mpr hd.2
    have he : eval δ v b ∈ cone δ :=
      point_mem hd ⟨mul_pos hp hb.1,mul_lt_of_lt_one_right hp hb.2⟩ hv
    simp only [circle]
    simp_rw [symm hd (1/2) (eval δ u a)]
    exact tendsto_const_nhds.mul ((continuous_left hd (by norm_num : (0:ℝ) < 1/2) he
      (eval δ u a)).tendsto.comp ((eval_radial δ b).tendsto v))
  · filter_upwards with w
    exact ((basis_cont n).measurable.mul
      ((row hd _ _).comp (eval_cont δ w).measurable)).aestronglyMeasurable
  · filter_upwards with w
    exact Eventually.of_forall (bound δ n u a w)

def weighted (ν β : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  exp (-(β*v)) * v^(ν/2) * f v

lemma weighted_int (hd : δ ∈ Ioo 0 π) (n : ℕ) (u a : ℝ)
    (hν : 1 ≤ ν) (hβ : 0 < β) :
    IntegrableOn (weighted ν β (component δ n u a)) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by linarith : -1 < ν/2) (le_refl (1:ℝ)) hβ
  simp only [rpow_one,neg_mul] at hi
  have hc : ContinuousOn (weighted ν β (component δ n u a)) (Ioi 0) := by
    intro v hv
    exact ContinuousAt.continuousWithinAt
      ((((show Continuous (fun v => exp (-(β*v))) by fun_prop).mul
        (continuous_rpow_const (by linarith : 0 ≤ ν/2))).continuousAt).mul
        (component_cont hd n u a hv))
  unfold IntegrableOn at hi ⊢
  apply (hi.mul_const (sqrt 2 * (1/(4*π*(1/2))))).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [weighted,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ exp (-(β*v)) * v^(ν/2)),
    mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (component_bound δ n u a v) (by positivity)

lemma bessel_cont (hν : 1 ≤ ν) : Continuous (Angle.bessel ν) := by
  have hc : Continuous (Function.uncurry
      (fun u s => Angle.psi ν s * (u^ν * exp (s*u)))) := by
    exact ((Angle.psi_cont hν).comp continuous_snd).mul
      (((continuous_rpow_const (by linarith : 0 ≤ ν)).comp continuous_fst).mul
        (continuous_exp.comp (continuous_snd.mul continuous_fst)))
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hc (-1) 1
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
  exact h.div_const _

end CornerRate.Sector
end Polygon
