import Polygon.OrbitWordParamConeGeometric
import Polygon.OrbitHexWaveSommerfeldDiffraction

/-! # Abel summation on the geometrical side of the sector kernel -/

noncomputable section
namespace Polygon.CornerRate.Angle.Geometric
open Real MeasureTheory Set Filter Topology Sommerfeld
variable {d k a : ℝ}

def pair (k B d x : ℝ) :=
  (Sommerfeld.poissonKernel d (k*x - B) + Sommerfeld.poissonKernel d (k*x + B))/2

lemma pair_cont (hd : 0 < d) (k B : ℝ) : Continuous (pair k B d) :=
  (((kernel_cont hd).comp (show Continuous (fun x => k*x-B) by fun_prop)).add
    ((kernel_cont hd).comp (show Continuous (fun x => k*x+B) by fun_prop))).div_const _

lemma half (hd : 0 < d) (k u B : ℝ) :
    geometric k u B d = ∫ x in Ioc (0:ℝ) π, exp (u*cos x) * pair k B d x := by
  let F (x : ℝ) := exp (u*cos x) * Sommerfeld.poissonKernel d (k*x-B)
  have hf : Continuous F := (show Continuous (fun x => exp (u*cos x)) by fun_prop).mul
    ((kernel_cont hd).comp (show Continuous (fun x => k*x-B) by fun_prop))
  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=π) F
  rw [neg_zero] at he
  change 1/2 * (∫ x in Ioc (-π) π, F x) = _
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-π) 0) (hf.intervalIntegrable 0 π),← he,
    intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le]
  have hi : IntegrableOn F (Ioc (0:ℝ) π) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun x => F (-x)) (Ioc (0:ℝ) π) :=
    ((hf.comp continuous_neg).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  rw [← integral_add hj hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold F pair
  simp only [Sommerfeld.poissonKernel,show k*(-x)-B = -(k*x+B) by ring,cos_neg]
  ring

lemma pair_sum (hd : 0 < d) (k B x : ℝ) :
    HasSum (fun n : ℕ => exp (-((n+1:ℝ)*d)) * cos ((n+1:ℝ)*B) *
      cos ((n+1:ℝ)*k*x)) (pair k B d x - 1/2) := by
  have h := ((cosine_sum hd (k*x-B)).add (cosine_sum hd (k*x+B))).mul_left (1/2)
  rw [pair,show ∀ a b : ℝ, (a+b)/2 - 1/2 = 1/2*((a-1/2)+(b-1/2)) by intros;ring]
  apply h.congr_fun
  intro n
  rw [mul_sub,mul_add (n+1:ℝ) (k*x) B,cos_sub,cos_add,← mul_assoc (n+1:ℝ) k x]
  ring

lemma geometric_sum (hd : 0 < d) (k u B : ℝ) :
    HasSum (fun n : ℕ => exp (-((n+1:ℝ)*d)) * cos ((n+1:ℝ)*B) *
        Sommerfeld.geometric ((n+1:ℝ)*k) u)
      (geometric k u B d - (∫ x in Ioc (0:ℝ) π, exp (u*cos x)) * (1/2)) := by
  let w (x : ℝ) := exp (u*cos x)
  let F (n : ℕ) (x : ℝ) := w x * (exp (-((n+1:ℝ)*d)) * cos ((n+1:ℝ)*B) * cos ((n+1:ℝ)*k*x))
  have hw : Continuous w := by unfold w;fun_prop
  have hi : IntegrableOn w (Ioc (0:ℝ) π) :=
    (hw.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hm : IntegrableOn (fun x => w x * pair k B d x) (Ioc (0:ℝ) π) :=
    ((hw.mul (pair_cont hd k B)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have h (n : ℕ) : IntegrableOn (F n) (Ioc (0:ℝ) π) :=
    ((show Continuous (F n) by unfold F w;fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hs : Summable (fun n => ∫ x in Ioc (0:ℝ) π, ‖F n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      ?_ ((geometric_weight hd).mul_left (∫ x in Ioc (0:ℝ) π, ‖w x‖))
    intro n
    rw [← integral_mul_const]
    apply integral_mono (h n).norm (hi.norm.mul_const _)
    intro x
    dsimp only [F]
    rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos (-((n+1:ℝ)*d))).le,Real.norm_eq_abs (cos _),
      Real.norm_eq_abs (cos _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _))
  have ht : (∫ x in Ioc (0:ℝ) π, ∑' n, F n x) =
      geometric k u B d - (∫ x in Ioc (0:ℝ) π, exp (u*cos x)) * (1/2) := by
    rw [half hd,← integral_mul_const,← integral_sub hm (hi.mul_const _)]
    apply integral_congr_ae
    filter_upwards with x
    change _ = w x * _ - w x * _
    rw [← mul_sub]
    exact ((pair_sum hd k B x).mul_left (w x)).tsum_eq
  rw [← ht]
  refine (hasSum_integral_of_summable_integral_norm h hs).congr_fun ?_
  intro n
  rw [Sommerfeld.geometric,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold F w
  ring

end Polygon.CornerRate.Angle.Geometric
