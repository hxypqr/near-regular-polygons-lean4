import Polygon.TailBall

/-! # The Laplace integral as a complex linear functional

The rays are parametrized with velocities 1 ± i. Keeping the common
factor exp(-tH) outside makes the operator independent of the gap. -/
noncomputable section
namespace Polygon.Tail
open MeasureTheory Set Real

abbrev Profile := BoundedContinuousFunction ℝ ℂ

def weight (t : ℝ) (v : ℂ) (s : ℝ) : ℂ := Complex.exp ((-t*s : ℝ) * v)

variable {t : ℝ} {v : ℂ}

lemma weight_norm (hv : v.re = 1) (t s : ℝ) : ‖weight t v s‖ = exp (-t*s) := by
  rw [weight,Complex.norm_exp,Complex.re_ofReal_mul,hv,mul_one]

lemma weight_bound (hv : v.re = 1) (f : Profile) (t s : ℝ) :
    ‖weight t v s * f s‖ ≤ exp (-t*s) * ‖f‖ := by
  rw [norm_mul,weight_norm hv]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm s) (exp_pos _).le

lemma weight_int (ht : 0 < t) (hv : v.re = 1) (f : Profile) :
    IntegrableOn (fun s => weight t v s * f s) (Ioi 0) := by
  have hg : Integrable (fun s => exp (-t*s) * ‖f‖) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0).integrable.mul_const _
  refine hg.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ (weight_bound hv f t))
  unfold weight
  exact Continuous.mul (by fun_prop) f.continuous

def ray (ht : 0 < t) (hv : v.re = 1) : Profile →ₗ[ℂ] ℂ where
  toFun f := ∫ s in Ioi (0:ℝ), weight t v s * f s
  map_add' f g := by
    simp only [BoundedContinuousFunction.coe_add,Pi.add_apply,mul_add]
    exact integral_add (weight_int ht hv f) (weight_int ht hv g)
  map_smul' c f := by
    simp only [BoundedContinuousFunction.coe_smul,RingHom.id_apply,smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

lemma ray_bound (ht : 0 < t) (hv : v.re = 1) (f : Profile) :
    ‖ray ht hv f‖ ≤ t⁻¹ * ‖f‖ := by
  have hg : Integrable (fun s => exp (-t*s) * ‖f‖) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0).integrable.mul_const _
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ (weight_bound hv f t))).trans ?_
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
  simp

def laplace (ht : 0 < t) (hv : v.re = 1) : Profile →L[ℂ] ℂ :=
  (ray ht hv).mkContinuous t⁻¹ (ray_bound ht hv)

end Polygon.Tail
