import Polygon.OrbitWordParamConeRadialDouble

/-! # Bounds for substituting the angular model in a radial integral -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Metric Transfer.NormalForm.Cone
variable {f g : ℝ → ℂ} {M B : ℝ}


lemma planar_abs (W : Slab) (D h p t : ℝ) :
    W.planar D h p t = W.planar |D| h p t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (W.test h p t).span from
    measurableSet_Ioc)] with u hu
  have hp : 0 < u := (W.test h p t).subset hu
  by_cases hd : |D| < u
  · have hd' := (le_abs_self D).trans_lt hd
    simp only [geometricWave,launch,indicator_of_mem (mem_Ioi.mpr hd),
      indicator_of_mem (mem_Ioi.mpr hd'),direct,sq_abs]
  have he := pow_le_pow_left₀ hp.le (le_of_not_gt hd) 2
  rw [sq_abs] at he
  simp only [geometricWave,launch,indicator_apply,direct,sq_abs,
    sqrt_eq_zero_of_nonpos (sub_nonpos.mpr he),mul_zero,div_zero,ite_self]

lemma finite_interval (hf : Measurable f) (hb : ∀ t ∈ Ioc (0:ℝ) 1, ‖f t‖ ≤ M) :
    IntegrableOn f (Ioc (0:ℝ) 1) := by
  refine (integrableOn_const (C:=M) (s:=Ioc (0:ℝ) 1)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hb t ht

lemma residual (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hm : ‖∫ t in (0:ℝ)..1, g t‖ ≤ M) (hB : 0 ≤ B)
    (he : ∀ t ∈ Ioc (0:ℝ) 1, ‖f t - g t‖ ≤ B) :
    ‖∫ t in (0:ℝ)..1, f t‖ ≤ M+B := by
  rw [intervalIntegral.integral_of_le zero_le_one] at hm ⊢
  by_cases hi : IntegrableOn f (Ioc (0:ℝ) 1)
  · refine (norm_le_norm_sub_add _ (∫ t in Ioc (0:ℝ) 1, g t)).trans ?_
    rw [←integral_sub hi hg,add_comm M]
    refine add_le_add ?_ hm
    have hj : IntegrableOn (fun _ => B) (Ioc (0:ℝ) 1) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine (norm_integral_le_of_norm_le hj ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using he t ht
    rw [setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul]
  rw [integral_undef hi,norm_zero]
  exact add_nonneg ((norm_nonneg _).trans hm) hB

lemma pair_cost {h R S E F : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    (hE : 0 ≤ E) (k : ℕ)
    {u a b c d : ℂ} (hu : ‖u‖ ≤ M)
    (ha : ‖a-c‖ ≤ E*h^(k+1)) (hb : ‖b-d‖ ≤ F*h^(k+1))
    (hc : ‖c‖ ≤ R/h) (hd : ‖b‖ ≤ S/h) :
    ‖u*a*b - u*c*d‖ ≤ (E*S+R*F)*M*h^k := by
  rw [show u*a*b-u*c*d = u*((a-c)*b+c*(b-d)) by ring,norm_mul]
  refine (mul_le_mul hu ((norm_add_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans hu)).trans_eq
    (show M*(E*h^(k+1)*(S/h)+R/h*(F*h^(k+1))) = _ by field_simp;ring)
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul ha hd (norm_nonneg _) (by positivity))
    (mul_le_mul hc hb (norm_nonneg _) (by positivity))

end Polygon.CornerRate.Sector.Radial
