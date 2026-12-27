import Polygon.OrbitAnglePoisson

/-! # The modified Bessel kernel and its scalar Laplace transform -/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set

/-- The Poisson integral for Iν with beta factor written as an integral. -/
def bessel (ν u : ℝ) :=
  (∫ s in Ioc (-1:ℝ) 1, psi ν s * (u^ν * exp (s*u))) /
    (2^ν * Gamma (ν+1) * beta ν)

variable {ν t a : ℝ}

lemma bessel_nonneg (ν : ℝ) {u : ℝ} (hu : 0 < u) (hν : 1 ≤ ν) : 0 ≤ bessel ν u := by
  have hp := Gamma_pos_of_pos (by linarith : 0 < ν+1)
  have hb := beta_pos hν
  apply div_nonneg _ (by positivity)
  apply setIntegral_nonneg measurableSet_Ioc
  exact fun s hs => mul_nonneg (psi_nonneg (Ioc_subset_Icc_self hs) ν) (by positivity)

private def integrand (a ν : ℝ) (z : ℝ × ℝ) :=
  psi ν z.1 * (z.2^ν * exp (-((a-z.1)*z.2)))

private lemma radial_g (hν : 1 ≤ ν) (ha : 1 < a) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    (∫ u in Ioi (0:ℝ), integrand a ν (s,u)) =
      psi ν s / (a-s)^(ν+1) * Gamma (ν+1) := by
  have hp : 0 < a-s := by linarith [hs.2]
  have he := integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < ν+1) hp
  rw [add_sub_cancel_right] at he
  simp only [integrand]
  rw [integral_const_mul,he,one_div,Real.inv_rpow hp.le,div_eq_mul_inv,mul_assoc]

private lemma radial_integrable (hν : 1 ≤ ν) (ha : 1 < a) :
    Integrable (integrand a ν)
      ((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
  have hc : Continuous (integrand a ν) := by
    have h := psi_cont hν
    have hn := Real.continuous_rpow_const (show 0 ≤ ν by linarith)
    exact (h.comp continuous_fst).mul ((hn.comp continuous_snd).mul (by fun_prop))
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hp : 0 < a-s := by linarith [hs.2]
    have hh := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by linarith : -1 < ν) (le_refl (1:ℝ)) hp
    simp only [rpow_one,neg_mul] at hh
    exact Integrable.const_mul hh (psi ν s)
  have hr : ContinuousOn (fun s => psi ν s / (a-s)^(ν+1) * Gamma (ν+1))
      (Icc (-1:ℝ) 1) :=
    (((psi_cont hν).continuousOn.div (((continuous_rpow_const
      (by linarith : 0 ≤ ν+1)).comp (continuous_const.sub continuous_id)).continuousOn)
      (fun s hs => (rpow_pos_of_pos (by linarith [hs.2] : 0 < a-s) _).ne')).mul_const _)
  apply (hr.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [← radial_g hν ha (Ioc_subset_Icc_self hs)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  exact (Real.norm_of_nonneg (mul_nonneg (psi_nonneg (Ioc_subset_Icc_self hs) ν)
    (by positivity : 0 ≤ u^ν * exp (-((a-s)*u))))).symm

theorem bessel_transform (hν : 1 ≤ ν) (ha : 1 < a) :
    IntegrableOn (fun u => exp (-(a*u)) * bessel ν u) (Ioi (0:ℝ)) volume ∧
    (∫ u in Ioi (0:ℝ), exp (-(a*u)) * bessel ν u) =
      (∫ s in (-1:ℝ)..1, psi ν s / (a-s)^(ν+1)) * Gamma (ν+1) /
        (2^ν * Gamma (ν+1) * beta ν) := by
  have hi := radial_integrable hν ha
  have he : (fun u => exp (-(a*u)) * bessel ν u) =
      fun u => (∫ s in Ioc (-1:ℝ) 1, integrand a ν (s,u)) /
        (2^ν * Gamma (ν+1) * beta ν) := by
    funext u
    rw [bessel,← mul_div_assoc,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with s
    unfold integrand
    rw [show -((a-s)*u) = -(a*u)+s*u by ring,exp_add]
    ring
  rw [he]
  refine ⟨hi.integral_prod_right.div_const _,?_⟩
  rw [integral_div,← integral_prod_symm _ hi,integral_prod _ hi,
    intervalIntegral.integral_of_le (by norm_num),← integral_mul_const]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hs =>
    radial_g hν ha (Ioc_subset_Icc_self hs)

end CornerRate.Angle
end Polygon
