import Polygon.OrbitSectorRadialPieces
import Polygon.OrbitSectorDensity

/-! # Three-dimensional Gaussian midpoint densities -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Radial
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction

lemma g_nonneg (h : ℝ) (x : Space) : 0 ≤ g h x := by unfold g; positivity

lemma g_bound {h : ℝ} (hh : 0 < h) (x : Space) : g h x ≤ ((sqrt (2*π*h))⁻¹)^3 := by
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) (by positivity)))

lemma g_xyz (h : ℝ) (x : Space) :
    g h x = Scalar.g h x.ofLp.1 * (Scalar.g h (x.ofLp.2 0) * Scalar.g h (x.ofLp.2 1)) := by
  rw [g,WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  change _ * exp (-(x.ofLp.1 ^ 2 + (x.ofLp.2 0 ^ 2 + x.ofLp.2 1 ^ 2))/(2*h)) = _
  unfold Scalar.g
  rw [mul_mul_mul_comm (sqrt (2*π*h))⁻¹ (exp (-(x.ofLp.2 0)^2/(2*h))),
    mul_mul_mul_comm (sqrt (2*π*h))⁻¹,← exp_add,← exp_add,
    show -(x.ofLp.1 ^ 2 + (x.ofLp.2 0 ^ 2 + x.ofLp.2 1 ^ 2))/(2*h) =
      -(x.ofLp.1^2)/(2*h) + (-(x.ofLp.2 0)^2/(2*h) + -(x.ofLp.2 1)^2/(2*h)) by ring]
  ring

lemma normal_integral (f : Space → ℝ) (hf : Measurable f) :
    (∫ z : Triple, f (pack z) ∂normal) = ∫ z, g 1 z * f z := by
  have hd := measurable_gaussianPDF 0 1
  have hp : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  have hm : Measurable (fun z : Triple => gaussianPDF 0 1 z.1 *
      (gaussianPDF 0 1 z.2.1 * gaussianPDF 0 1 z.2.2)) :=
    (hd.comp measurable_fst).mul (hp.comp measurable_snd)
  have ha : Measurable (fun z => g 1 z * f z) := by unfold g; fun_prop
  rw [normal,gaussianReal_of_var_ne_zero 0 one_ne_zero,prod_withDensity hd hd,prod_withDensity hd hp,
    ← Measure.volume_eq_prod,← Measure.volume_eq_prod,
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top
        (ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top))]
  conv_rhs => rw [← preserves.map_eq, integral_map preserves.measurable.aemeasurable ha.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  simp only [smul_eq_mul,ENNReal.toReal_mul,toReal_gaussianPDF,g_xyz,
    Scalar.g_eq_pdf one_pos,Real.toNNReal_one]
  rfl

lemma dim : Module.finrank ℝ Space = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq,Module.finrank_prod]
  simp [Plane]

lemma integral_g {h : ℝ} (hh : 0 < h) : (∫ z, g h z) = 1 := by
  have hi := normal_integral (fun _ => 1) measurable_const
  simp only [mul_one,integral_const,probReal_univ,one_smul] at hi
  have hp := sqrt_pos_of_pos hh
  have he (z : Space) : g h (sqrt h • z) = ((sqrt h)^3)⁻¹ * g 1 z := by
    unfold g
    rw [norm_smul,Real.norm_of_nonneg hp.le,mul_pow,sq_sqrt hh.le,
      show -(h*‖z‖^2)/(2*h) = -(‖z‖^2)/(2*1) by field_simp,
      sqrt_mul (by positivity : 0 ≤ 2*π),mul_one,mul_inv,mul_pow,inv_pow (sqrt h)]
    ring
  have h₀ := Measure.integral_comp_smul_of_nonneg volume (g h) _ (hR:=hp.le)
  simp only [he,integral_const_mul,dim,smul_eq_mul,← hi] at h₀
  exact (mul_left_cancel₀ (by positivity : ((sqrt h)^3)⁻¹ ≠ 0) h₀).symm

lemma integrable_g {h : ℝ} (hh : 0 < h) : Integrable (g h) := by
  by_contra he
  exact one_ne_zero ((integral_g hh).symm.trans (integral_undef he))

end Hinge.Tent.FourBridge.Radial
end Polygon
