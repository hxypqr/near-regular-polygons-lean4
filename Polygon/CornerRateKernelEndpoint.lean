import Polygon.CornerRateKernelTime

/-! The terminal vector of the planar Wiener process has the standard
two-dimensional Gaussian density with respect to planar volume. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Real ProbabilityTheory
open scoped NNReal ENNReal
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Motion

private lemma endpoint_density (z : ℝ × ℝ) :
    (gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2).toReal =
      exp (-(‖makePlane z‖ ^ 2) / 2) / (2 * π) := by
  have hn : ‖makePlane z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs]
  rw [ENNReal.toReal_mul, toReal_gaussianPDF, toReal_gaussianPDF, hn]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_add,
    show -(z.1 ^ 2) / 2 + -(z.2 ^ 2) / 2 = -(z.1 ^ 2 + z.2 ^ 2) / 2 by ring]
  ring

lemma endpoint_integral (g : Plane → ℝ) (hg : Measurable g) :
    (∫ v : Plane, g v ∂(standard.map (fun p => planar p endpoint))) =
      ∫ v : Plane, (exp (-(‖v‖ ^ 2) / 2) / (2 * π)) * g v := by
  have hd := measurable_gaussianPDF 0 1
  have hm : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  have hf : Measurable (fun v : Plane => exp (-(‖v‖ ^ 2) / 2) / (2 * π) * g v) := by
    fun_prop
  change (∫ v : Plane, g v ∂(standard.map (evalAt endpoint ∘ planar))) = _
  rw [planar_law, show endpoint.val = 1 from rfl, Real.toNNReal_one,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity hd hd, ← Measure.volume_eq_prod,
    integral_map preserves.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
  conv_rhs =>
    rw [← preserves.map_eq, integral_map preserves.measurable.aemeasurable hf.aestronglyMeasurable]
  simp only [endpoint_density, smul_eq_mul]

end Polygon.CornerRate.Kernel
