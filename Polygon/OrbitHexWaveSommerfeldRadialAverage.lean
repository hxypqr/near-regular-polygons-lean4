import Polygon.Basic

/-! Radial averaging around an arbitrary point of the plane.
The logarithmic scale u has Jacobian exp(u)^2, and Fubini only requires L¹ data. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Plane → E} {r : ℝ}


omit [CompleteSpace E] in
theorem change (c : Plane) (u : ℝ) (f : Plane → E) :
    (∫ y : Plane, (exp u)^2 • f (c + exp u • (y-c))) = ∫ y, f y := by
  rw [integral_smul,integral_sub_right_eq_self (fun y => f (c + exp u • y)) c,
    Measure.integral_comp_smul_of_nonneg volume (fun y => f (c+y)) (exp u)
      (hR:=(exp_pos u).le),integral_add_left_eq_self]
  simp only [Plane,finrank_euclideanSpace, Fintype.card_fin]
  exact smul_inv_smul₀ (by positivity) _

theorem average (c : Plane) (hr : 0 < r) (f : Plane → E) :
    (∫ y, f y) = (2*r)⁻¹ • ∫ u in Icc (-r) r, ∫ y : Plane,
      (exp u)^2 • f (c + exp u • (y-c)) := by
  simp_rw [change]
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -r ≤ r),
    show r - -r = 2*r by ring,inv_smul_smul₀ (by positivity)]

omit [CompleteSpace E] in
theorem integrable (c : Plane) (hf : Integrable f) (r : ℝ) :
    Integrable (fun z : ℝ × Plane => (exp z.1)^2 • f (c + exp z.1 • (z.2-c)))
      ((volume.restrict (Icc (-r) r)).prod volume) := by
  have hq : Measure.QuasiMeasurePreserving
      (fun z : ℝ × Plane => c + exp z.1 • (z.2-c))
      ((volume.restrict (Icc (-r) r)).prod volume) volume := by
    refine QuasiMeasurePreserving.prod_of_right (by fun_prop) ?_
    apply Eventually.of_forall
    intro u
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_left volume c).quasiMeasurePreserving.comp
      ((Measure.quasiMeasurePreserving_smul volume (exp_pos u).ne').comp
        (measurePreserving_add_right volume (-c)).quasiMeasurePreserving)
  refine (integrable_prod_iff ((show Measurable (fun z : ℝ × Plane => (exp z.1)^2) by
    fun_prop).aestronglyMeasurable.smul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq))).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall fun u =>
      ((((hf.comp_add_left c).comp_smul (exp_pos u).ne').comp_sub_right c).smul ((exp u)^2))
  have he (u : ℝ) : (∫ y : Plane, ‖(exp u)^2 • f (c + exp u • (y-c))‖) = ∫ y, ‖f y‖ := by
    simp_rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact change c u (fun y => ‖f y‖)
  exact (integrableOn_const (C:=∫ y, ‖f y‖) (isCompact_Icc.measure_lt_top.ne : volume (Icc (-r) r) ≠ ⊤)).congr
    (Eventually.of_forall fun u => (he u).symm)

theorem average_swap (c : Plane) (hr : 0 < r) (hf : Integrable f) :
    (∫ y, f y) = (2*r)⁻¹ • ∫ y : Plane, ∫ u in Icc (-r) r,
      (exp u)^2 • f (c + exp u • (y-c)) := by
  rw [average c hr f,integral_integral_swap (integrable c hf r)]

end Polygon.Transfer.NormalForm.Sectors.Radial

