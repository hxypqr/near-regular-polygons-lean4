import Polygon.BridgeSphere

/-! # Three-dimensional polar coordinates with a radial restriction -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

open Function

theorem polar {f : Space → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0:ℝ), r^2 * ∫ u : Unit, f (r • u.val) ∂surface := by
  let e := homeomorphUnitSphereProd Space
  let F (p : Unit × Ioi (0:ℝ)) := f (p.2.val • p.1.val)
  have h := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have he : F ∘ e = f ∘ Subtype.val := by
    funext x
    exact congrArg (fun z : ({0}ᶜ : Set Space) => f z.val) (e.symm_apply_apply x)
  have hF : Integrable F (surface.prod (Measure.volumeIoiPow (Module.finrank ℝ Space - 1))) := by
    rw [surface,← h.integrable_comp_emb (Homeomorph.measurableEmbedding _),he]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hi := h.integral_comp (Homeomorph.measurableEmbedding _) F
  change (∫ x, (F ∘ e) x ∂(volume.comap Subtype.val)) = _ at hi
  rw [he,comp_def,integral_subtype_comap (measurableSet_singleton _).compl f,
    restrict_compl_singleton] at hi
  haveI : IsFiniteMeasure (volume : Measure Space).toSphere := surface_finite
  unfold surface at hF
  rw [hi,integral_prod_symm _ hF,Measure.volumeIoiPow,dim,show 3-1 = (2:ℕ) by rfl,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => r^2 * ∫ u : Unit, f (r • u.val) ∂surface)]
  apply integral_congr_ae
  filter_upwards with r
  simp only [F,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,surface]

lemma polar_on {f : Space → ℝ} {A : Set ℝ} (hm : MeasurableSet A)
    (hf : IntegrableOn f {x | ‖x‖ ∈ A}) :
    (∫ x in {x | ‖x‖ ∈ A}, f x) =
      ∫ r in Ioi (0:ℝ) ∩ A, r^2 * ∫ u : Unit, f (r • u.val) ∂surface := by
  have hm' : MeasurableSet {x : Space | ‖x‖ ∈ A} := measurable_norm hm
  rw [← integral_indicator hm',
    polar (hf.integrable_indicator hm'),← setIntegral_indicator hm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have he (u : Unit) : ‖r • u.val‖ = r := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp u.property,
      Real.norm_of_nonneg (le_of_lt hr),mul_one]
  by_cases h : r ∈ A
  · simp [Set.indicator,he,h]
  · simp [Set.indicator,he,h]

end Polygon.Hinge.Tent.FourBridge.Spherical
